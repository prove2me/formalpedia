-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_cleanCompile_printer
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-03T04:24:37.825823+00:00
-- url     : https://prove2.me/submissions/5f8df13b-c2ef-44aa-94c9-21bfc4129e13

import Definitions.hex_af.hex_06.Def_GL2QFT_Circuits_ShorCleanCompile
import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_5b.hex_3f.Thm_Turing_TM2ComputableInPolyTime_comp_of_polytime
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime

/-!
# Printer and length bound for the clean compute–copy–uncompute circuit

Input `D.encData ++ encNat k`. The supplied printers for `mX` and `W` run on `D.encData`
(recovered by `extractData`), the supplied work-circuit printer on the whole input; the two
fan-outs (`pairPost`, `onData`) feed

    (encNat m ++ encNat W, encNat w ++ encLayer c)

to one polynomial-time post-processor `SCP.post`. It parses `encNat w ++ encLayer c` into the
list of instruction codes (transducer `parseAdj`/`parseW`), and writes
`encNat (m + (W + w)) ++ encLayer (cleanCircuit m W c)` directly:

* the three CNOT copy layers are printed unconditionally (under `m, W ≤ w` every `cnotAt` is a
  gate), e.g. `encNat 4 ++ encNat i ++ encNat (m + W + i)` for `i < m`;
* `onWork` relabels wire `i` to `m + (W + i)`, so its code inserts `m + W` ones in front of
  every wire field (`SCP.shiftZ`, `SCP.encInstr_shift`);
* `circInv c` is `c` reversed with `S ↦ S³`, `T ↦ T⁷` (`expandInstrStr`).

The correctness of the string is `SCP.post_eq`; polynomial time is proved with the
`Automatic.Poly` combinators (`SCP.post_poly`). The length is at most `2m + W + 8|c|`
(`SCP.cleanCircuit_length_le`), which the hypotheses bound by `(11K + 1) B^{11K+1}` with
`B = ⌊log₂ q⌋ + k + 2`.

The polynomial-time glue (`IntervalPTGlue`: thread, fan-out, `extractData`, `pairPost`,
`onData`) is adapted from the accepted proof of `GL2QFT.Circuits.qftModN_phaseMul_uniform` and the
accepted frame proof (submission 21aff624); the parser `parseAdj`/`parseW`, `expandInstrStr` and
`circInv_length_le` are verbatim from the accepted adjoint proof (submission bd155073),
Apache-2.0.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section

open Classical

-- Polynomial-time glue (thread, fanout, suffix stripping) adapted from the accepted proof of
-- GL2QFT.Circuits.qftModN_phaseMul_uniform (Prove2Me, Apache-2.0).

open scoped BigOperators

namespace IntervalPTGlue

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open OAI.MetricKMedian.Binary

/-! ### Part 1: PolyTimeComputable combinators (`thread`, `fanout`) -/

def tStore {K : Type} {Γ : K → Type} (s : ∀ k, List (Γ k)) (xs ys : List Bool) :
    ∀ k : K ⊕ Bool, List (Sum.elim Γ (fun _ => Bool) k)
  | .inl k => s k
  | .inr false => xs
  | .inr true => ys

lemma tStore_update_inl {K : Type} [DecidableEq K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (xs ys : List Bool) (k : K) (w : List (Γ k)) :
    Function.update (tStore s xs ys) (.inl k) w = tStore (Function.update s k w) xs ys := by
  funext j
  rcases j with j | b
  · by_cases h : j = k
    · subst h; simp [Function.update, tStore]
    · simp [Function.update, tStore, h]
  · cases b <;> simp [Function.update, tStore]

lemma tStore_update_source {K : Type} [DecidableEq K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (xs ys w : List Bool) :
    Function.update (tStore s xs ys) (.inr false) w = tStore s w ys := by
  funext j
  rcases j with j | (_ | _) <;> simp [Function.update, tStore]

lemma tStore_update_buffer {K : Type} [DecidableEq K] {Γ : K → Type}
    (s : ∀ k, List (Γ k)) (xs ys w : List Bool) :
    Function.update (tStore s xs ys) (.inr true) w = tStore s xs w := by
  funext j
  rcases j with j | (_ | _) <;> simp [Function.update, tStore]

def tEmbedStmt (tm : Turing.FinTM2) :
    Turing.TM2.Stmt tm.Γ tm.Λ tm.σ →
      Turing.TM2.Stmt (@Sum.elim tm.K Bool Type tm.Γ (fun _ => Bool)) (tm.Λ ⊕ Fin 4)
        (tm.σ × Option Bool)
  | .push k f q => .push (.inl k) (fun v => f v.1) (tEmbedStmt tm q)
  | .peek k f q => .peek (.inl k) (fun v x => (f v.1 x, v.2)) (tEmbedStmt tm q)
  | .pop k f q => .pop (.inl k) (fun v x => (f v.1 x, v.2)) (tEmbedStmt tm q)
  | .load f q => .load (fun v => (f v.1, v.2)) (tEmbedStmt tm q)
  | .branch f q r => .branch (fun v => f v.1) (tEmbedStmt tm q) (tEmbedStmt tm r)
  | .goto f => .goto (fun v => .inl (f v.1))
  | .halt => .goto (fun _ => .inr 2)

def tEmbedCfg (tm : Turing.FinTM2) (tail : List Bool) (a : tm.Cfg) :
    Turing.TM2.Cfg (@Sum.elim tm.K Bool Type tm.Γ (fun _ => Bool)) (tm.Λ ⊕ Fin 4)
      (tm.σ × Option Bool) :=
  ⟨a.l.elim (some (.inr 2)) (fun l => some (.inl l)), (a.var, none), tStore a.stk tail []⟩

lemma tStepAux_embed (tm : Turing.FinTM2) (tail : List Bool)
    (q : Turing.TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (s : ∀ k, List (tm.Γ k)) :
    let _ := tm.kDecidableEq
    Turing.TM2.stepAux (tEmbedStmt tm q) (v, none) (tStore s tail []) =
      tEmbedCfg tm tail (Turing.TM2.stepAux q v s) := by
  let _ := tm.kDecidableEq
  induction q generalizing v s with
  | push k f q ih =>
      simp only [tEmbedStmt, Turing.TM2.stepAux]
      convert ih v (Function.update s k (f v :: s k)) using 2
      exact tStore_update_inl s tail [] k (f v :: s k)
  | peek k f q ih =>
      simp only [tEmbedStmt, Turing.TM2.stepAux]
      exact ih _ _
  | pop k f q ih =>
      simp only [tEmbedStmt, Turing.TM2.stepAux]
      change Turing.TM2.stepAux (tEmbedStmt tm q) (f v (s k).head?, none)
          (Function.update (tStore s tail []) (.inl k) (s k).tail) = _
      rw [tStore_update_inl]
      exact ih _ _
  | load f q ih =>
      simp only [tEmbedStmt, Turing.TM2.stepAux]
      exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f v <;> simp only [tEmbedStmt, Turing.TM2.stepAux, h, Bool.cond_false, Bool.cond_true]
      · exact ihr _ _
      · exact ihq _ _
  | goto f => simp [tEmbedStmt, Turing.TM2.stepAux, tEmbedCfg]
  | halt => simp [tEmbedStmt, Turing.TM2.stepAux, tEmbedCfg]

def tCode {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g) :
    M.tm.Λ ⊕ Fin 4 →
      Turing.TM2.Stmt (@Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool)) (M.tm.Λ ⊕ Fin 4)
        (M.tm.σ × Option Bool)
  | .inl l => tEmbedStmt M.tm (M.tm.m l)
  | .inr 0 =>
      .pop (.inr false) (fun v b => (v.1, b))
        (.branch (fun v => v.2.getD false)
          (.pop (.inr false) (fun v b => (v.1, b))
            (.push (.inr true) (fun v => v.2.getD false)
              (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 0)))))
          (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 1))))
  | .inr 1 =>
      .pop (.inr true) (fun v b => (v.1, b))
        (.branch (fun v => v.2.isSome)
          (.push (.inl M.tm.k₀) (fun v => M.inputAlphabet.invFun (v.2.getD false))
            (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 1))))
          (.load (fun v => (v.1, none)) (.goto (fun _ => .inl M.tm.main))))
  | .inr 2 =>
      .pop (.inl M.tm.k₁) (fun v x => (v.1, x.map M.outputAlphabet.toFun))
        (.branch (fun v => v.2.isSome)
          (.push (.inr true) (fun _ => true)
            (.push (.inr true) (fun v => v.2.getD false)
              (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 2)))))
          (.push (.inr true) (fun _ => false)
            (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 3)))))
  | .inr 3 =>
      .pop (.inr true) (fun v b => (v.1, b))
        (.branch (fun v => v.2.isSome)
          (.push (.inr false) (fun v => v.2.getD false)
            (.load (fun v => (v.1, none)) (.goto (fun _ => .inr 3))))
          (.load (fun v => (v.1, none)) .halt))

lemma tRead_run {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (xs tail buf : List Bool) :
    let _ := M.tm.kDecidableEq
    Trace (Turing.TM2.step (tCode M)) (xs.length + 1)
      ⟨some (.inr 0), (M.tm.initialState, none), tStore (fun _ => []) (quote xs ++ tail) buf⟩
      ⟨some (.inr 1), (M.tm.initialState, none), tStore (fun _ => []) tail (xs.reverse ++ buf)⟩ := by
  let _ := M.tm.kDecidableEq
  induction xs generalizing buf with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, quote, tStore, tStore_update_source]
  | cons b xs ih =>
      have hstep :
          Turing.TM2.step (tCode M)
            ⟨some (.inr 0), (M.tm.initialState, none),
              tStore (fun _ => []) (quote (b :: xs) ++ tail) buf⟩ =
          some ⟨some (.inr 0), (M.tm.initialState, none),
              tStore (fun _ => []) (quote xs ++ tail) (b :: buf)⟩ := by
        simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, quote, tStore, tStore_update_source,
          tStore_update_buffer]
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using
        Trace.cons hstep (ih (b :: buf))

lemma tLoad_run {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (tail buf : List Bool) (ys : List (M.tm.Γ M.tm.k₀)) :
    let _ := M.tm.kDecidableEq
    Trace (Turing.TM2.step (tCode M)) (buf.length + 1)
      ⟨some (.inr 1), (M.tm.initialState, none),
        tStore (Function.update (fun _ => []) M.tm.k₀ ys) tail buf⟩
      ⟨some (.inl M.tm.main), (M.tm.initialState, none),
        tStore (Function.update (fun _ => []) M.tm.k₀ (buf.reverse.map M.inputAlphabet.invFun ++ ys)) tail []⟩ := by
  let _ := M.tm.kDecidableEq
  induction buf generalizing ys with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, tStore_update_buffer]
  | cons b buf ih =>
      have hstep :
          Turing.TM2.step (tCode M)
            ⟨some (.inr 1), (M.tm.initialState, none),
              tStore (Function.update (fun _ => []) M.tm.k₀ ys) tail (b :: buf)⟩ =
          some ⟨some (.inr 1), (M.tm.initialState, none),
              tStore (Function.update (fun _ => []) M.tm.k₀ (M.inputAlphabet.invFun b :: ys)) tail buf⟩ := by
        simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, tStore_update_buffer,
          tStore_update_inl, Function.update_idem]
      simpa only [List.length_cons, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append] using Trace.cons hstep (ih (M.inputAlphabet.invFun b :: ys))

lemma tBody_trace {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (tail : List Bool) {n : ℕ} {a b : M.tm.Cfg}
    (h : Trace M.tm.step n a b) :
    let _ := M.tm.kDecidableEq
    Trace (Turing.TM2.step (tCode M)) n (tEmbedCfg M.tm tail a) (tEmbedCfg M.tm tail b) := by
  let _ := M.tm.kDecidableEq
  refine h.map (tEmbedCfg M.tm tail) ?_
  intro x y hxy
  rcases x with ⟨lx, vx, sx⟩
  cases lx with
  | none => cases hxy
  | some l =>
      have hy : y = Turing.TM2.stepAux (M.tm.m l) vx sx := (Option.some.inj hxy).symm
      subst hy
      simp only [tEmbedCfg, Option.elim_some, Turing.TM2.step, tCode]
      exact congrArg some (tStepAux_embed M.tm tail (M.tm.m l) vx sx)

lemma tEmit_run {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (tail : List Bool) (s : ∀ k, List (M.tm.Γ k)) (zs buf : List Bool)
    (hs : s M.tm.k₁ = zs.map M.outputAlphabet.invFun) :
    let _ := M.tm.kDecidableEq
    ∃ s' : ∀ k, List (M.tm.Γ k),
      Trace (Turing.TM2.step (tCode M)) (zs.length + 1)
        ⟨some (.inr 2), (M.tm.initialState, none), tStore s tail buf⟩
        ⟨some (.inr 3), (M.tm.initialState, none), tStore s' tail ((quote zs).reverse ++ buf)⟩ := by
  let _ := M.tm.kDecidableEq
  induction zs generalizing s buf with
  | nil =>
      refine ⟨s, Trace.cons ?_ (Trace.refl _)⟩
      simp only [List.map_nil] at hs
      have hupd : Function.update s M.tm.k₁ [] = s := by
        funext k
        by_cases hk : k = M.tm.k₁
        · subst hk; simp [hs]
        · simp [Function.update, hk]
      simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, quote, tStore, hs,
        tStore_update_buffer, tStore_update_inl, hupd]
  | cons b zs ih =>
      simp only [List.map_cons] at hs
      let s1 := Function.update s M.tm.k₁ (zs.map M.outputAlphabet.invFun)
      have hs1 : s1 M.tm.k₁ = zs.map M.outputAlphabet.invFun := by simp [s1]
      have hstep :
          Turing.TM2.step (tCode M)
            ⟨some (.inr 2), (M.tm.initialState, none), tStore s tail buf⟩ =
          some ⟨some (.inr 2), (M.tm.initialState, none), tStore s1 tail (b :: true :: buf)⟩ := by
        simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, hs, s1,
          tStore_update_inl, tStore_update_buffer]
      obtain ⟨s', htr⟩ := ih s1 (b :: true :: buf) hs1
      refine ⟨s', ?_⟩
      simpa only [List.length_cons, quote, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.cons_append, List.nil_append] using Trace.cons hstep htr

lemma tDrain_run {g : Str → Str}
    (M : Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)
    (s : ∀ k, List (M.tm.Γ k)) (tail buf : List Bool) :
    let _ := M.tm.kDecidableEq
    Trace (Turing.TM2.step (tCode M)) (buf.length + 1)
      ⟨some (.inr 3), (M.tm.initialState, none), tStore s tail buf⟩
      ⟨none, (M.tm.initialState, none), tStore s (buf.reverse ++ tail) []⟩ := by
  let _ := M.tm.kDecidableEq
  induction buf generalizing tail with
  | nil =>
      refine Trace.cons ?_ (Trace.refl _)
      simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, tStore_update_buffer]
  | cons b buf ih =>
      have hstep :
          Turing.TM2.step (tCode M)
            ⟨some (.inr 3), (M.tm.initialState, none), tStore s tail (b :: buf)⟩ =
          some ⟨some (.inr 3), (M.tm.initialState, none), tStore s (b :: tail) buf⟩ := by
        simp [Turing.TM2.step, tCode, Turing.TM2.stepAux, tStore, tStore_update_buffer,
          tStore_update_source]
      simpa only [List.length_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using Trace.cons hstep (ih (b :: tail))

def pushes1 {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} (k₁ : K) :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .push k _ q => (if k = k₁ then 1 else 0) + pushes1 k₁ q
  | .peek _ _ q => pushes1 k₁ q
  | .pop _ _ q => pushes1 k₁ q
  | .load _ q => pushes1 k₁ q
  | .branch _ q r => max (pushes1 k₁ q) (pushes1 k₁ r)
  | .goto _ => 0
  | .halt => 0

lemma stepAux_stk_length {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k₁ : K) (q : Turing.TM2.Stmt Γ Λ σ) (v : σ) (s : ∀ k, List (Γ k)) :
    ((Turing.TM2.stepAux q v s).stk k₁).length ≤ (s k₁).length + pushes1 k₁ q := by
  induction q generalizing v s with
  | push k f q ih =>
      have h := ih v (Function.update s k (f v :: s k))
      by_cases hk : k = k₁
      · subst hk
        simp only [Function.update_self, List.length_cons] at h
        simp only [Turing.TM2.stepAux, pushes1, ↓reduceIte]
        omega
      · simp only [Function.update_of_ne (Ne.symm hk)] at h
        simp only [Turing.TM2.stepAux, pushes1, if_neg hk, zero_add]
        exact h
  | peek _ _ q ih => exact ih _ _
  | pop k f q ih =>
      have h := ih (f v (s k).head?) (Function.update s k (s k).tail)
      by_cases hk : k = k₁
      · subst hk
        simp only [Function.update_self, List.length_tail] at h
        simp only [Turing.TM2.stepAux, pushes1]
        omega
      · simp only [Function.update_of_ne (Ne.symm hk)] at h
        exact h
  | load _ q ih => exact ih _ _
  | branch f q r ihq ihr =>
      cases h : f v
      · simp only [Turing.TM2.stepAux, h, Bool.cond_false, pushes1]
        exact (ihr v s).trans (Nat.add_le_add_left (le_max_right _ _) _)
      · simp only [Turing.TM2.stepAux, h, Bool.cond_true, pushes1]
        exact (ihq v s).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ => simp [Turing.TM2.stepAux, pushes1]
  | halt => simp [Turing.TM2.stepAux, pushes1]

lemma trace_stk_length (tm : Turing.FinTM2) :
    letI := tm.kDecidableEq
    letI := tm.ΛFin
    ∀ {n : ℕ} {a b : tm.Cfg}, Trace tm.step n a b →
      (b.stk tm.k₁).length ≤ (a.stk tm.k₁).length + n * (∑ l : tm.Λ, pushes1 tm.k₁ (tm.m l)) := by
  let _ := tm.kDecidableEq
  let _ := tm.ΛFin
  intro n a b htr
  induction htr with
  | refl => simp
  | @cons n a b c hab hbc ih =>
      rcases a with ⟨la, va, sa⟩
      cases la with
      | none => cases hab
      | some l =>
          have hb : b = Turing.TM2.stepAux (tm.m l) va sa := (Option.some.inj hab).symm
          have hstep : (b.stk tm.k₁).length ≤ (sa tm.k₁).length + pushes1 tm.k₁ (tm.m l) := by
            rw [hb]; exact stepAux_stk_length tm.k₁ (tm.m l) va sa
          have hle : pushes1 tm.k₁ (tm.m l) ≤ ∑ l' : tm.Λ, pushes1 tm.k₁ (tm.m l') :=
            Finset.single_le_sum (f := fun l' => pushes1 tm.k₁ (tm.m l'))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          have hbc' : (c.stk tm.k₁).length ≤
              (b.stk tm.k₁).length + n * ∑ l' : tm.Λ, pushes1 tm.k₁ (tm.m l') := ih
          have h1 : (c.stk tm.k₁).length ≤
              (sa tm.k₁).length + (n + 1) * ∑ l' : tm.Λ, pushes1 tm.k₁ (tm.m l') := by
            rw [Nat.add_mul, one_mul]
            omega
          exact h1

lemma poly_le_pow (P : Polynomial ℕ) :
    ∃ c d : ℕ, ∀ m : ℕ, P.eval m ≤ (m + c) ^ d := by
  let S : ℕ := 1 + P.sum (fun _ a => a)
  refine ⟨S, P.natDegree + 1, fun m => ?_⟩
  have hsum : P.eval m ≤ P.sum (fun _ a => a) * (m + 1) ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum]
    calc
      P.sum (fun i a => a * m ^ i)
          ≤ P.sum (fun _ a => a * (m + 1) ^ P.natDegree) := by
            refine Finset.sum_le_sum fun i hi => ?_
            refine Nat.mul_le_mul_left _ ?_
            have hdeg : i ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
            exact (Nat.pow_le_pow_left (Nat.le_succ m) i).trans
              (Nat.pow_le_pow_right (Nat.succ_pos m) hdeg)
      _ = P.sum (fun _ a => a) * (m + 1) ^ P.natDegree := by
            simp only [Polynomial.sum, ← Finset.sum_mul]
  have h1 : P.sum (fun _ a => a) ≤ m + S := by omega
  have h2 : m + 1 ≤ m + S := by omega
  calc
    P.eval m ≤ P.sum (fun _ a => a) * (m + 1) ^ P.natDegree := hsum
    _ ≤ (m + S) * (m + S) ^ P.natDegree :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 P.natDegree)
    _ = (m + S) ^ (P.natDegree + 1) := by rw [pow_succ']

lemma initList_stk_length (tm : Turing.FinTM2) (s : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((Turing.initList tm s).stk k).length ≤ s.length := by
  simp only [Turing.initList]
  split_ifs with hk
  · subst hk; simp
  · simp

lemma thread_polytime {g : Str → Str} (hg : PolyTimeComputable g) :
    ∃ u : Str → Str, PolyTimeComputable u ∧
      ∀ a b : Str, u (quote a ++ b) = quote (g a) ++ b := by
  obtain ⟨M⟩ := hg
  let _ := M.tm.kDecidableEq
  let _ := M.tm.kFin
  let _ := M.tm.ΛFin
  let _ := M.tm.σFin
  let _ : Inhabited (@Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool) (.inr false)) := ⟨false⟩
  let _ : Fintype (@Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool) (.inr false)) :=
    inferInstanceAs (Fintype Bool)
  let G : ℕ := ∑ l : M.tm.Λ, pushes1 M.tm.k₁ (M.tm.m l)
  let Q : Polynomial ℕ :=
    5 * Polynomial.X + Polynomial.C (3 * G + 1) * M.time + 5
  obtain ⟨c, d, hQ⟩ := poly_le_pow Q
  have hmain := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := M.tm.K ⊕ Bool) (Γ := @Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool))
    (.inr false) (.inr false)
    (tCode M) (.inr 0) c d (M.tm.initialState, none)
    (Equiv.refl Bool) (Equiv.refl Bool)
    (I := Str × Str) (fun p => quote p.1 ++ p.2) (fun p => quote (g p.1) ++ p.2)
    (fun p => by
      rcases p with ⟨xs, tail⟩
      have hm := M.outputsFun xs
      have htr : Trace M.tm.step hm.steps
          (Turing.initList M.tm (xs.map M.inputAlphabet.invFun))
          (Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)) :=
        Trace.of_iterate hm.evals_in_steps
      have hstk : ((Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)).stk M.tm.k₁).length ≤
          ((Turing.initList M.tm (xs.map M.inputAlphabet.invFun)).stk M.tm.k₁).length +
            hm.steps * G :=
        trace_stk_length M.tm htr
      have hinit_len :
          ((Turing.initList M.tm (xs.map M.inputAlphabet.invFun)).stk M.tm.k₁).length ≤
            xs.length := by
        have h := initList_stk_length M.tm (xs.map M.inputAlphabet.invFun) M.tm.k₁
        simpa using h
      have hhalt_len :
          ((Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)).stk M.tm.k₁).length =
            (g xs).length := by
        simp [Turing.haltList]
      have hglen : (g xs).length ≤ xs.length + M.time.eval xs.length * G := by
        have h1 : hm.steps * G ≤ M.time.eval xs.length * G :=
          Nat.mul_le_mul_right G hm.steps_le_m
        omega
      have hread := tRead_run M xs tail []
      simp only [List.append_nil] at hread
      have hload := tLoad_run M tail xs.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hload
      have hupd_nil : Function.update (fun k : M.tm.K => ([] : List (M.tm.Γ k))) M.tm.k₀ [] =
          fun k : M.tm.K => ([] : List (M.tm.Γ k)) := by
        funext k
        by_cases hk : k = M.tm.k₀
        · subst hk; simp [Function.update]
        · simp [Function.update, hk]
      rw [hupd_nil] at hload
      have hinit_eq :
          (⟨some (.inl M.tm.main), (M.tm.initialState, none),
            tStore (Function.update (fun _ => []) M.tm.k₀ (xs.map M.inputAlphabet.invFun)) tail []⟩ :
            Turing.TM2.Cfg (@Sum.elim M.tm.K Bool Type M.tm.Γ (fun _ => Bool)) (M.tm.Λ ⊕ Fin 4)
              (M.tm.σ × Option Bool)) =
          tEmbedCfg M.tm tail (Turing.initList M.tm (xs.map M.inputAlphabet.invFun)) := by
        simp only [tEmbedCfg, Turing.initList, Option.elim_some]
        congr 1
        funext k
        rcases k with k | (_ | _)
        · simp only [tStore, Function.update]
          by_cases hk : k = M.tm.k₀
          · subst hk; simp
          · simp [hk]
        · rfl
        · rfl
      rw [hinit_eq] at hload
      have hbody := tBody_trace M tail htr
      have hhalt_eq :
          tEmbedCfg M.tm tail (Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)) =
          ⟨some (.inr 2), (M.tm.initialState, none),
            tStore (Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)).stk tail []⟩ := rfl
      rw [hhalt_eq] at hbody
      obtain ⟨s', hemit⟩ := tEmit_run M tail
        (Turing.haltList M.tm ((g xs).map M.outputAlphabet.invFun)).stk (g xs) []
        (by simp [Turing.haltList])
      simp only [List.append_nil] at hemit
      have hdrain := tDrain_run M s' tail (quote (g xs)).reverse
      simp only [List.length_reverse, quote_length, List.reverse_reverse] at hdrain
      have hfull := (((hread.trans hload).trans hbody).trans hemit).trans hdrain
      let N := xs.length + 1 + (xs.length + 1) + hm.steps + ((g xs).length + 1) +
          (2 * (g xs).length + 1 + 1)
      have hN_pos : 1 ≤ N := by dsimp [N]; omega
      refine ⟨N - 1, ?_,
        ⟨⟨none, (M.tm.initialState, none), tStore s' (quote (g xs) ++ tail) []⟩, ?_, rfl, ?_⟩⟩
      · have hmlen : xs.length ≤ (quote xs ++ tail).length := by
          simp only [List.length_append, quote_length]; omega
        have htime_mono : M.time.eval xs.length ≤ M.time.eval (quote xs ++ tail).length :=
          polynomial_eval_mono M.time hmlen
        have hN_le : N ≤ Q.eval (quote xs ++ tail).length := by
          simp only [N, Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, Polynomial.eval_ofNat]
          have hsteps := hm.steps_le_m.trans htime_mono
          have hg2 : (g xs).length ≤ (quote xs ++ tail).length + M.time.eval (quote xs ++ tail).length * G :=
            hglen.trans (Nat.add_le_add hmlen (Nat.mul_le_mul_right G htime_mono))
          nlinarith
        exact (Nat.sub_le N 1).trans (hN_le.trans (hQ _))
      · rw [Nat.sub_add_cancel hN_pos]
        dsimp only
        convert hfull.iterate_eq using 3
        congr 1
        funext k
        rcases k with k | (_ | _)
        · simp [Function.update, tStore]
        · simp only [Function.update, tStore, ↓reduceDIte]
          change List.map (⇑(Equiv.refl Bool).symm) (quote xs ++ tail) = quote xs ++ tail
          induction (quote xs ++ tail) with
          | nil => rfl
          | cons b l ih => exact congrArg (b :: ·) ih
        · simp [Function.update, tStore]
      · dsimp only
        change tStore s' (quote (g xs) ++ tail) [] (.inr false) =
          List.map (⇑(Equiv.refl Bool).symm) (quote (g xs) ++ tail)
        have hmap_refl : ∀ l : List Bool,
            l = List.map (⇑(Equiv.refl Bool).symm) l := fun l => by
          induction l with
          | nil => rfl
          | cons b l ih => exact congrArg (b :: ·) ih
        exact hmap_refl (quote (g xs) ++ tail))
  obtain ⟨u, hu, hu_eq⟩ := hmain
  exact ⟨u, hu, fun a b => hu_eq (a, b)⟩

lemma tm2_thread {g : Str → Str}
    (hg : Nonempty (Turing.TM2ComputableInPolyTime (id : Str → Str) (id : Str → Str) g)) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair (id : Str → Str) (id : Str → Str))
      (encodePair (id : Str → Str) (id : Str → Str))
      (fun p : Str × Str => (g p.1, p.2))) := by
  obtain ⟨u, ⟨mu⟩, hu_eq⟩ := thread_polytime hg
  exact ⟨{
    tm := mu.tm
    inputAlphabet := mu.inputAlphabet
    outputAlphabet := mu.outputAlphabet
    time := mu.time
    outputsFun := fun p => by
      have h := mu.outputsFun (encodePair id id p)
      simpa only [id_eq, encodePair, hu_eq p.1 p.2] using h
  }⟩

lemma polyTimeComputable_fanout {g₁ g₂ : Str → Str}
    (h₁ : PolyTimeComputable g₁) (h₂ : PolyTimeComputable g₂) :
    Nonempty (Turing.TM2ComputableInPolyTime
      (id : Str → Str) (encodePair (id : Str → Str) (id : Str → Str))
      (fun x : Str => (g₁ x, g₂ x))) := by
  obtain ⟨m1⟩ := tm2_thread h₁
  obtain ⟨m2⟩ := tm2_thread h₂
  obtain ⟨mc1⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime
    (PolyProgram.duplicate id).stock m1
  obtain ⟨mc2⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime
    mc1 (PolyProgram.exchange id id).stock
  obtain ⟨mc3⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime mc2 m2
  obtain ⟨mc4⟩ := Turing.TM2ComputableInPolyTime.comp_of_polytime
    mc3 (PolyProgram.exchange id id).stock
  exact ⟨{
    tm := mc4.tm
    inputAlphabet := mc4.inputAlphabet
    outputAlphabet := mc4.outputAlphabet
    time := mc4.time
    outputsFun := fun x => by
      have h := mc4.outputsFun x
      simpa [Function.comp_apply, Prod.swap] using h
  }⟩

/-! ### Part 2: Pure PolyPrograms for extracting `D.encData`, extracting `ones`, and right-shifting `encLayer` -/

def dropTrueT : Transducer where
  Q := Bool
  initial := false
  next q b := (q || !b, if q || !b then [b] else [])
  finish _ := []

lemma dropTrueT_true (xs : List Bool) : dropTrueT.run true xs = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      change [b] ++ dropTrueT.run true xs = b :: xs
      rw [ih]; rfl

lemma dropTrueT_run (xs : List Bool) : dropTrueT.run false xs = xs.dropWhile id := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
      cases b
      · change [false] ++ dropTrueT.run true xs = (false :: xs).dropWhile id
        rw [dropTrueT_true]
        simp
      · change [] ++ dropTrueT.run false xs = (true :: xs).dropWhile id
        rw [ih]
        simp

def extractData (xs : Str) : Str :=
  (xs.reverse.tail.dropWhile id).reverse

noncomputable def extractDataProgram : PolyProgram id id extractData :=
  let dp : PolyProgram id id (List.dropWhile id) :=
    dropTrueT.program.of_word (eb := id) (f := List.dropWhile id) dropTrueT_run
  ((PolyProgram.reverse.comp PolyProgram.tail).comp dp).comp PolyProgram.reverse

lemma encBin_getLast (m : ℕ) : ∃ p, LocalHamiltonian.encBin m = p ++ [false] := by
  refine ⟨(Nat.bits m).flatMap (fun β => [true, β]) ++ [false], ?_⟩
  simp [LocalHamiltonian.encBin, List.append_assoc]

lemma dropWhile_replicate_true (k : ℕ) (ys : List Bool) :
    (List.replicate k true ++ false :: ys).dropWhile id = false :: ys := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

lemma encData_ends_false (D : FieldData) : ∃ p, D.encData = p ++ [false] := by
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero D.hr.ne'
  let f := fun j => (List.range D.r).flatMap fun l =>
    LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff j) l)
  have hrange2 : List.range 2 = [0, 1] := by decide
  have hrangeR : List.range D.r = List.range r' ++ [r'] := by
    rw [hr', List.range_succ]
  obtain ⟨p0, hp0⟩ := encBin_getLast (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) r')
  have hlast : f 1 = ((List.range r').flatMap fun l =>
      LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) l)) ++ p0 ++ [false] := by
    dsimp [f]
    rw [hrangeR, List.flatMap_append, List.flatMap_singleton, hp0, List.append_assoc]
  refine ⟨LocalHamiltonian.encBin D.p ++ LocalHamiltonian.encBin D.r ++
      ((List.range (D.r + 1)).flatMap fun j => LocalHamiltonian.encBin (D.f.coeff j).val) ++
      ((List.range 3).flatMap fun j =>
        (List.range D.r).flatMap fun l => LocalHamiltonian.encBin (D.digit (D.F.coeff j) l)) ++
      f 0 ++ ((List.range r').flatMap fun l =>
        LocalHamiltonian.encBin (D.digit ((AdjoinRoot.modByMonicHom D.F_monic D.h).coeff 1) l)) ++ p0, ?_⟩
  change LocalHamiltonian.encBin D.p ++ LocalHamiltonian.encBin D.r ++
      ((List.range (D.r + 1)).flatMap fun j => LocalHamiltonian.encBin (D.f.coeff j).val) ++
      ((List.range 3).flatMap fun j =>
        (List.range D.r).flatMap fun l => LocalHamiltonian.encBin (D.digit (D.F.coeff j) l)) ++
      ((List.range 2).flatMap f) = _
  rw [hrange2, List.flatMap_cons, List.flatMap_singleton, hlast]
  simp only [List.append_assoc]

lemma extractData_encData (D : FieldData) (k : ℕ) :
    extractData (D.encData ++ encNat k) = D.encData := by
  obtain ⟨p, hp⟩ := encData_ends_false D
  rw [hp]
  simp only [extractData, encNat, List.append_assoc, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.reverse_replicate, List.cons_append, List.tail_cons]
  rw [dropWhile_replicate_true k p.reverse]
  simp

open OAI.MetricKMedian.Binary.Automatic
lemma pairPost {f g : Str → Str} (hf : PolyTimeComputable f) (hg : PolyTimeComputable g)
    {t : Str × Str → Str} (ht : Poly t) : PolyTimeComputable (fun x => t (f x,g x)) := by
  obtain ⟨m⟩ := polyTimeComputable_fanout hf hg
  let px := (PolyProgram.fst (id : Str → Str) (id : Str → Str)).comp BooleanLists.packProgram
  let py := (PolyProgram.snd (id : Str → Str) (id : Str → Str)).comp BooleanLists.packProgram
  let both := px.fanout py
  let p := (both.comp ht.program).comp BooleanLists.unpackProgram
  exact Turing.TM2ComputableInPolyTime.comp_of_polytime m p.stock
lemma onData {f : Str → Str} (hf : PolyTimeComputable f) : PolyTimeComputable (f ∘ extractData) := by
  obtain ⟨m⟩ := hf
  exact Turing.TM2ComputableInPolyTime.comp_of_polytime extractDataProgram.stock m

end IntervalPTGlue

-- Parser of `encNat w ++ encLayer c` into instruction strings, the S/T expansion of the adjoint,
-- and the length bound of `circInv`: verbatim from the accepted proof of
-- `GL2QFT.Circuits.uniformlyImplementsOn_adjoint` (Prove2Me submission bd155073), Apache-2.0.

namespace SCP

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic
open OAI.MetricKMedian.Binary.Automatic.Poly
open QMCNumericRuntime

def qBit (b : Bool) : List Bool := [true, true, true, b, true, false]

def parseAdj : Transducer where
  Q := Fin 10
  initial := 0
  next q b :=
    if q = 0 then (if b then (0, qBit true) else (1, qBit false ++ [false]))
    else if q = 1 then (if b then (1, []) else (2, []))
    else if q = 2 then (if b then (3, qBit true) else (7, qBit false))
    else if q = 3 then (if b then (4, qBit true) else (7, qBit false))
    else if q = 4 then (if b then (5, qBit true) else (7, qBit false))
    else if q = 5 then (if b then (6, qBit true) else (7, qBit false))
    else if q = 6 then (if b then (9, [false]) else (8, qBit false))
    else if q = 7 then (if b then (7, qBit true) else (2, qBit false ++ [false]))
    else if q = 8 then (if b then (8, qBit true) else (7, qBit false))
    else (9, [])
  finish q :=
    if q = 0 then [false]
    else if q = 1 then []
    else if q = 2 then []
    else if q = 9 then []
    else [false]

def consHead (b : Bool) : List (List Bool) → List (List Bool)
  | [] => [[b]]
  | hd :: tl => (b :: hd) :: tl

def consHeadList (pre : List Bool) : List (List Bool) → List (List Bool)
  | [] => [pre]
  | hd :: tl => (pre ++ hd) :: tl

lemma consHead_consHeadList (b : Bool) (pre : List Bool) (L : List (List Bool)) (hne : L ≠ []) :
    consHead b (consHeadList pre L) = consHeadList (b :: pre) L := by
  cases L with
  | nil => exact absurd rfl hne
  | cons hd tl => rfl

def parseInstrs : Fin 10 → List Bool → List (List Bool)
  | 2, [] => []
  | 2, true :: xs => consHead true (parseInstrs 3 xs)
  | 2, false :: xs => consHead false (parseInstrs 7 xs)
  | 3, [] => [[]]
  | 3, true :: xs => consHead true (parseInstrs 4 xs)
  | 3, false :: xs => consHead false (parseInstrs 7 xs)
  | 4, [] => [[]]
  | 4, true :: xs => consHead true (parseInstrs 5 xs)
  | 4, false :: xs => consHead false (parseInstrs 7 xs)
  | 5, [] => [[]]
  | 5, true :: xs => consHead true (parseInstrs 6 xs)
  | 5, false :: xs => consHead false (parseInstrs 7 xs)
  | 6, [] => [[]]
  | 6, true :: _ => [[]]
  | 6, false :: xs => consHead false (parseInstrs 8 xs)
  | 7, [] => [[]]
  | 7, true :: xs => consHead true (parseInstrs 7 xs)
  | 7, false :: xs => [false] :: parseInstrs 2 xs
  | 8, [] => [[]]
  | 8, true :: xs => consHead true (parseInstrs 8 xs)
  | 8, false :: xs => consHead false (parseInstrs 7 xs)
  | _, _ => []

def parseLen : List Bool → List (List Bool)
  | [] => []
  | true :: xs => parseLen xs
  | false :: xs => parseInstrs 2 xs

def parseW : List Bool → List Bool × List (List Bool)
  | [] => ([], [])
  | true :: xs => let p := parseW xs; (true :: p.1, p.2)
  | false :: xs => ([false], parseLen xs)

lemma quote_encodeList_cons (b : Bool) (xs : List Bool) :
    quote (encodeList encodeBool (b :: xs)) = qBit b ++ quote (encodeList encodeBool xs) := by
  simp [encodeList, encodeBool, quote, qBit]

lemma encList_cons (hd : List Bool) (tl : List (List Bool)) :
    encodeList (encodeList encodeBool) (hd :: tl) =
      quote (encodeList encodeBool hd) ++ encodeList (encodeList encodeBool) tl := rfl

lemma consHead_ne_nil (b : Bool) (L : List (List Bool)) : consHead b L ≠ [] := by
  cases L <;> simp [consHead]

lemma parseInstrs_ne_nil (q : Fin 10) (hq : q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8)
    (xs : List Bool) : parseInstrs q xs ≠ [] := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases xs with
    | nil => simp [parseInstrs]
    | cons b xs => cases b <;> simp [parseInstrs, consHead_ne_nil]

lemma run_consHead (b : Bool) (L : List (List Bool)) (hne : L ≠ []) :
    encodeList (encodeList encodeBool) (consHead b L) =
      qBit b ++ encodeList (encodeList encodeBool) L := by
  cases L with
  | nil => exact absurd rfl hne
  | cons hd tl =>
    simp only [consHead, encList_cons, quote_encodeList_cons, List.append_assoc]

lemma parseAdj_run_instrs (xs : List Bool) (q : Fin 10)
    (hq : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9) :
    parseAdj.run q xs = encodeList (encodeList encodeBool) (parseInstrs q xs) := by
  induction xs generalizing q with
  | nil =>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Transducer.run, parseAdj, parseInstrs, encodeList, quote]
  | cons b xs ih =>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases b
      · change qBit false ++ parseAdj.run (7 : Fin 10) xs = _
        rw [ih 7 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 7 (by simp) xs)]
      · change qBit true ++ parseAdj.run (3 : Fin 10) xs = _
        rw [ih 3 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 3 (by simp) xs)]
    · cases b
      · change qBit false ++ parseAdj.run (7 : Fin 10) xs = _
        rw [ih 7 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 7 (by simp) xs)]
      · change qBit true ++ parseAdj.run (4 : Fin 10) xs = _
        rw [ih 4 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 4 (by simp) xs)]
    · cases b
      · change qBit false ++ parseAdj.run (7 : Fin 10) xs = _
        rw [ih 7 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 7 (by simp) xs)]
      · change qBit true ++ parseAdj.run (5 : Fin 10) xs = _
        rw [ih 5 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 5 (by simp) xs)]
    · cases b
      · change qBit false ++ parseAdj.run (7 : Fin 10) xs = _
        rw [ih 7 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 7 (by simp) xs)]
      · change qBit true ++ parseAdj.run (6 : Fin 10) xs = _
        rw [ih 6 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 6 (by simp) xs)]
    · cases b
      · change qBit false ++ parseAdj.run (8 : Fin 10) xs = _
        rw [ih 8 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 8 (by simp) xs)]
      · change [false] ++ parseAdj.run (9 : Fin 10) xs = _
        have h9 : parseInstrs 9 xs = [] := by cases xs <;> rfl
        rw [ih 9 (by simp), h9]
        rfl
    · cases b
      · change (qBit false ++ [false]) ++ parseAdj.run (2 : Fin 10) xs = _
        rw [ih 2 (by simp), parseInstrs]
        simp [encodeList, encodeBool, quote, qBit]
      · change qBit true ++ parseAdj.run (7 : Fin 10) xs = _
        rw [ih 7 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 7 (by simp) xs)]
    · cases b
      · change qBit false ++ parseAdj.run (7 : Fin 10) xs = _
        rw [ih 7 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 7 (by simp) xs)]
      · change qBit true ++ parseAdj.run (8 : Fin 10) xs = _
        rw [ih 8 (by simp), parseInstrs, run_consHead _ _ (parseInstrs_ne_nil 8 (by simp) xs)]
    · cases b <;>
      · change [] ++ parseAdj.run (9 : Fin 10) xs = _
        rw [ih 9 (by simp)]
        simp [parseInstrs, encodeList]

lemma parseAdj_run_len (xs : List Bool) :
    parseAdj.run (1 : Fin 10) xs = encodeList (encodeList encodeBool) (parseLen xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · change [] ++ parseAdj.run (2 : Fin 10) xs = _
      rw [parseAdj_run_instrs xs 2 (by simp)]
      rfl
    · change [] ++ parseAdj.run (1 : Fin 10) xs = _
      rw [ih]
      rfl

lemma parseAdj_run_w (xs : List Bool) :
    parseAdj.run (0 : Fin 10) xs =
      encodePair (encodeList encodeBool) (encodeList (encodeList encodeBool)) (parseW xs) := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · change (qBit false ++ [false]) ++ parseAdj.run (1 : Fin 10) xs = _
      rw [parseAdj_run_len xs]
      simp [parseW, encodePair, encodeList, encodeBool, quote, qBit]
    · change qBit true ++ parseAdj.run (0 : Fin 10) xs = _
      rw [ih]
      simp [parseW, encodePair, quote_encodeList_cons, List.append_assoc]

lemma parseLen_encNat (len : ℕ) (rest : List Bool) :
    parseLen (encNat len ++ rest) = parseInstrs 2 rest := by
  induction len with
  | zero => rfl
  | succ len ih => exact ih

lemma parseW_encNat (w : ℕ) (rest : List Bool) :
    parseW (encNat w ++ rest) = (encNat w, parseLen rest) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    change parseW (true :: (encNat w ++ rest)) = (true :: encNat w, parseLen rest)
    simp only [parseW, ih]

lemma parseInstrs_readArg1 (k : ℕ) (rest : List Bool) :
    parseInstrs 7 (encNat k ++ rest) = (encNat k) :: parseInstrs 2 rest := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change parseInstrs 7 (true :: (encNat k ++ rest)) = (true :: encNat k) :: parseInstrs 2 rest
    simp only [parseInstrs, ih, consHead]

lemma parseInstrs_readArg2 (k : ℕ) (rest : List Bool) :
    parseInstrs 8 (encNat k ++ rest) = consHeadList (encNat k) (parseInstrs 7 rest) := by
  induction k with
  | zero =>
    change parseInstrs 8 (false :: rest) = consHeadList [false] (parseInstrs 7 rest)
    simp only [parseInstrs]
    cases h7 : parseInstrs 7 rest with
    | nil => exact absurd h7 (parseInstrs_ne_nil 7 (by simp) rest)
    | cons hd tl => rfl
  | succ k ih =>
    change parseInstrs 8 (true :: (encNat k ++ rest)) =
      consHeadList (true :: encNat k) (parseInstrs 7 rest)
    rw [parseInstrs, ih, consHead_consHeadList _ _ _ (parseInstrs_ne_nil 7 (by simp) rest)]

lemma parseInstrs_instr {w : ℕ} (g : Instr w) (rest : List Bool) :
    parseInstrs 2 (encInstr g ++ rest) = encInstr g :: parseInstrs 2 rest := by
  cases g with
  | h i =>
    change parseInstrs 2 (false :: (encNat i.val ++ rest)) =
      (false :: encNat i.val) :: parseInstrs 2 rest
    simp only [parseInstrs, parseInstrs_readArg1, consHead]
  | s i =>
    change parseInstrs 2 (true :: false :: (encNat i.val ++ rest)) =
      (true :: false :: encNat i.val) :: parseInstrs 2 rest
    simp only [parseInstrs, parseInstrs_readArg1, consHead]
  | t i =>
    change parseInstrs 2 (true :: true :: false :: (encNat i.val ++ rest)) =
      (true :: true :: false :: encNat i.val) :: parseInstrs 2 rest
    simp only [parseInstrs, parseInstrs_readArg1, consHead]
  | x i =>
    change parseInstrs 2 (true :: true :: true :: false :: (encNat i.val ++ rest)) =
      (true :: true :: true :: false :: encNat i.val) :: parseInstrs 2 rest
    simp only [parseInstrs, parseInstrs_readArg1, consHead]
  | cnot i j _ =>
    change parseInstrs 2 (true :: true :: true :: true :: false ::
        ((encNat i.val ++ encNat j.val) ++ rest)) =
      (true :: true :: true :: true :: false :: (encNat i.val ++ encNat j.val)) ::
        parseInstrs 2 rest
    rw [List.append_assoc]
    simp only [parseInstrs]
    rw [parseInstrs_readArg2, parseInstrs_readArg1]
    rfl

lemma parseInstrs_circ {w : ℕ} (c : List (Instr w)) :
    parseInstrs 2 (c.map encInstr).flatten = c.map encInstr := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [parseInstrs_instr, ih]

lemma parseW_eq {w : ℕ} (c : List (Instr w)) :
    parseW (encNat w ++ encLayer c) = (encNat w, c.map encInstr) := by
  simp only [encLayer, encStr, List.length_map]
  rw [parseW_encNat, parseLen_encNat, parseInstrs_circ]

def expandInstrStr (s : List Bool) : List (List Bool) :=
  if s[0]?.getD false then
    if !(s[1]?.getD true) then [s, s, s]
    else if !(s[2]?.getD true) then [s, s, s, s, s, s, s]
    else [s]
  else [s]

lemma expandInstrStr_encInstr {w : ℕ} (g : Instr w) :
    expandInstrStr (encInstr g) = (instrInv g).map encInstr := by
  cases g with
  | h i => simp [expandInstrStr, encInstr, encNat, instrInv]
  | s i => simp [expandInstrStr, encInstr, encNat, instrInv]
  | t i => simp [expandInstrStr, encInstr, encNat, instrInv]
  | x i => simp [expandInstrStr, encInstr, encNat, instrInv]
  | cnot i j _ => simp [expandInstrStr, encInstr, encNat, instrInv]

lemma circInv_length_le {n : ℕ} (c : List (Instr n)) :
    (circInv c).length ≤ 7 * c.length := by
  induction c with
  | nil => simp [circInv]
  | cons g c ih =>
    have hinv : circInv (g :: c) = circInv c ++ instrInv g := by
      simp [circInv, List.reverse_cons, List.map_append, List.flatten_append]
    have hlen : (instrInv g).length ≤ 7 := by cases g <;> simp [instrInv]
    rw [hinv, List.length_append, List.length_cons]
    omega

@[fun_prop] lemma expandInstrStr_poly : Poly expandInstrStr := by
  unfold expandInstrStr
  fun_prop

/-- The parser as a polynomial-time program from raw strings to (width code, instruction strings). -/
noncomputable def parseWProgram :
    PolyProgram id (encodePair (encodeList encodeBool) (encodeList (encodeList encodeBool))) parseW :=
  parseAdj.program.recode id (fun _ => rfl) (fun xs => parseAdj_run_w xs)

@[fun_prop] lemma parseW_poly : Poly parseW :=
  Poly.of_program (BooleanLists.unpackProgram.comp parseWProgram)

end SCP

namespace SCP

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity ShorCleanCompile
open OAI.MetricKMedian.Binary
open OAI.MetricKMedian.Binary.Automatic

/-! ### Strings of ones -/

/-- `j` ones, indexed by a reference list that is at least `j` long. -/
def onesTo (A : List Bool) (j : ℕ) : List Bool :=
  ((List.range A.length).filter (fun k => decide (k < j))).map (fun _ => true)

lemma range_filter_lt {n j : ℕ} (hj : j ≤ n) :
    (List.range n).filter (fun k => decide (k < j)) = List.range j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [List.range_add, List.filter_append]
  have h1 : (List.range j).filter (fun k => decide (k < j)) = List.range j :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun k => j + k)).filter (fun k => decide (k < j)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]

lemma map_const_true (l : List ℕ) : l.map (fun _ => true) = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [List.replicate_succ, ih]

lemma onesTo_eq (A : List Bool) {j : ℕ} (hj : j ≤ A.length) :
    onesTo A j = List.replicate j true := by
  unfold onesTo
  rw [range_filter_lt hj, map_const_true, List.length_range]

lemma encNat_eq (k : ℕ) : encNat k = List.replicate k true ++ [false] := rfl

/-! ### Instruction strings -/

/-- The code of `CNOT` with control and target given in unary. -/
def cnotStr (a b : List Bool) : List Bool :=
  [true, true, true, true, false] ++ a ++ [false] ++ b ++ [false]

lemma encInstr_cnot {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    encInstr (Instr.cnot i j hij) =
      cnotStr (List.replicate i.val true) (List.replicate j.val true) := by
  simp [encInstr, encNat, cnotStr]

/-- Insert `pre` in front of every symbol that follows a `false` (the first symbol of every wire
field of an instruction code). -/
def shiftZ (pre g : List Bool) : List Bool :=
  (g.zip (true :: g)).flatMap (fun p => (if p.2 then [] else pre) ++ [p.1])

def shR (pre : List Bool) : Bool → List Bool → List Bool
  | _, [] => []
  | prev, b :: l => (if prev then [] else pre) ++ b :: shR pre b l

lemma shR_zip (pre : List Bool) :
    ∀ (g : List Bool) (prev : Bool),
      (g.zip (prev :: g)).flatMap (fun p => (if p.2 then [] else pre) ++ [p.1]) = shR pre prev g := by
  intro g
  induction g with
  | nil => intro prev; rfl
  | cons b l ih =>
    intro prev
    rw [show (b :: l).zip (prev :: b :: l) = (b, prev) :: l.zip (b :: l) from rfl,
      List.flatMap_cons, ih b]
    simp [shR]

lemma shiftZ_eq (pre g : List Bool) : shiftZ pre g = shR pre true g := shR_zip pre g true

lemma shR_encNat (pre : List Bool) (k : ℕ) :
    ∀ (prev : Bool) (rest : List Bool),
      shR pre prev (encNat k ++ rest) =
        (if prev then [] else pre) ++ encNat k ++ shR pre false rest := by
  induction k with
  | zero => intro prev rest; simp [encNat, shR]
  | succ k ih =>
    intro prev rest
    have e1 : encNat (k + 1) ++ rest = true :: (encNat k ++ rest) := by
      simp [encNat, List.replicate_succ]
    rw [e1, shR, ih true rest]
    simp [encNat, List.replicate_succ]

lemma rep_encNat (s i : ℕ) :
    List.replicate s true ++ encNat i = encNat (s + i) := by
  rw [encNat_eq, encNat_eq, List.replicate_add, List.append_assoc]

/-- Relabelling by `i ↦ s + i` inserts `s` ones in front of every wire field. -/
lemma encInstr_shift {a b : ℕ} (e : Fin a ↪ Fin b) (s : ℕ) (he : ∀ i, (e i).val = s + i.val)
    (g : Instr a) :
    encInstr (mapInstr e g) = shiftZ (List.replicate s true) (encInstr g) := by
  rw [shiftZ_eq]
  cases g with
  | h i =>
    simp only [mapInstr, encInstr]
    rw [shR_encNat, ← List.append_nil (encNat i.val), shR_encNat]
    simp [shR, he, rep_encNat]
  | s i =>
    simp only [mapInstr, encInstr]
    rw [shR_encNat, ← List.append_nil (encNat i.val), shR_encNat]
    simp [shR, he, rep_encNat]
  | t i =>
    simp only [mapInstr, encInstr]
    rw [shR_encNat, ← List.append_nil (encNat i.val), shR_encNat]
    simp [shR, he, rep_encNat]
  | x i =>
    simp only [mapInstr, encInstr]
    rw [shR_encNat, ← List.append_nil (encNat i.val), shR_encNat]
    simp [shR, he, rep_encNat]
  | cnot i j hij =>
    simp only [mapInstr, encInstr, List.append_assoc]
    rw [shR_encNat, shR_encNat, ← List.append_nil (encNat j.val), shR_encNat]
    simp [shR, he, rep_encNat]

lemma onWork_encInstr {m W w : ℕ} (c : List (Instr w)) :
    (onWork (m := m) (W := W) c).map encInstr =
      (c.map encInstr).map (shiftZ (List.replicate (m + W) true)) := by
  unfold onWork mapCirc
  rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left (fun g _ => ?_)
  have hcomp : mapInstr (shiftEmb m (W + w) (m + (W + w)) le_rfl)
      (mapInstr (shiftEmb W w (W + w) le_rfl) g) =
      mapInstr ((shiftEmb W w (W + w) le_rfl).trans (shiftEmb m (W + w) (m + (W + w)) le_rfl)) g := by
    cases g <;> rfl
  simp only [Function.comp_apply]
  rw [hcomp, encInstr_shift _ (m + W) (fun i => by
    change m + (W + i.val) = m + W + i.val
    omega)]

lemma circInv_encInstr {n : ℕ} (c : List (Instr n)) :
    (circInv c).map encInstr = (c.map encInstr).reverse.flatMap expandInstrStr := by
  rw [← List.map_reverse, List.flatMap_map]
  simp only [circInv, List.map_flatten, List.map_map, Function.comp_def, expandInstrStr_encInstr]
  rfl

/-! ### The copy layers -/

lemma flatMap_single {α β : Type} (l : List α) (h : α → β) :
    l.flatMap (fun a => [h a]) = l.map h := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma cnotAt_eq {n : ℕ} {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    (cnotAt i j : List (Instr n)) = [Instr.cnot ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Fin.val e))] := by
  unfold cnotAt
  rw [dif_pos ⟨hi, hj, hij⟩]

lemma copyLayer_encInstr {n : ℕ} (src dst len : ℕ) (hs : src + len ≤ n) (hd : dst + len ≤ n)
    (hne : 0 < len → src ≠ dst) :
    (copyLayer src dst len : List (Instr n)).map encInstr =
      (List.range len).map (fun i =>
        cnotStr (List.replicate (src + i) true) (List.replicate (dst + i) true)) := by
  unfold copyLayer
  rw [List.map_flatMap]
  have hone : ∀ a ∈ List.range len, (cnotAt (src + a) (dst + a) : List (Instr n)).map encInstr =
      [cnotStr (List.replicate (src + a) true) (List.replicate (dst + a) true)] := by
    intro a ha
    rw [List.mem_range] at ha
    have hne' : src + a ≠ dst + a := fun h => hne (by omega) (by omega)
    rw [cnotAt_eq (by omega) (by omega) hne']
    simp only [List.map_cons, List.map_nil, encInstr_cnot]
  rw [List.flatMap_congr hone]
  exact flatMap_single _ _

/-! ### The post-processor -/

/-- The instruction codes of the clean circuit, from `A` (`m + W` ones), `mm` (`= m`) and the
instruction codes `gs` of the work circuit. -/
def bodyStr (A : List Bool) (mm : ℕ) (gs : List (List Bool)) : List (List Bool) :=
  ((List.range A.length).filter (fun i => decide (i < mm))).map
      (fun i => cnotStr (onesTo A i) (A ++ onesTo A i)) ++
    gs.map (shiftZ A) ++
    ((List.range A.length).filter (fun i => decide (i < A.length - mm))).map
      (fun i => cnotStr (A ++ onesTo A i) (onesTo A (mm + i))) ++
    (gs.reverse.flatMap expandInstrStr).map (shiftZ A) ++
    ((List.range A.length).filter (fun i => decide (i < mm))).map
      (fun i => cnotStr (onesTo A i) (A ++ onesTo A i))

/-- From `(encNat m ++ encNat W, encNat w ++ encLayer c)` to the code of the clean circuit. -/
def post (p : List Bool × List Bool) : List Bool :=
  p.1.filter (fun b => b) ++ (parseW p.2).1 ++
    ((bodyStr (p.1.filter (fun b => b)) (p.1.findIdx (fun b => !b)) (parseW p.2).2).map
        (fun _ => true) ++ [false]) ++
    (bodyStr (p.1.filter (fun b => b)) (p.1.findIdx (fun b => !b)) (parseW p.2).2).flatMap id

lemma filter_rep (k : ℕ) : (List.replicate k true).filter (fun b => b) = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.filter_cons_of_pos rfl, ih]

lemma filter_encNat2 (m W : ℕ) :
    (encNat m ++ encNat W).filter (fun b => b) = List.replicate (m + W) true := by
  rw [encNat_eq, encNat_eq, List.filter_append, List.filter_append, List.filter_append,
    filter_rep, filter_rep, List.replicate_add]
  simp

lemma findIdx_encNat (m : ℕ) (rest : List Bool) :
    (encNat m ++ rest).findIdx (fun b => !b) = m := by
  induction m with
  | zero =>
    show (false :: rest).findIdx (fun b => !b) = 0
    rw [List.findIdx_cons]; rfl
  | succ m ih =>
    have e1 : encNat (m + 1) ++ rest = true :: (encNat m ++ rest) := by
      simp [encNat, List.replicate_succ]
    rw [e1, List.findIdx_cons, ih]
    rfl

lemma bodyStr_eq {m W w : ℕ} (c : List (Instr w)) (hm : m ≤ w) (hW : W ≤ w) :
    bodyStr (List.replicate (m + W) true) m (c.map encInstr) =
      (cleanCircuit m W c).map encInstr := by
  have hlen : (List.replicate (m + W) true).length = m + W := List.length_replicate
  have hc1 : (copyLayer 0 (m + W) m : List (Instr (m + (W + w)))).map encInstr =
      ((List.range (List.replicate (m + W) true).length).filter (fun i => decide (i < m))).map
        (fun i => cnotStr (onesTo (List.replicate (m + W) true) i)
          (List.replicate (m + W) true ++ onesTo (List.replicate (m + W) true) i)) := by
    rw [copyLayer_encInstr 0 (m + W) m (by omega) (by omega) (fun h => by omega), hlen,
      range_filter_lt (by omega)]
    refine List.map_congr_left (fun i hi => ?_)
    rw [List.mem_range] at hi
    rw [onesTo_eq _ (by rw [hlen]; omega), ← List.replicate_add, Nat.zero_add]
  have hc2 : (copyLayer (m + W) m W : List (Instr (m + (W + w)))).map encInstr =
      ((List.range (List.replicate (m + W) true).length).filter
        (fun i => decide (i < (List.replicate (m + W) true).length - m))).map
        (fun i => cnotStr (List.replicate (m + W) true ++ onesTo (List.replicate (m + W) true) i)
          (onesTo (List.replicate (m + W) true) (m + i))) := by
    rw [copyLayer_encInstr (m + W) m W (by omega) (by omega) (fun h => by omega), hlen,
      show m + W - m = W by omega, range_filter_lt (by omega)]
    refine List.map_congr_left (fun i hi => ?_)
    rw [List.mem_range] at hi
    rw [onesTo_eq _ (by rw [hlen]; omega), onesTo_eq _ (by rw [hlen]; omega),
      ← List.replicate_add]
  unfold cleanCircuit bodyStr
  simp only [List.map_append]
  rw [hc1, hc2, onWork_encInstr, onWork_encInstr, circInv_encInstr]

lemma post_eq {m W w : ℕ} (c : List (Instr w)) (hm : m ≤ w) (hW : W ≤ w) :
    post (encNat m ++ encNat W, encNat w ++ encLayer c) =
      encNat (m + (W + w)) ++ encLayer (cleanCircuit m W c) := by
  unfold post
  dsimp only
  rw [filter_encNat2, findIdx_encNat, parseW_eq, bodyStr_eq c hm hW]
  dsimp only
  have hmap : ((cleanCircuit m W c).map encInstr).map (fun _ => true) =
      List.replicate (cleanCircuit m W c).length true := by
    rw [List.map_map]
    induction (cleanCircuit m W c) with
    | nil => rfl
    | cons _ _ ih => simp [List.replicate_succ, ih]
  have hfl : ((cleanCircuit m W c).map encInstr).flatMap id =
      ((cleanCircuit m W c).map encInstr).flatten := by
    induction ((cleanCircuit m W c).map encInstr) with
    | nil => rfl
    | cons hd tl ih => simp [List.flatMap_cons, List.flatten_cons, ih]
  have hpre : encNat (m + (W + w)) = List.replicate (m + W) true ++ encNat w := by
    rw [rep_encNat, Nat.add_assoc]
  rw [hmap, hfl, hpre]
  simp [encLayer, encStr, encNat, List.append_assoc]

/-! ### Polynomial time -/

lemma onesTo_poly : Poly (fun p : List Bool × ℕ => onesTo p.1 p.2) := by
  unfold onesTo
  have hidx : Poly (fun p : List Bool × ℕ => List.range p.1.length) :=
    Poly.comp (f := fun xs : List Bool => List.range xs.length) (g := fun p : List Bool × ℕ => p.1)
      Poly.list_indices Poly.fst
  have hlt : Poly (fun y : (List Bool × ℕ) × ℕ => decide (y.2 < y.1.2)) :=
    Poly.nat_lt_comp Poly.snd
      (Poly.comp (f := fun p : List Bool × ℕ => p.2) (g := fun y : (List Bool × ℕ) × ℕ => y.1)
        Poly.snd Poly.fst)
  have hfil : Poly (fun p : List Bool × ℕ =>
      (List.range p.1.length).filter (fun k => decide (k < p.2))) :=
    Poly.list_filter hlt hidx
  exact Poly.list_map (f := fun (_ : List Bool × ℕ) (_ : ℕ) => true)
    (Automatic.Poly.const (α := (List Bool × ℕ) × ℕ) (β := Bool) true) hfil

lemma cnotStr_poly : Poly (fun p : List Bool × List Bool => cnotStr p.1 p.2) := by
  unfold cnotStr
  fun_prop

lemma shiftZ_poly : Poly (fun p : List Bool × List Bool => shiftZ p.1 p.2) := by
  unfold shiftZ
  have hz : Poly (fun p : List Bool × List Bool => p.2.zip (true :: p.2)) :=
    Poly.comp (f := fun q : List Bool × List Bool => q.1.zip q.2)
      (g := fun p : List Bool × List Bool => (p.2, true :: p.2)) Poly.list_zip
      (Poly.pair Poly.snd
        (Poly.comp (f := fun q : Bool × List Bool => q.1 :: q.2)
          (g := fun p : List Bool × List Bool => (true, p.2)) Poly.list_cons
          (Poly.pair (Automatic.Poly.const (α := List Bool × List Bool) (β := Bool) true)
            Poly.snd)))
  have hb : Poly (fun y : (List Bool × List Bool) × (Bool × Bool) =>
      (if y.2.2 then [] else y.1.1) ++ [y.2.1]) := by
    fun_prop
  exact Poly.list_flatMap hb hz

lemma app_poly {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a b : α → List β} (ha : Poly a) (hb : Poly b) : Poly (fun x => a x ++ b x) :=
  Poly.comp (f := fun q : List β × List β => q.1 ++ q.2) (g := fun x => (a x, b x))
    Poly.list_append (Poly.pair ha hb)

abbrev BX := List Bool × ℕ × List (List Bool)

lemma bodyStr_poly : Poly (fun x : BX => bodyStr x.1 x.2.1 x.2.2) := by
  unfold bodyStr
  -- projections
  have hA : Poly (fun x : BX => x.1) := Poly.fst
  have hmm : Poly (fun x : BX => x.2.1) :=
    Poly.comp (f := fun q : ℕ × List (List Bool) => q.1) (g := fun x : BX => x.2) Poly.fst Poly.snd
  have hgs : Poly (fun x : BX => x.2.2) :=
    Poly.comp (f := fun q : ℕ × List (List Bool) => q.2) (g := fun x : BX => x.2) Poly.snd Poly.snd
  have hyA : Poly (fun y : BX × ℕ => y.1.1) :=
    Poly.comp (f := fun x : BX => x.1) (g := fun y : BX × ℕ => y.1) hA Poly.fst
  have hymm : Poly (fun y : BX × ℕ => y.1.2.1) :=
    Poly.comp (f := fun x : BX => x.2.1) (g := fun y : BX × ℕ => y.1) hmm Poly.fst
  have hyi : Poly (fun y : BX × ℕ => y.2) := Poly.snd
  have hzA : Poly (fun y : BX × List Bool => y.1.1) :=
    Poly.comp (f := fun x : BX => x.1) (g := fun y : BX × List Bool => y.1) hA Poly.fst
  -- index lists
  have hidx : Poly (fun x : BX => List.range x.1.length) :=
    Poly.comp (f := fun xs : List Bool => List.range xs.length) (g := fun x : BX => x.1)
      Poly.list_indices hA
  have hlen : Poly (fun y : BX × ℕ => y.1.1.length) :=
    Poly.comp (f := List.length) (g := fun y : BX × ℕ => y.1.1) Poly.list_length hyA
  have idx1 : Poly (fun x : BX => (List.range x.1.length).filter (fun i => decide (i < x.2.1))) :=
    Poly.list_filter (Poly.nat_lt_comp hyi hymm) hidx
  have idx2 : Poly (fun x : BX =>
      (List.range x.1.length).filter (fun i => decide (i < x.1.length - x.2.1))) :=
    Poly.list_filter (Poly.nat_lt_comp hyi
      (Poly.comp (f := fun q : ℕ × ℕ => q.1 - q.2) (g := fun y : BX × ℕ => (y.1.1.length, y.1.2.1))
        Poly.nat_sub (Poly.pair hlen hymm))) hidx
  -- entries
  have hO : Poly (fun y : BX × ℕ => onesTo y.1.1 y.2) :=
    Poly.comp (f := fun p : List Bool × ℕ => onesTo p.1 p.2) (g := fun y : BX × ℕ => (y.1.1, y.2))
      onesTo_poly (Poly.pair hyA hyi)
  have hO2 : Poly (fun y : BX × ℕ => onesTo y.1.1 (y.1.2.1 + y.2)) :=
    Poly.comp (f := fun p : List Bool × ℕ => onesTo p.1 p.2)
      (g := fun y : BX × ℕ => (y.1.1, y.1.2.1 + y.2)) onesTo_poly
      (Poly.pair hyA (Poly.comp (f := fun q : ℕ × ℕ => q.1 + q.2)
        (g := fun y : BX × ℕ => (y.1.2.1, y.2)) Poly.nat_add (Poly.pair hymm hyi)))
  have he1 : Poly (fun y : BX × ℕ => cnotStr (onesTo y.1.1 y.2) (y.1.1 ++ onesTo y.1.1 y.2)) :=
    Poly.comp (f := fun p : List Bool × List Bool => cnotStr p.1 p.2)
      (g := fun y : BX × ℕ => (onesTo y.1.1 y.2, y.1.1 ++ onesTo y.1.1 y.2)) cnotStr_poly
      (Poly.pair hO (app_poly hyA hO))
  have he2 : Poly (fun y : BX × ℕ =>
      cnotStr (y.1.1 ++ onesTo y.1.1 y.2) (onesTo y.1.1 (y.1.2.1 + y.2))) :=
    Poly.comp (f := fun p : List Bool × List Bool => cnotStr p.1 p.2)
      (g := fun y : BX × ℕ => (y.1.1 ++ onesTo y.1.1 y.2, onesTo y.1.1 (y.1.2.1 + y.2)))
      cnotStr_poly (Poly.pair (app_poly hyA hO) hO2)
  have hsh : Poly (fun y : BX × List Bool => shiftZ y.1.1 y.2) :=
    Poly.comp (f := fun p : List Bool × List Bool => shiftZ p.1 p.2)
      (g := fun y : BX × List Bool => (y.1.1, y.2)) shiftZ_poly (Poly.pair hzA Poly.snd)
  -- pieces
  have c1 : Poly (fun x : BX => ((List.range x.1.length).filter (fun i => decide (i < x.2.1))).map
      (fun i => cnotStr (onesTo x.1 i) (x.1 ++ onesTo x.1 i))) := Poly.list_map he1 idx1
  have c2 : Poly (fun x : BX =>
      ((List.range x.1.length).filter (fun i => decide (i < x.1.length - x.2.1))).map
        (fun i => cnotStr (x.1 ++ onesTo x.1 i) (onesTo x.1 (x.2.1 + i)))) := Poly.list_map he2 idx2
  have hw1 : Poly (fun x : BX => x.2.2.map (shiftZ x.1)) := Poly.list_map hsh hgs
  have hrev : Poly (fun x : BX => x.2.2.reverse.flatMap expandInstrStr) := by fun_prop
  have hw2 : Poly (fun x : BX => (x.2.2.reverse.flatMap expandInstrStr).map (shiftZ x.1)) :=
    Poly.list_map hsh hrev
  exact app_poly (app_poly (app_poly (app_poly c1 hw1) c2) hw2) c1

abbrev PY := List Bool × List Bool

lemma post_poly : Poly post := by
  unfold post
  have hA : Poly (fun p : PY => p.1.filter (fun b => b)) :=
    Poly.list_filter (f := fun (_ : PY) (b : Bool) => b) Poly.snd Poly.fst
  have hmm : Poly (fun p : PY => p.1.findIdx (fun b => !b)) :=
    Poly.list_findIdx (f := fun (_ : PY) (b : Bool) => !b)
      (Poly.comp (f := fun b : Bool => !b) (g := fun y : PY × Bool => y.2) Poly.bool_not Poly.snd)
      Poly.fst
  have hq : Poly (fun p : PY => parseW p.2) :=
    Poly.comp (f := parseW) (g := fun p : PY => p.2) parseW_poly Poly.snd
  have hq1 : Poly (fun p : PY => (parseW p.2).1) :=
    Poly.comp (f := fun q : List Bool × List (List Bool) => q.1) (g := fun p : PY => parseW p.2)
      Poly.fst hq
  have hq2 : Poly (fun p : PY => (parseW p.2).2) :=
    Poly.comp (f := fun q : List Bool × List (List Bool) => q.2) (g := fun p : PY => parseW p.2)
      Poly.snd hq
  have hB : Poly (fun p : PY =>
      bodyStr (p.1.filter (fun b => b)) (p.1.findIdx (fun b => !b)) (parseW p.2).2) :=
    Poly.comp (f := fun x : BX => bodyStr x.1 x.2.1 x.2.2)
      (g := fun p : PY => (p.1.filter (fun b => b), p.1.findIdx (fun b => !b), (parseW p.2).2))
      bodyStr_poly (Poly.pair hA (Poly.pair hmm hq2))
  have hones : Poly (fun p : PY =>
      (bodyStr (p.1.filter (fun b => b)) (p.1.findIdx (fun b => !b)) (parseW p.2).2).map
        (fun _ => true)) :=
    Poly.list_map (f := fun (_ : PY) (_ : List Bool) => true)
      (Automatic.Poly.const (α := PY × List Bool) (β := Bool) true) hB
  have hflat : Poly (fun p : PY =>
      (bodyStr (p.1.filter (fun b => b)) (p.1.findIdx (fun b => !b)) (parseW p.2).2).flatMap id) :=
    Poly.list_flatMap (f := fun (_ : PY) (l : List Bool) => id l) Poly.snd hB
  exact app_poly (app_poly (app_poly hA hq1)
    (app_poly hones (Automatic.Poly.const (α := PY) (β := List Bool) [false]))) hflat

/-! ### Length -/

lemma copyLayer_length_le {n : ℕ} (src dst len : ℕ) :
    (copyLayer src dst len : List (Instr n)).length ≤ len := by
  unfold copyLayer
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    have h1 : (([len] : List ℕ).flatMap fun i => (cnotAt (src + i) (dst + i) : List (Instr n))).length
        ≤ 1 := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      unfold cnotAt
      split_ifs <;> simp
    omega

lemma cleanCircuit_length_le {w : ℕ} (m W : ℕ) (c : List (Instr w)) :
    (cleanCircuit m W c).length ≤ 2 * m + W + 8 * c.length := by
  unfold cleanCircuit onWork mapCirc
  simp only [List.length_append, List.length_map]
  have h1 := copyLayer_length_le (n := m + (W + w)) 0 (m + W) m
  have h2 := copyLayer_length_le (n := m + (W + w)) (m + W) m W
  have h3 := circInv_length_le c
  omega

lemma bound_mono {L k K c x : ℕ} (hc : c ≤ K) (hx : x ≤ c * (L + 2) ^ c) :
    x ≤ K * (L + k + 2) ^ K := by
  have hB : 1 ≤ L + k + 2 := by omega
  calc x ≤ c * (L + 2) ^ c := hx
    _ ≤ K * (L + k + 2) ^ c := Nat.mul_le_mul hc (Nat.pow_le_pow_left (by omega) c)
    _ ≤ K * (L + k + 2) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hc)

/-! ### The printer -/

theorem printer_proof {P : FieldData → Prop} {mX W : FieldData → ℕ}
    (hfW : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (W D))
    (hfmX : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → f D.encData = encNat (mX D))
    (hWbnd : ∃ c : ℕ, ∀ D, P D → W D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (hmXbnd : ∃ c : ℕ, ∀ D, P D → mX D ≤ c * (Nat.log 2 D.q + 2) ^ c)
    (w : FieldData → ℕ → ℕ) (c : ∀ D k, List (Instr (w D k)))
    (hw : ∀ D, P D → ∀ k, mX D ≤ w D k ∧ W D ≤ w D k)
    (hf : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ D, P D → ∀ k,
      f (D.encData ++ encNat k) = encNat (w D k) ++ encLayer (c D k))
    (hlen : ∃ a : ℕ, ∀ D, P D → ∀ k, (c D k).length ≤ a * (Nat.log 2 D.q + k + 2) ^ a) :
    ∃ (f : Str → Str) (a : ℕ),
      PolyTimeComputable f ∧
      (∀ D, P D → ∀ k, f (D.encData ++ encNat k) =
        encNat (mX D + (W D + w D k)) ++ encLayer (cleanCircuit (mX D) (W D) (c D k))) ∧
      (∀ D, P D → ∀ k, (cleanCircuit (mX D) (W D) (c D k)).length ≤
        a * (Nat.log 2 D.q + k + 2) ^ a) := by
  obtain ⟨fW, hfWp, hfWe⟩ := hfW
  obtain ⟨fm, hfmp, hfme⟩ := hfmX
  obtain ⟨cW, hcW⟩ := hWbnd
  obtain ⟨cm, hcm⟩ := hmXbnd
  obtain ⟨fc, hfcp, hfce⟩ := hf
  obtain ⟨a, ha⟩ := hlen
  have h1 : PolyTimeComputable (fun x => (fun p : Str × Str => p.1 ++ p.2)
      ((fm ∘ IntervalPTGlue.extractData) x, (fW ∘ IntervalPTGlue.extractData) x)) :=
    IntervalPTGlue.pairPost (IntervalPTGlue.onData hfmp) (IntervalPTGlue.onData hfWp)
      (Poly.comp (f := fun q : List Bool × List Bool => q.1 ++ q.2) (g := id) Poly.list_append
        Poly.identity)
  have h2 := IntervalPTGlue.pairPost h1 hfcp post_poly
  refine ⟨_, 11 * (cW + cm + a) + 1, h2, ?_, ?_⟩
  · intro D hD k
    simp only [Function.comp_apply, IntervalPTGlue.extractData_encData, hfme D hD, hfWe D hD,
      hfce D hD k]
    exact post_eq (c D k) (hw D hD k).1 (hw D hD k).2
  · intro D hD k
    set K := cW + cm + a
    set B := Nat.log 2 D.q + k + 2
    have hm : mX D ≤ K * B ^ K := bound_mono (k := k) (show cm ≤ K by omega) (hcm D hD)
    have hW : W D ≤ K * B ^ K := bound_mono (k := k) (show cW ≤ K by omega) (hcW D hD)
    have hc : (c D k).length ≤ K * B ^ K := by
      have hB : 1 ≤ B := by omega
      calc (c D k).length ≤ a * B ^ a := ha D hD k
        _ ≤ K * B ^ K := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hB (by omega))
    have hl := cleanCircuit_length_le (mX D) (W D) (c D k)
    have hB : 1 ≤ B := by omega
    have hpow : B ^ K ≤ B ^ (11 * K + 1) := Nat.pow_le_pow_right hB (by omega)
    have hKB : K * B ^ K ≤ K * B ^ (11 * K + 1) := Nat.mul_le_mul_left _ hpow
    calc (cleanCircuit (mX D) (W D) (c D k)).length ≤ 2 * mX D + W D + 8 * (c D k).length := hl
      _ ≤ 11 * (K * B ^ K) := by omega
      _ ≤ 11 * (K * B ^ (11 * K + 1)) := Nat.mul_le_mul_left _ hKB
      _ ≤ (11 * K + 1) * B ^ (11 * K + 1) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by omega)

end SCP

open GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity

theorem solution
    {P : FieldData→Prop} {mX W : FieldData→ℕ}
    (hfW : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→f D.encData=encNat (W D))
    (hfmX : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→f D.encData=encNat (mX D))
    (hWbnd : ∃ c : ℕ,∀ D,P D→W D ≤ c*(Nat.log 2 D.q+2)^c)
    (hmXbnd : ∃ c : ℕ,∀ D,P D→mX D ≤ c*(Nat.log 2 D.q+2)^c)
    (w : FieldData→ℕ→ℕ) (c : ∀ D k,List (Instr (w D k)))
    (hw : ∀ D,P D→∀ k,mX D ≤ w D k ∧ W D ≤ w D k)
    (hf : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→∀ k,
      f (D.encData++encNat k)=encNat (w D k)++encLayer (c D k))
    (hlen : ∃ a : ℕ,∀ D,P D→∀ k,(c D k).length ≤ a*(Nat.log 2 D.q+k+2)^a) :
    ∃ (f : Str→Str) (a : ℕ),
      PolyTimeComputable f ∧
      (∀ D,P D→∀ k,f (D.encData++encNat k)=
        encNat (mX D+(W D+w D k))++encLayer (ShorCleanCompile.cleanCircuit (mX D) (W D) (c D k))) ∧
      (∀ D,P D→∀ k,(ShorCleanCompile.cleanCircuit (mX D) (W D) (c D k)).length ≤
        a*(Nat.log 2 D.q+k+2)^a) :=
  SCP.printer_proof hfW hfmX hWbnd hmXbnd w c hw hf hlen
