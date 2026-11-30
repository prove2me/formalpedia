-- Prove2me | Definitions.hex_4d.hex_86.Def_CMatch_COMP
-- name    : CMatch_COMP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:38:46.070324+00:00
-- url     : https://prove2.me/theorems/4d867370-d3da-5d22-b84c-b6e6e4dcfd3a
-- title:
--   Catalytic matching: compiler from L1 to catalytic machines
-- statement:
--   Proves that every L1 program running with word size $c\log(|x|+2)$ is simulated by a catalytic machine of the platform model with polynomial overhead in time and $O(\log |x|)$ work space, restoring exactly the same catalyst and output. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
abbrev Q := Bool × Bool
structure SwSpec (d : ℕ) where
  F : Q → (Fin (2*d+6) → Bool) → Q × (Fin (d+3) → Bool)
  q0 : Q
  br : Q → Bool
structure Sens where
  i : Option Bool
  c : Option Bool
  io : Bool
  co : Bool
inductive Prim
  | inL | inR | catL | catR | catW (b : Bool) | emit (b : Bool)
inductive AI (d : ℕ)
  | sweep (s : SwSpec d) (j : ℕ)
  | prim (o : Prim)
  | test (p : Sens → Bool) (j : ℕ)
  | jmp (j : ℕ)
inductive Micro (d : ℕ)
  | start
  | rd (k : Fin (2*d+6)) (q : Q) (W : Fin (2*d+6) → Bool)
  | back (k : Fin (2*d+6)) (q : Q) (W : Fin (2*d+6) → Bool)
  | wr (k : Fin (d+3)) (q : Q) (W : Fin (2*d+6) → Bool)
  | ret (q : Q)
  deriving Fintype, DecidableEq
structure Act (S : Type) where
  next : Option S
  ww : Bool
  cw : Option Bool
  im : Move
  wm : Move
  cm : Move
  em : Option Bool
def tgt (len j : ℕ) : Fin (len+1) := ⟨min j len, by omega⟩
variable {d : ℕ}
def stayAct {S : Type} (nx : Option S) (ws : Bool) : Act S :=
  ⟨nx, ws, none, .stay, .stay, .stay, none⟩
def primAct {S : Type} (nx : S) (o : Prim) (sn : Sens) (ws : Bool) : Act S :=
  match o with
  | .inL => ⟨some nx, ws, none, .left, .stay, .stay, none⟩
  | .inR => ⟨some nx, ws, none, (if sn.i = none ∧ sn.io = false then .stay else .right), .stay, .stay, none⟩
  | .catL => ⟨some nx, ws, none, .stay, .stay, .left, none⟩
  | .catR => ⟨some nx, ws, none, .stay, .stay, (if sn.c = none then .stay else .right), none⟩
  | .catW b => ⟨some nx, ws, (if sn.c = none then none else some b), .stay, .stay, .stay, none⟩
  | .emit b => ⟨some nx, ws, none, .stay, .stay, .stay, some b⟩
def sweepAct {S : Type} (s : SwSpec d) (nxT nxF : S) (mk : Micro d → S) :
    Micro d → Bool → Bool → Act S
  | .start, ws, _ =>
      ⟨some (mk (.rd ⟨1, by omega⟩ s.q0 (Function.update (fun _ => false) ⟨0, by omega⟩ ws))),
        ws, none, .stay, .right, .stay, none⟩
  | .rd k q W, ws, _ =>
      let W' := Function.update W k ws
      if h : k.val + 1 < 2*d+6 then
        ⟨some (mk (.rd ⟨k.val+1, h⟩ q W')), ws, none, .stay, .right, .stay, none⟩
      else
        ⟨some (mk (.back ⟨2*d+4, by omega⟩ q W')), ws, none, .stay, .left, .stay, none⟩
  | .back k q W, ws, _ =>
      if k.val ≤ 1 then ⟨some (mk (.wr ⟨0, by omega⟩ q W)), ws, none, .stay, .left, .stay, none⟩
      else ⟨some (mk (.back ⟨k.val - 1, by omega⟩ q W)), ws, none, .stay, .left, .stay, none⟩
  | .wr k q W, _, _ =>
      let r := s.F q W
      if h : k.val + 1 < d+3 then
        ⟨some (mk (.wr ⟨k.val+1, h⟩ q W)), r.2 k, none, .stay, .right, .stay, none⟩
      else if W ⟨0, by omega⟩ then
        ⟨some (mk (.rd ⟨0, by omega⟩ r.1 W)), r.2 k, none, .stay, .right, .stay, none⟩
      else
        ⟨some (mk (.ret r.1)), r.2 k, none, .stay, .right, .stay, none⟩
  | .ret q, ws, wo =>
      if wo then stayAct (some (if s.br q then nxT else nxF)) ws
      else ⟨some (mk (.ret q)), ws, none, .stay, .left, .stay, none⟩
def hstep (code : List (AI d)) (σ : Fin (code.length+1) × Micro d) (sn : Sens) (ws wo : Bool) :
    Act (Fin (code.length+1) × Micro d) :=
  let pc := σ.1.val
  let len := code.length
  match code[pc]? with
  | none => stayAct none ws
  | some (.jmp j) => stayAct (some (tgt len j, .start)) ws
  | some (.test p j) => stayAct (some (if p sn then tgt len (pc+1) else tgt len j, .start)) ws
  | some (.prim o) => primAct (tgt len (pc+1), .start) o sn ws
  | some (.sweep s j) => sweepAct s (tgt len (pc+1), .start) (tgt len j, .start)
      (fun μ => (σ.1, μ)) σ.2 ws wo
structure HC (S : Type) where
  st : Option S
  ih : ℕ
  wh : ℕ
  ch : ℕ
  work : ℕ → Bool
  cat : List Bool
  out : List Bool
def sensOf {S : Type} (x : List Bool) (h : HC S) : Sens :=
  ⟨if h.ih = 0 then none else x[h.ih - 1]?, h.cat[h.ch]?, h.ih == 0, h.ch == 0⟩
def applyAct {S : Type} (x : List Bool) (h : HC S) (a : Act S) : Option (HC S) :=
  if a.im.apply h.ih ≤ x.length + 1 ∧ a.cm.apply h.ch ≤ h.cat.length ∧
      (a.cw.isSome → h.ch < h.cat.length) then
    some ⟨a.next, a.im.apply h.ih, a.wm.apply h.wh, a.cm.apply h.ch,
      Function.update h.work h.wh a.ww,
      (match a.cw with | none => h.cat | some b => h.cat.set h.ch b),
      h.out ++ a.em.toList⟩
  else none
def hstepC (code : List (AI d)) (x : List Bool) (h : HC (Fin (code.length+1) × Micro d)) :
    Option (HC (Fin (code.length+1) × Micro d)) :=
  match h.st with
  | none => some h
  | some σ => applyAct x h (hstep code σ
      ⟨if h.ih = 0 then none else x[h.ih - 1]?, h.cat[h.ch]?, h.ih == 0, h.ch == 0⟩
      (h.work h.wh) (h.wh == 0))
abbrev StT (code : List (AI d)) := Fin (code.length+1) × Micro d
noncomputable def eqv (code : List (AI d)) : StT code ≃ Fin (Fintype.card (StT code)) :=
  Fintype.equivFin _
noncomputable def mkMachine (code : List (AI d)) : Machine where
  states := Fintype.card (StT code)
  start := eqv code (⟨0, by omega⟩, .start)
  table := fun q i ws cs io wo co =>
    let a := hstep code ((eqv code).symm q) ⟨i, cs, io, co⟩ ws wo
    ⟨a.next.map (eqv code), a.ww, a.cw, a.im, a.wm, a.cm, a.em⟩
noncomputable def toCfg (code : List (AI d)) (h : HC (StT code)) : Configuration (mkMachine code) :=
  ⟨h.st.map (eqv code), h.ih, h.wh, h.ch, h.work, h.cat, h.out⟩
theorem step_toCfg (code : List (AI d)) (x : List Bool) (h : HC (StT code)) :
    (mkMachine code).step x (toCfg code h) = (hstepC code x h).map (toCfg code) := by
  rcases h with ⟨st, ih, wh, ch, work, cat, out⟩
  cases st with
  | none => rfl
  | some σ =>
    dsimp only [Machine.step, toCfg, Option.map, hstepC, applyAct, mkMachine]
    simp only [Equiv.symm_apply_apply]
    generalize hstep code σ _ (work wh) (wh == 0) = A
    split_ifs <;> rfl
def iter {α : Type} (f : α → Option α) : ℕ → α → Option α
  | 0, a => some a
  | n+1, a => (iter f n a).bind f
theorem iter_add {α : Type} (f : α → Option α) (a : α) (m n : ℕ) :
    iter f (m + n) a = (iter f m a).bind (iter f n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih =>
    show (iter f (m + n) a).bind f = (iter f m a).bind (fun b => (iter f n b).bind f)
    rw [ih]
    cases iter f m a <;> simp
def RunsTo {α : Type} (f : α → Option α) (wh : α → ℕ) (a b : α) (n B : ℕ) : Prop :=
  iter f n a = some b ∧ ∀ k ≤ n, ∀ g, iter f k a = some g → wh g < B
theorem RunsTo.trans {α : Type} {f : α → Option α} {wh : α → ℕ} {a b c : α} {m n B : ℕ}
    (h1 : RunsTo f wh a b m B) (h2 : RunsTo f wh b c n B) : RunsTo f wh a c (m+n) B := by
  refine ⟨by rw [iter_add, h1.1]; simpa using h2.1, ?_⟩
  intro k hk g hg
  by_cases hkm : k ≤ m
  · exact h1.2 k hkm g hg
  · obtain ⟨j, rfl⟩ : ∃ j, k = m + j := ⟨k - m, by omega⟩
    rw [iter_add, h1.1] at hg
    exact h2.2 j (by omega) g (by simpa using hg)
theorem RunsTo.mono {α : Type} {f : α → Option α} {wh : α → ℕ} {a b : α} {n B B' : ℕ}
    (h : RunsTo f wh a b n B) (hB : B ≤ B') : RunsTo f wh a b n B' :=
  ⟨h.1, fun k hk g hg => lt_of_lt_of_le (h.2 k hk g hg) hB⟩
theorem RunsTo.refl {α : Type} {f : α → Option α} {wh : α → ℕ} (a : α) {B : ℕ}
    (h : wh a < B) : RunsTo f wh a a 0 B :=
  ⟨rfl, fun k hk g hg => by
    have : k = 0 := by omega
    subst this; simp [iter] at hg; subst hg; exact h⟩
theorem RunsTo.single {α : Type} {f : α → Option α} {wh : α → ℕ} {a b : α} {B : ℕ}
    (hf : f a = some b) (ha : wh a < B) (hb : wh b < B) : RunsTo f wh a b 1 B :=
  ⟨by simp [iter, hf], fun k hk g hg => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simp [iter] at hg; subst hg; exact ha
    · simp [iter, hf] at hg; subst hg; exact hb⟩
theorem run_eq_iter (code : List (AI d)) (x τ : List Bool) (t : ℕ) :
    (mkMachine code).run x τ t =
      (iter (hstepC code x) t ⟨some (⟨0, by omega⟩, .start), 0, 0, 0, fun _ => false, τ, []⟩).map
        (toCfg code) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [Machine.run, iter, ih]
    cases iter (hstepC code x) t _ with
    | none => simp
    | some h => simp [step_toCfg]
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d : ℕ} (code : List (AI d)) (x : List Bool) (pc : Fin (code.length+1))
  (s : SwSpec d) (j : ℕ) (ih ch : ℕ) (cat out : List Bool)
def cf (μ : Micro d) (wh : ℕ) (T : ℕ → Bool) : HC (StT code) := ⟨some (pc, μ), ih, wh, ch, T, cat, out⟩
abbrev nxT : StT code := (tgt code.length (pc.val+1), .start)
abbrev nxF : StT code := (tgt code.length j, .start)
theorem sweepAct_shape (nT nF : StT code) (mk : Micro d → StT code) (μ : Micro d) (ws wo : Bool) :
    (sweepAct s nT nF mk μ ws wo).im = .stay ∧ (sweepAct s nT nF mk μ ws wo).cm = .stay ∧
    (sweepAct s nT nF mk μ ws wo).cw = none ∧ (sweepAct s nT nF mk μ ws wo).em = none := by
  cases μ <;> simp only [sweepAct, stayAct] <;> (try split_ifs) <;> simp
variable {code x pc s j ih ch cat out}
theorem step_sw (hcode : code[pc.val]? = some (.sweep s j)) (hih : ih ≤ x.length + 1)
    (hch : ch ≤ cat.length) (μ : Micro d) (wh : ℕ) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out μ wh T) =
      let A := sweepAct s (nxT code pc) (nxF code j) (fun μ => (pc, μ)) μ (T wh) (wh == 0)
      some ⟨A.next, ih, A.wm.apply wh, ch, Function.update T wh A.ww, cat, out⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := sweepAct_shape code s (nxT code pc) (nxF code j) (fun μ => (pc, μ)) μ
    (T wh) (wh == 0)
  simp only [hstepC, cf, hstep, hcode, applyAct, h1, h2, h3, h4, Move.apply]
  rw [if_pos (by simp [hih, hch])]
  simp
section steps
variable (hcode : code[pc.val]? = some (.sweep s j)) (hih : ih ≤ x.length + 1)
  (hch : ch ≤ cat.length)
include hcode hih hch
theorem st_start (wh : ℕ) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out .start wh T) =
      some (cf code pc ih ch cat out (.rd ⟨1, by omega⟩ s.q0
        (Function.update (fun _ => false) ⟨0, by omega⟩ (T wh))) (wh+1) T) := by
  rw [step_sw hcode hih hch]; simp [sweepAct, cf, Move.apply]
theorem st_rd (k : Fin (2*d+6)) (hk : k.val + 1 < 2*d+6) (q : Q) (W : Fin (2*d+6) → Bool)
    (wh : ℕ) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out (.rd k q W) wh T) =
      some (cf code pc ih ch cat out (.rd ⟨k.val+1, hk⟩ q (Function.update W k (T wh))) (wh+1) T) := by
  rw [step_sw hcode hih hch]; simp [sweepAct, cf, Move.apply, hk]
theorem st_rd_last (k : Fin (2*d+6)) (hk : ¬ k.val + 1 < 2*d+6) (q : Q) (W : Fin (2*d+6) → Bool)
    (wh : ℕ) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out (.rd k q W) wh T) =
      some (cf code pc ih ch cat out (.back ⟨2*d+4, by omega⟩ q (Function.update W k (T wh)))
        (wh-1) T) := by
  rw [step_sw hcode hih hch]; simp [sweepAct, cf, Move.apply, hk]
theorem st_back_one (k : Fin (2*d+6)) (hk : k.val ≤ 1) (q : Q) (W : Fin (2*d+6) → Bool)
    (wh : ℕ) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out (.back k q W) wh T) =
      some (cf code pc ih ch cat out (.wr ⟨0, by omega⟩ q W) (wh-1) T) := by
  rw [step_sw hcode hih hch]; simp [sweepAct, cf, Move.apply, hk]
theorem st_back (k : Fin (2*d+6)) (hk : ¬ k.val ≤ 1) (q : Q) (W : Fin (2*d+6) → Bool)
    (wh : ℕ) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out (.back k q W) wh T) =
      some (cf code pc ih ch cat out (.back ⟨k.val - 1, by omega⟩ q W) (wh-1) T) := by
  rw [step_sw hcode hih hch]; simp [sweepAct, cf, Move.apply, hk]
theorem st_wr (k : Fin (d+3)) (hk : k.val + 1 < d+3) (q : Q) (W : Fin (2*d+6) → Bool)
    (wh : ℕ) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out (.wr k q W) wh T) =
      some (cf code pc ih ch cat out (.wr ⟨k.val+1, hk⟩ q W) (wh+1)
        (Function.update T wh ((s.F q W).2 k))) := by
  rw [step_sw hcode hih hch]; simp [sweepAct, cf, Move.apply, hk]
theorem st_wr_last (k : Fin (d+3)) (hk : ¬ k.val + 1 < d+3) (q : Q) (W : Fin (2*d+6) → Bool)
    (wh : ℕ) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out (.wr k q W) wh T) =
      some (cf code pc ih ch cat out
        (if W ⟨0, by omega⟩ then .rd ⟨0, by omega⟩ (s.F q W).1 W else .ret (s.F q W).1) (wh+1)
        (Function.update T wh ((s.F q W).2 k))) := by
  rw [step_sw hcode hih hch]
  simp only [sweepAct]
  rw [dif_neg hk]
  by_cases hw : W ⟨0, by omega⟩ = true
  · rw [if_pos hw, if_pos hw]; simp [cf, Move.apply]
  · rw [if_neg hw, if_neg hw]; simp [cf, Move.apply]
theorem st_ret_pos (q : Q) (wh : ℕ) (hwh : wh ≠ 0) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out (.ret q) wh T) =
      some (cf code pc ih ch cat out (.ret q) (wh-1) T) := by
  rw [step_sw hcode hih hch]; simp [sweepAct, cf, Move.apply, hwh]
theorem st_ret_zero (q : Q) (T : ℕ → Bool) :
    hstepC code x (cf code pc ih ch cat out (.ret q) 0 T) =
      some ⟨some (if s.br q then nxT code pc else nxF code j), ih, 0, ch, T, cat, out⟩ := by
  rw [step_sw hcode hih hch]; simp [sweepAct, Move.apply, stayAct]
end steps
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d : ℕ} {code : List (AI d)} {x : List Bool} {pc : Fin (code.length+1)}
  {s : SwSpec d} {j : ℕ} {ih ch : ℕ} {cat out : List Bool}
def win (T : ℕ → Bool) (p : ℕ) : Fin (2*d+6) → Bool := fun i => T (p + i.val)
def wtape (T : ℕ → Bool) (p : ℕ) (col : Fin (d+3) → Bool) (k : ℕ) : ℕ → Bool :=
  fun y => if h : p ≤ y ∧ y < p + k ∧ y - p < d+3 then col ⟨y - p, h.2.2⟩ else T y
theorem wtape_zero (T : ℕ → Bool) (p : ℕ) (col : Fin (d+3) → Bool) : wtape T p col 0 = T := by
  funext y; simp [wtape]; intro h1 h2; omega
theorem wtape_succ (T : ℕ → Bool) (p : ℕ) (col : Fin (d+3) → Bool) (k : ℕ) (hk : k < d+3) :
    Function.update (wtape T p col k) (p+k) (col ⟨k, hk⟩) = wtape T p col (k+1) := by
  funext y
  by_cases hy : y = p + k
  · subst hy; simp [wtape, hk]
  · rw [Function.update_of_ne hy]
    simp only [wtape]
    by_cases h1 : p ≤ y ∧ y < p + k ∧ y - p < d + 3
    · rw [dif_pos h1, dif_pos ⟨h1.1, by omega, h1.2.2⟩]
    · rw [dif_neg h1, dif_neg (by omega)]
section
variable (hcode : code[pc.val]? = some (.sweep s j)) (hih : ih ≤ x.length + 1)
  (hch : ch ≤ cat.length)
include hcode hih hch
theorem rd_pass (p : ℕ) (q : Q) (T : ℕ → Bool) (B : ℕ) (hB : p + 2*d+6 ≤ B) :
    ∀ m k (hk : k < 2*d+6) (W : Fin (2*d+6) → Bool), k + m = 2*d+5 →
      (∀ i (hi : i < k), W ⟨i, by omega⟩ = T (p+i)) →
      RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.rd ⟨k, hk⟩ q W) (p+k) T)
        ((cf code pc ih ch cat out) (.back ⟨2*d+4, by omega⟩ q (win T p)) (p+2*d+4) T) (m+1) B := by
  intro m
  induction m with
  | zero =>
    intro k hk W hkm hW
    apply RunsTo.single
    · have hWe : Function.update W ⟨k, hk⟩ (T (p+k)) = win T p := by
        funext i
        by_cases hi : i = ⟨k, hk⟩
        · subst hi; simp [win]
        · rw [Function.update_of_ne hi]
          have : i.val < k := by
            have := i.isLt; have : i.val ≠ k := fun h => hi (Fin.ext h); omega
          rw [hW i.val this]; rfl
      rw [st_rd_last hcode hih hch _ (by simp; omega), hWe, show p+k-1 = p+2*d+4 by omega]
    · simp [cf]; omega
    · simp [cf]; omega
  | succ m ih' =>
    intro k hk W hkm hW
    have hk1 : k + 1 < 2*d+6 := by omega
    have h1 : RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.rd ⟨k, hk⟩ q W) (p+k) T)
        ((cf code pc ih ch cat out) (.rd ⟨k+1, hk1⟩ q (Function.update W ⟨k, hk⟩ (T (p+k)))) (p+(k+1)) T) 1 B := by
      apply RunsTo.single
      · rw [st_rd hcode hih hch _ hk1]; rfl
      · simp [cf]; omega
      · simp [cf]; omega
    have h2 := ih' (k+1) hk1 (Function.update W ⟨k, hk⟩ (T (p+k))) (by omega) (by
      intro i hi
      by_cases hik : i = k
      · subst hik; simp
      · rw [Function.update_of_ne (by intro h; exact hik (congrArg Fin.val h))]
        exact hW i (by omega))
    have := h1.trans h2
    rwa [show 1 + (m+1) = m+1+1 by omega] at this
theorem back_pass (p : ℕ) (q : Q) (W : Fin (2*d+6) → Bool) (T : ℕ → Bool) (B : ℕ)
    (hB : p + 2*d+6 ≤ B) :
    ∀ k (hk : k < 2*d+6), 1 ≤ k →
      RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.back ⟨k, hk⟩ q W) (p+k) T) ((cf code pc ih ch cat out) (.wr ⟨0, by omega⟩ q W) p T) k B := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih' =>
    intro hk h1
    by_cases hk0 : k = 0
    · subst hk0
      apply RunsTo.single
      · rw [st_back_one hcode hih hch _ (by simp)]; rfl
      · simp [cf]; omega
      · simp [cf]; omega
    · have h1' : RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.back ⟨k+1, hk⟩ q W) (p+(k+1)) T)
          ((cf code pc ih ch cat out) (.back ⟨k, by omega⟩ q W) (p+k) T) 1 B := by
        apply RunsTo.single
        · rw [st_back hcode hih hch _ (by simp; omega)]; rfl
        · simp [cf]; omega
        · simp [cf]; omega
      have := h1'.trans (ih' (by omega) (by omega))
      rwa [show 1 + k = k + 1 by omega] at this
theorem wr_pass (p : ℕ) (q : Q) (W : Fin (2*d+6) → Bool) (T : ℕ → Bool) (B : ℕ)
    (hB : p + 2*d+6 ≤ B) :
    ∀ m k (hk : k < d+3), k + m = d+2 →
      RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.wr ⟨k, hk⟩ q W) (p+k) (wtape T p (s.F q W).2 k))
        ((cf code pc ih ch cat out) (if W ⟨0, by omega⟩ then .rd ⟨0, by omega⟩ (s.F q W).1 W else .ret (s.F q W).1)
          (p+(d+3)) (wtape T p (s.F q W).2 (d+3))) (m+1) B := by
  intro m
  induction m with
  | zero =>
    intro k hk hkm
    have : k = d+2 := by omega
    subst this
    apply RunsTo.single
    · rw [st_wr_last hcode hih hch _ (by simp)]
      rw [wtape_succ _ _ _ _ hk, show p+(d+2)+1 = p+(d+3) by omega]
    · simp [cf]; omega
    · simp [cf]; omega
  | succ m ih' =>
    intro k hk hkm
    have hk1 : k + 1 < d+3 := by omega
    have h1 : RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.wr ⟨k, hk⟩ q W) (p+k) (wtape T p (s.F q W).2 k))
        ((cf code pc ih ch cat out) (.wr ⟨k+1, hk1⟩ q W) (p+(k+1)) (wtape T p (s.F q W).2 (k+1))) 1 B := by
      apply RunsTo.single
      · rw [st_wr hcode hih hch _ hk1, wtape_succ _ _ _ _ hk]; rfl
      · simp [cf]; omega
      · simp [cf]; omega
    have := h1.trans (ih' (k+1) hk1 (by omega))
    rwa [show 1 + (m+1) = m+1+1 by omega] at this
theorem col_from_rd1 (p : ℕ) (q : Q) (W : Fin (2*d+6) → Bool) (T : ℕ → Bool) (B : ℕ)
    (hB : p + 2*d+6 ≤ B) (hW : W ⟨0, by omega⟩ = T p) :
    RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.rd ⟨1, by omega⟩ q W) (p+1) T)
      ((cf code pc ih ch cat out) (if T p then .rd ⟨0, by omega⟩ (s.F q (win T p)).1 (win T p)
            else .ret (s.F q (win T p)).1)
        (p+(d+3)) (wtape T p (s.F q (win T p)).2 (d+3))) (5*d+12) B := by
  have h1 := rd_pass (out := out) hcode hih hch p q T B hB (2*d+4) 1 (by omega) W (by omega) (by
    intro i hi; have : i = 0 := by omega
    subst this; simpa using hW)
  have h2 := back_pass (out := out) hcode hih hch p q (win T p) T B hB (2*d+4) (by omega) (by omega)
  have h3 := wr_pass (out := out) hcode hih hch p q (win T p) T B hB (d+2) 0 (by omega) (by omega)
  rw [wtape_zero] at h3
  simp only [Nat.add_zero] at h3
  have hwin : win (d := d) T p ⟨0, by omega⟩ = T p := by simp [win]
  rw [hwin] at h3
  rw [show p + (2*d+4) = p+2*d+4 by omega] at h2
  have := (h1.trans h2).trans h3
  rwa [show 2*d+4+1 + (2*d+4) + (d+2+1) = 5*d+12 by omega] at this
theorem col_rd0 (p : ℕ) (q : Q) (W : Fin (2*d+6) → Bool) (T : ℕ → Bool) (B : ℕ)
    (hB : p + 2*d+6 ≤ B) :
    RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.rd ⟨0, by omega⟩ q W) p T)
      ((cf code pc ih ch cat out) (if T p then .rd ⟨0, by omega⟩ (s.F q (win T p)).1 (win T p)
            else .ret (s.F q (win T p)).1)
        (p+(d+3)) (wtape T p (s.F q (win T p)).2 (d+3))) (5*d+13) B := by
  have h0 : RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.rd ⟨0, by omega⟩ q W) p T)
      ((cf code pc ih ch cat out) (.rd ⟨1, by omega⟩ q (Function.update W ⟨0, by omega⟩ (T p))) (p+1) T) 1 B := by
    apply RunsTo.single
    · rw [st_rd hcode hih hch _ (by simp)]
    · simp [cf]; omega
    · simp [cf]; omega
  have := h0.trans (col_from_rd1 (out := out) hcode hih hch p q _ T B hB (by simp))
  rwa [show 1 + (5*d+12) = 5*d+13 by omega] at this
theorem col_start (T : ℕ → Bool) (B : ℕ) (hB : 2*d+6 ≤ B) :
    RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) .start 0 T)
      ((cf code pc ih ch cat out) (if T 0 then .rd ⟨0, by omega⟩ (s.F s.q0 (win T 0)).1 (win T 0)
            else .ret (s.F s.q0 (win T 0)).1)
        (0+(d+3)) (wtape T 0 (s.F s.q0 (win T 0)).2 (d+3))) (5*d+13) B := by
  have h0 : RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) .start 0 T)
      ((cf code pc ih ch cat out) (.rd ⟨1, by omega⟩ s.q0 (Function.update (fun _ => false) ⟨0, by omega⟩ (T 0))) (0+1) T)
      1 B := by
    apply RunsTo.single
    · rw [st_start hcode hih hch]
    · simp [cf]; omega
    · simp [cf]; omega
  have := h0.trans (col_from_rd1 (out := out) hcode hih hch 0 s.q0 _ T B (by omega) (by simp))
  rwa [show 1 + (5*d+12) = 5*d+13 by omega] at this
theorem ret_pass (q : Q) (T : ℕ → Bool) (B : ℕ) :
    ∀ y, y < B → RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.ret q) y T)
      ⟨some (if s.br q then nxT code pc else nxF code j), ih, 0, ch, T, cat, out⟩ (y+1) B := by
  intro y
  induction y with
  | zero =>
    intro hB
    exact RunsTo.single (st_ret_zero hcode hih hch q T) (by simp [cf]; omega) (by simp; omega)
  | succ y ih' =>
    intro hB
    have h1 : RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.ret q) (y+1) T) ((cf code pc ih ch cat out) (.ret q) y T) 1 B :=
      RunsTo.single (by rw [st_ret_pos hcode hih hch q (y+1) (by omega)]; rfl)
        (by simp [cf]; omega) (by simp [cf]; omega)
    have := h1.trans (ih' (by omega))
    rwa [show 1 + (y+1) = y+1+1 by omega] at this
end
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d : ℕ}
def qs (s : SwSpec d) (T : ℕ → Bool) : ℕ → Q
  | 0 => s.q0
  | i+1 => (s.F (qs s T i) (win T ((d+3)*i))).1
def mix (s : SwSpec d) (T : ℕ → Bool) : ℕ → ℕ → Bool
  | 0 => T
  | n+1 => wtape (mix s T n) ((d+3)*n) (s.F (qs s T n) (win T ((d+3)*n))).2 (d+3)
theorem mix_ge (s : SwSpec d) (T : ℕ → Bool) : ∀ n y, (d+3)*n ≤ y → mix s T n y = T y := by
  intro n
  induction n with
  | zero => intro y _; rfl
  | succ n ih =>
    intro y hy
    simp only [mix, wtape]
    rw [dif_neg (by intro h; rw [Nat.mul_succ] at hy; omega)]
    exact ih y (by rw [Nat.mul_succ] at hy; omega)
theorem mix_col (s : SwSpec d) (T : ℕ → Bool) : ∀ n i k (hk : k < d+3), i < n →
    mix s T n ((d+3)*i + k) = (s.F (qs s T i) (win T ((d+3)*i))).2 ⟨k, hk⟩ := by
  intro n
  induction n with
  | zero => intro i k hk h; omega
  | succ n ih =>
    intro i k hk hi
    simp only [mix, wtape]
    by_cases hin : i = n
    · subst hin
      rw [dif_pos (by omega)]
      simp
    · rw [dif_neg (by
        intro h
        have : (d+3)*i + (d+3) ≤ (d+3)*n := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        omega)]
      exact ih i k hk (by omega)
theorem win_mix (s : SwSpec d) (T : ℕ → Bool) (n : ℕ) :
    win (d := d) (mix s T n) ((d+3)*n) = win T ((d+3)*n) := by
  funext i; simp only [win]; exact mix_ge s T n _ (by omega)
def sweepTime (d m : ℕ) : ℕ := (m+1)*(5*d+13) + (d+3)*(m+1) + 1
variable {code : List (AI d)} {x : List Bool} {pc : Fin (code.length+1)}
  {s : SwSpec d} {j : ℕ} {ih ch : ℕ} {cat out : List Bool}
section
variable (hcode : code[pc.val]? = some (.sweep s j)) (hih : ih ≤ x.length + 1)
  (hch : ch ≤ cat.length)
include hcode hih hch
theorem cols_from (T : ℕ → Bool) (m B : ℕ) (hm : ∀ i < m, T ((d+3)*i) = true)
    (hm' : T ((d+3)*m) = false) (hB : (d+3)*(m+2) ≤ B) :
    ∀ n i (W : Fin (2*d+6) → Bool), i + n = m →
      RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) (.rd ⟨0, by omega⟩ (qs s T i) W) ((d+3)*i) (mix s T i))
        ⟨some (if s.br (qs s T (m+1)) then nxT code pc else nxF code j), ih, 0, ch,
          mix s T (m+1), cat, out⟩ ((n+1)*(5*d+13) + (d+3)*(m+1) + 1) B := by
  intro n
  induction n with
  | zero =>
    intro i W hi
    simp only [Nat.add_zero] at hi
    subst hi
    have h1 := col_rd0 (out := out) hcode hih hch ((d+3)*i) (qs s T i) W (mix s T i) B
      (by have : (d+3)*(i+2) = (d+3)*i + 2*d+6 := by ring
          omega)
    rw [win_mix, mix_ge s T i _ le_rfl, hm', if_neg (by simp)] at h1
    have h2 := ret_pass (out := out) hcode hih hch (j := j) (pc := pc)
      (s.F (qs s T i) (win T ((d+3)*i))).1
      (wtape (mix s T i) ((d+3)*i) (s.F (qs s T i) (win T ((d+3)*i))).2 (d+3)) B
      ((d+3)*i + (d+3)) (by have : (d+3)*(i+2) = (d+3)*i + 2*d+6 := by ring
                            omega)
    have := h1.trans h2
    simp only [mix, qs]
    rwa [show 5*d+13 + ((d+3)*i + (d+3) + 1) = (0+1)*(5*d+13) + (d+3)*(i+1) + 1 by ring] at this
  | succ n ih' =>
    intro i W hi
    have h1 := col_rd0 (out := out) hcode hih hch ((d+3)*i) (qs s T i) W (mix s T i) B
      (by have : (d+3)*(m+2) = (d+3)*m + 2*d+6 := by ring
          have : (d+3)*i ≤ (d+3)*m := Nat.mul_le_mul_left _ (by omega)
          omega)
    rw [win_mix, mix_ge s T i _ le_rfl, hm i (by omega), if_pos rfl] at h1
    have h2 := ih' (i+1) (win T ((d+3)*i)) (by omega)
    simp only [mix, qs] at h2
    rw [show (d+3)*(i+1) = (d+3)*i + (d+3) by ring] at h2
    have := h1.trans h2
    rwa [show 5*d+13 + ((n+1)*(5*d+13) + (d+3)*(m+1) + 1) =
      (n+1+1)*(5*d+13) + (d+3)*(m+1) + 1 by ring] at this
theorem sweep_run (T : ℕ → Bool) (m B : ℕ) (hm : ∀ i < m, T ((d+3)*i) = true)
    (hm' : T ((d+3)*m) = false) (hB : (d+3)*(m+2) ≤ B) :
    RunsTo (hstepC code x) HC.wh ((cf code pc ih ch cat out) .start 0 T)
      ⟨some (if s.br (qs s T (m+1)) then nxT code pc else nxF code j), ih, 0, ch,
        mix s T (m+1), cat, out⟩ (sweepTime d m) B := by
  have h1 := col_start (out := out) hcode hih hch T B
    (by have : (d+3)*(m+2) = (d+3)*m + 2*d+6 := by ring
        omega)
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    simp only [Nat.mul_zero] at hm'
    rw [hm', if_neg (by simp)] at h1
    have h2 := ret_pass (out := out) hcode hih hch (j := j) (pc := pc)
      (s.F s.q0 (win T 0)).1 (wtape T 0 (s.F s.q0 (win T 0)).2 (d+3)) B (0 + (d+3)) (by omega)
    have := h1.trans h2
    simp only [sweepTime]
    have e : mix s T (0+1) = wtape T 0 (s.F s.q0 (win T 0)).2 (d+3) := by
      simp [mix, qs]
    rw [e]
    simp only [qs, Nat.mul_zero] 
    rwa [show 5*d+13 + (0 + (d+3) + 1) = (0+1)*(5*d+13) + (d+3)*(0+1) + 1 by ring] at this
  · have h0 := hm 0 hm0
    simp only [Nat.mul_zero] at h0
    rw [h0, if_pos rfl] at h1
    have h2 := cols_from (out := out) hcode hih hch T m B hm hm' hB (m-1) 1 (win T 0) (by omega)
    rw [show qs s T 1 = (s.F s.q0 (win T 0)).1 by simp [qs],
      show mix s T 1 = wtape T 0 (s.F s.q0 (win T 0)).2 (d+3) by simp [mix, qs], Nat.mul_one] at h2
    rw [Nat.zero_add] at h1
    have := h1.trans h2
    simp only [sweepTime]
    rwa [show 5*d+13 + ((m-1+1)*(5*d+13) + (d+3)*(m+1) + 1) =
      (m+1)*(5*d+13) + (d+3)*(m+1) + 1 by
        rw [Nat.sub_add_cancel hm0]; ring] at this
end
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
def bv (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.bit (f 0) (bv (fun t => f (t+1)) n)
theorem testBit_bv : ∀ (n : ℕ) (f : ℕ → Bool) (t : ℕ), (bv f n).testBit t = (decide (t < n) && f t) := by
  intro n
  induction n with
  | zero => intro f t; simp [bv]
  | succ n ih =>
    intro f t
    cases t with
    | zero => simp [bv]
    | succ t => simp [bv, Nat.testBit_bit_succ, ih]
theorem bv_lt (f : ℕ → Bool) (n : ℕ) : bv f n < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_bv]; simp; omega
theorem bv_eq_of (f : ℕ → Bool) (X n : ℕ) (h : ∀ t < n, f t = X.testBit t) (hX : X < 2^n) :
    bv f n = X := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_bv]
  by_cases ht : t < n
  · simp [ht, h t ht]
  · simp only [ht, decide_false, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (show n ≤ t by omega)))).symm
theorem bv_congr (f g : ℕ → Bool) (n : ℕ) (h : ∀ t < n, f t = g t) : bv f n = bv g n := by
  apply Nat.eq_of_testBit_eq; intro t; rw [testBit_bv, testBit_bv]
  by_cases ht : t < n <;> simp [ht, h]
theorem digit_testBit (X c i t : ℕ) (ht : t < c) :
    (X / 2^(c*i) % 2^c).testBit t = X.testBit (c*i+t) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]; simp [ht, Nat.add_comm]
theorem digit_bits (X c i : ℕ) : bv (fun t => X.testBit (c*i+t)) c = X / 2^(c*i) % 2^c :=
  bv_eq_of _ _ _ (fun t ht => (digit_testBit X c i t ht).symm) (Nat.mod_lt _ (by positivity))
theorem testBit_compl : ∀ (n b k : ℕ), b < 2^n → k < n → (2^n - 1 - b).testBit k = !b.testBit k := by
  intro n
  induction n with
  | zero => intro b k _ hk; omega
  | succ n ih =>
    intro b k hb hk
    have hP : 2^(n+1) = 2 * 2^n := by ring
    cases k with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have : (2^(n+1) - 1 - b) % 2 = 1 - b % 2 := by omega
      rw [this]; rcases Nat.mod_two_eq_zero_or_one b with h | h <;> simp [h]
    | succ k =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have : (2^(n+1) - 1 - b) / 2 = 2^n - 1 - b/2 := by omega
      rw [this]; exact ih (b/2) k (by omega) (by omega)
def carry (D A B cin i : ℕ) : ℕ := (A % D^i + B % D^i + cin) / D^i
theorem carry_zero (D A B cin : ℕ) : carry D A B cin 0 = cin := by simp [carry, Nat.mod_one]
theorem sum_div (D A B cin i : ℕ) (hD : 0 < D) :
    (A + B + cin) / D^i = A / D^i + B / D^i + carry D A B cin i := by
  have hP : 0 < D^i := by positivity
  have e : A + B + cin = (A % D^i + B % D^i + cin) + D^i * (A / D^i + B / D^i) := by
    have := Nat.div_add_mod A (D^i); have := Nat.div_add_mod B (D^i); ring_nf; nlinarith
  rw [e, Nat.add_mul_div_left _ _ hP, carry]; ring
theorem mod_add3 (x y z D : ℕ) : (x + y + z) % D = (x % D + y % D + z) % D := by
  conv_lhs => rw [← Nat.div_add_mod x D, ← Nat.div_add_mod y D]
  rw [show D * (x / D) + x % D + (D * (y / D) + y % D) + z =
    (x % D + y % D + z) + D * (x / D + y / D) by ring, Nat.add_mul_mod_self_left]
theorem sum_digit (D A B cin i : ℕ) (hD : 0 < D) :
    (A + B + cin) / D^i % D = (A / D^i % D + B / D^i % D + carry D A B cin i) % D := by
  rw [sum_div D A B cin i hD, mod_add3]
theorem carry_succ (D A B cin i : ℕ) (hD : 0 < D) :
    carry D A B cin (i+1) = (A / D^i % D + B / D^i % D + carry D A B cin i) / D := by
  have hP : 0 < D^i := by positivity
  simp only [carry]
  rw [pow_succ, Nat.mod_mul, Nat.mod_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  rw [show A % D ^ i + D ^ i * (A / D ^ i % D) + (B % D ^ i + D ^ i * (B / D ^ i % D)) + cin =
    (A % D^i + B % D^i + cin) + D^i * (A / D ^ i % D + B / D ^ i % D) by ring,
    Nat.add_mul_div_left _ _ hP]
  ring
theorem carry_le_one (D A B cin i : ℕ) (hD : 0 < D) (hc : cin ≤ 1) : carry D A B cin i ≤ 1 := by
  have hP : 0 < D^i := by positivity
  simp only [carry]
  have h1 := Nat.mod_lt A hP; have h2 := Nat.mod_lt B hP
  rw [Nat.div_le_iff_le_mul_add_pred hP]; omega
theorem carry_top (D A B cin n : ℕ) (hA : A < D^n) (hB : B < D^n) :
    carry D A B cin n = (A + B + cin) / D^n := by
  simp [carry, Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d : ℕ}
def wb (W : Fin (2*d+6) → Bool) (k : ℕ) : Bool := if h : k < 2*d+6 then W ⟨k, h⟩ else false
def cpy (W : Fin (2*d+6) → Bool) : Fin (d+3) → Bool := fun k => W ⟨k.val, by omega⟩
theorem wb_win (T : ℕ → Bool) (p k : ℕ) (hk : k < 2*d+6) : wb (d := d) (win T p) k = T (p + k) := by
  simp [wb, hk, win]
def dig (c : ℕ) (W : Fin (2*d+6) → Bool) (off r : ℕ) : ℕ := bv (fun t => wb W (off + 2 + r*c + t)) c
def Rep (R c : ℕ) (ℓ : ℕ) (reg : Fin R → ℕ) (T : ℕ → Bool) : Prop :=
  (∀ i < ℓ, T ((d+3)*i) = true) ∧ (∀ y, (d+3)*ℓ ≤ y → T y = false) ∧ (∀ r, reg r < 2^(c*ℓ)) ∧
  (∀ i < ℓ, ∀ (r : Fin R) t, t < c → T ((d+3)*i + 2 + r.val*c + t) = (reg r).testBit (c*i+t))
theorem rc_lt {R c : ℕ} (hd : R*c = d+1) (r : Fin R) (t : ℕ) (ht : t < c) : 2 + r.val*c + t < d+3 := by
  have : (r.val+1)*c ≤ R*c := Nat.mul_le_mul_right _ r.isLt
  rw [Nat.succ_mul] at this; omega
theorem dig_rep {R c ℓ : ℕ} {reg : Fin R → ℕ} {T : ℕ → Bool} (hd : R*c = d+1)
    (h : Rep (d := d) R c ℓ reg T) (i : ℕ) (hi : i < ℓ) (r : Fin R) :
    dig c (win (d := d) T ((d+3)*i)) 0 r.val = reg r / 2^(c*i) % 2^c := by
  rw [dig, ← digit_bits]
  apply bv_congr
  intro t ht
  rw [wb_win _ _ _ (by have := rc_lt hd r t ht; omega)]
  rw [show (d+3)*i + (0 + 2 + r.val*c + t) = (d+3)*i + 2 + r.val*c + t by ring]
  exact h.2.2.2 i hi r t ht
theorem wb_next {T : ℕ → Bool} (i k : ℕ) (hk : k < d+3) :
    wb (d := d) (win T ((d+3)*i)) ((d+3) + k) = T ((d+3)*(i+1) + k) := by
  rw [wb_win _ _ _ (by omega)]; congr 1; ring
theorem rep_mix {R c ℓ : ℕ} (hd : R*c = d+1) (s : SwSpec d) (T : ℕ → Bool) (reg reg' : Fin R → ℕ)
    (h : Rep (d := d) R c ℓ reg T) (hreg' : ∀ r, reg' r < 2^(c*ℓ))
    (hm : ∀ i < ℓ, (s.F (qs s T i) (win T ((d+3)*i))).2 ⟨0, by omega⟩ = true)
    (hb : ∀ i < ℓ, ∀ (r : Fin R) t (ht : t < c),
      (s.F (qs s T i) (win T ((d+3)*i))).2 ⟨2 + r.val*c + t, rc_lt hd r t ht⟩ = (reg' r).testBit (c*i+t))
    (hid : ∀ k (hk : k < d+3), (s.F (qs s T ℓ) (win T ((d+3)*ℓ))).2 ⟨k, hk⟩ = T ((d+3)*ℓ + k)) :
    Rep (d := d) R c ℓ reg' (mix s T (ℓ+1)) := by
  refine ⟨?_, ?_, hreg', ?_⟩
  · intro i hi
    have := mix_col s T (ℓ+1) i 0 (by omega) (by omega)
    exact (this.symm ▸ hm i hi :)
  · intro y hy
    by_cases hy2 : (d+3)*(ℓ+1) ≤ y
    · rw [mix_ge s T _ _ hy2]; exact h.2.1 y (by nlinarith)
    · have hk : y - (d+3)*ℓ < d+3 := by rw [Nat.mul_succ] at hy2; omega
      have := mix_col s T (ℓ+1) ℓ (y - (d+3)*ℓ) hk (by omega)
      rw [Nat.add_sub_cancel' hy] at this
      rw [this, hid, Nat.add_sub_cancel' hy]; exact h.2.1 y hy
  · intro i hi r t ht
    have := mix_col s T (ℓ+1) i (2 + r.val*c + t) (rc_lt hd r t ht) (by omega)
    rw [show (d+3)*i + 2 + r.val*c + t = (d+3)*i + (2 + r.val*c + t) by ring, this]
    exact hb i hi r t ht
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d : ℕ}
structure AddP (R : ℕ) where
  sa : Option (Fin R)
  sb : Option (Fin R)
  cmp : Bool
  cin : Bool
  dst : Option (Fin R)
  brf : Bool → Bool
def optv {R : ℕ} (o : Option (Fin R)) (f : Fin R → ℕ) : ℕ :=
  match o with
  | none => 0
  | some r => f r
def wrReg {R : ℕ} (c : ℕ) (dst : Option (Fin R)) (v : ℕ) (W : Fin (2*d+6) → Bool) :
    Fin (d+3) → Bool := fun k =>
  match dst with
  | none => W ⟨k.val, by omega⟩
  | some r => if 2 + r.val*c ≤ k.val ∧ k.val < 2 + r.val*c + c then v.testBit (k.val - (2 + r.val*c))
      else W ⟨k.val, by omega⟩
def addF (R c : ℕ) (p : AddP R) : SwSpec d where
  q0 := (p.cin, false)
  br := fun q => p.brf q.1
  F := fun q W =>
    if wb W 0 then
      let a := optv p.sa (fun r => dig c W 0 r.val)
      let b0 := optv p.sb (fun r => dig c W 0 r.val)
      let b := if p.cmp then 2^c - 1 - b0 else b0
      let S := a + b + q.1.toNat
      ((decide (2^c ≤ S), q.2), wrReg c p.dst (S % 2^c) W)
    else (q, cpy W)
theorem slot_unique {R c : ℕ} (r r' : Fin R) (t : ℕ) (ht : t < c)
    (h1 : r.val*c ≤ r'.val*c + t) (h2 : r'.val*c + t < r.val*c + c) : r = r' := by
  apply Fin.ext
  rcases lt_trichotomy r.val r'.val with h | h | h
  · have : (r.val+1)*c ≤ r'.val*c := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this; omega
  · exact h
  · have : (r'.val+1)*c ≤ r.val*c := Nat.mul_le_mul_right _ h
    rw [Nat.succ_mul] at this; omega
theorem wrReg_marker {R c : ℕ} (dst : Option (Fin R)) (v : ℕ) (W : Fin (2*d+6) → Bool) :
    wrReg (d := d) c dst v W ⟨0, by omega⟩ = W ⟨0, by omega⟩ := by
  cases dst <;> simp [wrReg]
theorem wrReg_slot {R c : ℕ} (hd : R*c = d+1) (dst : Option (Fin R)) (v : ℕ)
    (W : Fin (2*d+6) → Bool) (r : Fin R) (t : ℕ) (ht : t < c) :
    wrReg (d := d) c dst v W ⟨2 + r.val*c + t, rc_lt hd r t ht⟩ =
      if dst = some r then v.testBit t else W ⟨2 + r.val*c + t, by have := rc_lt hd r t ht; omega⟩ := by
  cases dst with
  | none => simp [wrReg]
  | some r0 =>
    simp only [wrReg]
    by_cases hr : r0 = r
    · subst hr; rw [if_pos (by omega)]; simp
    · rw [if_neg, if_neg (by simp [hr])]
      intro h; exact hr (slot_unique r0 r t ht (by omega) (by omega))
theorem compl_digit (c ℓ i B0 : ℕ) (hi : i < ℓ) (hB : B0 < 2^(c*ℓ)) :
    2^c - 1 - B0 / 2^(c*i) % 2^c = (2^(c*ℓ) - 1 - B0) / 2^(c*i) % 2^c := by
  have hP : 0 < 2^c := by positivity
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < c
  · rw [testBit_compl c _ t (Nat.mod_lt _ hP) ht, digit_testBit _ _ _ _ ht, digit_testBit _ _ _ _ ht,
      testBit_compl _ _ _ hB]
    have : c*i + c ≤ c*ℓ := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    omega
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 2^c - 1 - B0 / 2^(c*i) % 2^c < 2^c by omega)
        (Nat.pow_le_pow_right (by norm_num) (show c ≤ t by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt _ hP)
        (Nat.pow_le_pow_right (by norm_num) (show c ≤ t by omega)))]
section
variable {R c ℓ : ℕ} (hd : R*c = d+1) (p : AddP R) {reg : Fin R → ℕ} {T : ℕ → Bool}
  (h : Rep (d := d) R c ℓ reg T)
include hd h
def Aval (p : AddP R) (reg : Fin R → ℕ) : ℕ := optv p.sa reg
def Bval (c ℓ : ℕ) (p : AddP R) (reg : Fin R → ℕ) : ℕ :=
  if p.cmp then 2^(c*ℓ) - 1 - optv p.sb reg else optv p.sb reg
omit hd h in
theorem optv_lt (o : Option (Fin R)) (f : Fin R → ℕ) (N : ℕ) (hN : 0 < N) (hf : ∀ r, f r < N) :
    optv o f < N := by
  cases o <;> simp [optv, hN, hf]
omit hd in
theorem aval_lt : Aval p reg < 2^(c*ℓ) := optv_lt _ _ _ (by positivity) h.2.2.1
omit hd in
theorem bval_lt : Bval c ℓ p reg < 2^(c*ℓ) := by
  unfold Bval; have := optv_lt p.sb reg _ (by positivity) h.2.2.1
  split_ifs <;> omega
theorem a_digit (i : ℕ) (hi : i < ℓ) :
    optv p.sa (fun r => dig c (win (d := d) T ((d+3)*i)) 0 r.val) = Aval p reg / (2^c)^i % 2^c := by
  rw [← pow_mul, Aval]
  cases p.sa with
  | none => simp [optv]
  | some r => simp only [optv]; exact dig_rep hd h i hi r
theorem b_digit (i : ℕ) (hi : i < ℓ) :
    (if p.cmp then 2^c - 1 - optv p.sb (fun r => dig c (win (d := d) T ((d+3)*i)) 0 r.val)
      else optv p.sb (fun r => dig c (win (d := d) T ((d+3)*i)) 0 r.val)) =
      Bval c ℓ p reg / (2^c)^i % 2^c := by
  have e : optv p.sb (fun r => dig c (win (d := d) T ((d+3)*i)) 0 r.val) =
      optv p.sb reg / 2^(c*i) % 2^c := by
    cases p.sb with
    | none => simp [optv]
    | some r => simp only [optv]; exact dig_rep hd h i hi r
  rw [e, ← pow_mul, Bval]
  split_ifs
  · exact compl_digit c ℓ i _ hi (optv_lt _ _ _ (by positivity) h.2.2.1)
  · rfl
theorem add_qs : ∀ i ≤ ℓ, qs (addF (d := d) R c p) T i =
    (decide (carry (2^c) (Aval p reg) (Bval c ℓ p reg) p.cin.toNat i = 1), false) := by
  intro i
  induction i with
  | zero => intro _; simp [qs, addF, carry_zero]
  | succ i ih =>
    intro hi
    have hP : 0 < 2^c := by positivity
    simp only [qs]
    rw [ih (by omega)]
    have hmk : wb (d := d) (win T ((d+3)*i)) 0 = true := by
      rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.1 i (by omega)
    simp only [addF, hmk, if_true]
    rw [a_digit hd p h i (by omega), b_digit hd p h i (by omega), carry_succ _ _ _ _ _ hP]
    have hc1 := carry_le_one (2^c) (Aval p reg) (Bval c ℓ p reg) p.cin.toNat i hP
      (by cases p.cin <;> simp)
    have ha := Nat.mod_lt (Aval p reg / (2 ^ c) ^ i) hP
    have hb := Nat.mod_lt (Bval c ℓ p reg / (2 ^ c) ^ i) hP
    generalize carry (2^c) (Aval p reg) (Bval c ℓ p reg) p.cin.toNat i = C at *
    generalize Aval p reg / (2 ^ c) ^ i % 2 ^ c = a at *
    generalize Bval c ℓ p reg / (2 ^ c) ^ i % 2 ^ c = b at *
    have hS : (decide (C = 1)).toNat = C := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl <;> rfl
    rw [hS]
    simp only [Prod.mk.injEq, and_true]
    have key : (a+b+C)/2^c = if 2^c ≤ a+b+C then 1 else 0 := by
      split_ifs with h2
      · exact Nat.div_eq_of_lt_le (by omega) (by omega)
      · exact Nat.div_eq_of_lt (by omega)
    rw [key]; split_ifs <;> simp [*]
def addRes (c ℓ : ℕ) (p : AddP R) (reg : Fin R → ℕ) : ℕ :=
  (Aval p reg + Bval c ℓ p reg + p.cin.toNat) % 2^(c*ℓ)
def addReg (c ℓ : ℕ) (p : AddP R) (reg : Fin R → ℕ) : Fin R → ℕ :=
  match p.dst with
  | none => reg
  | some r => Function.update reg r (addRes c ℓ p reg)
omit hd h in
theorem cin_le (p : AddP R) : p.cin.toNat ≤ 1 := by cases p.cin <;> simp
theorem add_final : (qs (addF (d := d) R c p) T (ℓ+1)).1 =
    decide (2^(c*ℓ) ≤ Aval p reg + Bval c ℓ p reg + p.cin.toNat) := by
  have hP : 0 < 2^c := by positivity
  have hmk : wb (d := d) (win T ((d+3)*ℓ)) 0 = false := by
    rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.2.1 _ le_rfl
  rw [show qs (addF (d := d) R c p) T (ℓ+1) = ((addF (d := d) R c p).F
    (qs (addF (d := d) R c p) T ℓ) (win T ((d+3)*ℓ))).1 from rfl, add_qs hd p h ℓ le_rfl]
  simp only [addF, hmk, Bool.false_eq_true, if_false]
  have hA := aval_lt p h; have hB := bval_lt p h
  rw [carry_top _ _ _ _ _ (by rwa [← pow_mul]) (by rwa [← pow_mul]), ← pow_mul]
  have hc := cin_le p
  have hQ : 0 < 2^(c*ℓ) := by positivity
  have key : (Aval p reg + Bval c ℓ p reg + p.cin.toNat)/2^(c*ℓ) =
      if 2^(c*ℓ) ≤ Aval p reg + Bval c ℓ p reg + p.cin.toNat then 1 else 0 := by
    split_ifs with h2
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  rw [key]; split_ifs <;> simp [*]
theorem add_rep : Rep (d := d) R c ℓ (addReg c ℓ p reg) (mix (addF (d := d) R c p) T (ℓ+1)) := by
  have hP : 0 < 2^c := by positivity
  have hQ : 0 < 2^(c*ℓ) := by positivity
  have hcol : ∀ i < ℓ, (addF (d := d) R c p).F (qs (addF (d := d) R c p) T i) (win T ((d+3)*i)) =
      ((decide (carry (2^c) (Aval p reg) (Bval c ℓ p reg) p.cin.toNat (i+1) = 1), false),
        wrReg c p.dst ((Aval p reg + Bval c ℓ p reg + p.cin.toNat) / (2^c)^i % 2^c)
          (win T ((d+3)*i))) := by
    intro i hi
    have h1 := add_qs hd p h (i+1) hi
    simp only [qs] at h1
    rw [← h1, add_qs hd p h i hi.le]
    have hmk : wb (d := d) (win T ((d+3)*i)) 0 = true := by
      rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.1 i hi
    simp only [addF, hmk, if_true]
    rw [a_digit hd p h i hi, b_digit hd p h i hi, sum_digit _ _ _ _ _ hP]
    have hc1 := carry_le_one (2^c) (Aval p reg) (Bval c ℓ p reg) p.cin.toNat i hP (cin_le p)
    have hS : (decide (carry (2^c) (Aval p reg) (Bval c ℓ p reg) p.cin.toNat i = 1)).toNat =
        carry (2^c) (Aval p reg) (Bval c ℓ p reg) p.cin.toNat i := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h0 <;> rw [h0] <;> rfl
    rw [hS]
  apply rep_mix hd _ T reg _ h
  · intro r
    unfold addReg
    cases p.dst with
    | none => exact h.2.2.1 r
    | some r0 =>
      by_cases hr : r = r0
      · subst hr; simp [addRes, Nat.mod_lt _ hQ]
      · dsimp only; rw [Function.update_of_ne hr]; exact h.2.2.1 r
  · intro i hi
    rw [hcol i hi]; dsimp only; rw [wrReg_marker]
    simp only [win, Nat.add_zero]; exact h.1 i hi
  · intro i hi r t ht
    rw [hcol i hi]; dsimp only; rw [wrReg_slot hd _ _ _ _ _ ht]
    unfold addReg
    have hci : c*i + t < c*ℓ := by
      have : c*i + c ≤ c*ℓ := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      omega
    cases hdst : p.dst with
    | none =>
      simp only [reduceCtorEq, if_false, win]
      rw [show (d+3)*i + (2 + r.val*c + t) = (d+3)*i + 2 + r.val*c + t by ring]
      exact h.2.2.2 i hi r t ht
    | some r0 =>
      by_cases hr : r0 = r
      · subst hr
        simp only [if_true, Function.update_self, addRes]
        rw [← pow_mul, digit_testBit _ _ _ _ ht, Nat.testBit_mod_two_pow]
        simp [hci]
      · rw [if_neg (by simp [hr])]; dsimp only; rw [Function.update_of_ne (Ne.symm hr)]
        simp only [win]
        rw [show (d+3)*i + (2 + r.val*c + t) = (d+3)*i + 2 + r.val*c + t by ring]
        exact h.2.2.2 i hi r t ht
  · intro k hk
    have hmk : wb (d := d) (win T ((d+3)*ℓ)) 0 = false := by
      rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.2.1 _ le_rfl
    simp only [addF, hmk, Bool.false_eq_true, if_false, cpy, win]
end
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d : ℕ}
def shrCol {R : ℕ} (c : ℕ) (r : Fin R) (W : Fin (2*d+6) → Bool) : Fin (d+3) → Bool := fun k =>
  if 2 + r.val*c ≤ k.val ∧ k.val < 2 + r.val*c + c then
    (if k.val + 1 < 2 + r.val*c + c then wb W (k.val+1) else wb W (d+3 + 2 + r.val*c))
  else W ⟨k.val, by omega⟩
def shrF (R c : ℕ) (r : Fin R) : SwSpec d where
  q0 := (false, false)
  br := fun _ => true
  F := fun q W => (q, if wb W 0 then shrCol c r W else cpy W)
def oddF (R c : ℕ) (r : Fin R) : SwSpec d where
  q0 := (false, false)
  br := fun q => q.1
  F := fun q W => if wb W 0 && !q.2 then ((wb W (2 + r.val*c), true), cpy W) else (q, cpy W)
section
variable {R c ℓ : ℕ} (hd : R*c = d+1) {reg : Fin R → ℕ} {T : ℕ → Bool}
  (h : Rep (d := d) R c ℓ reg T)
include hd h
theorem shr_rep (r : Fin R) :
    Rep (d := d) R c ℓ (Function.update reg r (reg r / 2)) (mix (shrF (d := d) R c r) T (ℓ+1)) := by
  apply rep_mix hd _ T reg _ h
  · intro r'
    by_cases hr : r' = r
    · subst hr; simp only [Function.update_self]
      exact lt_of_le_of_lt (Nat.div_le_self _ _) (h.2.2.1 r')
    · rw [Function.update_of_ne hr]; exact h.2.2.1 r'
  · intro i hi
    have hmk : wb (d := d) (win T ((d+3)*i)) 0 = true := by
      rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.1 i hi
    simp only [shrF, hmk, if_true, shrCol]
    rw [if_neg (by omega)]
    simp only [win, Nat.add_zero]; exact h.1 i hi
  · intro i hi r' t ht
    have hmk : wb (d := d) (win T ((d+3)*i)) 0 = true := by
      rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.1 i hi
    simp only [shrF, hmk, if_true, shrCol]
    by_cases hr : r' = r
    · subst hr
      rw [if_pos (by omega), Function.update_self, Nat.testBit_div_two]
      by_cases ht1 : t + 1 < c
      · rw [if_pos (by omega), wb_win _ _ _ (by have := rc_lt hd r' (t+1) ht1; omega)]
        rw [show (d+3)*i + (2 + r'.val*c + t + 1) = (d+3)*i + 2 + r'.val*c + (t+1) by ring]
        exact h.2.2.2 i hi r' (t+1) ht1
      · have htc : t + 1 = c := by omega
        rw [if_neg (by omega), wb_win _ _ _ (by have := rc_lt hd r' 0 (by omega); omega)]
        rw [show (d+3)*i + (d+3 + 2 + r'.val*c) = (d+3)*(i+1) + 2 + r'.val*c + 0 by ring,
          show c*i + t + 1 = c*(i+1) + 0 by rw [Nat.mul_succ]; omega]
        by_cases hi1 : i + 1 < ℓ
        · exact h.2.2.2 (i+1) hi1 r' 0 (by omega)
        · have : i + 1 = ℓ := by omega
          subst this
          rw [h.2.1 _ (by omega), Nat.add_zero, Nat.testBit_lt_two_pow (h.2.2.1 r')]
    · rw [if_neg (by intro hh; obtain ⟨hh1, hh2⟩ := hh; exact hr (slot_unique r r' t ht (by omega) (by omega)).symm),
        Function.update_of_ne hr]
      simp only [win]
      rw [show (d+3)*i + (2 + r'.val*c + t) = (d+3)*i + 2 + r'.val*c + t by ring]
      exact h.2.2.2 i hi r' t ht
  · intro k hk
    have hmk : wb (d := d) (win T ((d+3)*ℓ)) 0 = false := by
      rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.2.1 _ le_rfl
    simp only [shrF, hmk, Bool.false_eq_true, if_false, cpy, win]
omit hd h in
theorem oddF_snd (r : Fin R) (q : Q) (W : Fin (2*d+6) → Bool) :
    ((oddF (d := d) R c r).F q W).2 = cpy W := by
  simp only [oddF]; split_ifs <;> rfl
theorem odd_rep (r : Fin R) : Rep (d := d) R c ℓ reg (mix (oddF (d := d) R c r) T (ℓ+1)) := by
  apply rep_mix hd _ T reg _ h h.2.2.1
  · intro i hi; rw [oddF_snd]; simp only [cpy, win, Nat.add_zero]; exact h.1 i hi
  · intro i hi r' t ht; rw [oddF_snd]; simp only [cpy, win]
    rw [show (d+3)*i + (2 + r'.val*c + t) = (d+3)*i + 2 + r'.val*c + t by ring]
    exact h.2.2.2 i hi r' t ht
  · intro k hk; rw [oddF_snd]; simp only [cpy, win]
theorem odd_qs (hc : 1 ≤ c) (hℓ : 1 ≤ ℓ) (r : Fin R) :
    ∀ i, 1 ≤ i → qs (oddF (d := d) R c r) T i = ((reg r).testBit 0, true) := by
  intro i
  induction i with
  | zero => intro h0; omega
  | succ i ih =>
    intro _
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      have hmk : wb (d := d) (win T 0) 0 = true := by
        rw [wb_win _ _ _ (by omega)]; simpa using h.1 0 hℓ
      simp only [qs, oddF, Nat.mul_zero, hmk]
      simp only [Bool.not_false, Bool.and_self, if_true, Prod.mk.injEq, and_true]
      rw [wb_win _ _ _ (by have := rc_lt hd r 0 hc; omega)]
      have := h.2.2.2 0 hℓ r 0 hc
      simpa using this
    · simp only [qs]
      rw [ih h0]
      simp [oddF]
end
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d : ℕ}
def cntF : SwSpec d where
  q0 := (true, false)
  br := fun _ => true
  F := fun q W =>
    if wb W 0 then
      ((decide (2 ≤ (wb W 1).toNat + q.1.toNat), q.2),
        fun k => if k.val = 1 then ((wb W 1).toNat + q.1.toNat) % 2 == 1 else W ⟨k.val, by omega⟩)
    else if q.1 then (q, fun k => if k.val ≤ 1 then true else W ⟨k.val, by omega⟩)
    else (q, cpy W)
def CntRep (n ℓ : ℕ) (T : ℕ → Bool) : Prop :=
  ℓ = Nat.size n ∧ (∀ i < ℓ, T ((d+3)*i) = true) ∧ (∀ i < ℓ, T ((d+3)*i + 1) = n.testBit i) ∧
  (∀ y, (d+3)*ℓ ≤ y → T y = false) ∧ (∀ i < ℓ, ∀ k, 2 ≤ k → k < d+3 → T ((d+3)*i + k) = false)
theorem bit_digit (n i : ℕ) : n / 2^i % 2 = (n.testBit i).toNat := by
  have : n.testBit i = decide (n / 2^i % 2 = 1) := by
    rw [← Nat.testBit_zero, Nat.testBit_div_two_pow, Nat.zero_add]
  rw [this]; rcases Nat.mod_two_eq_zero_or_one (n / 2^i) with h | h <;> simp [h]
theorem cnt_qs {n ℓ : ℕ} {T : ℕ → Bool} (h : CntRep (d := d) n ℓ T) :
    ∀ i ≤ ℓ, qs (cntF (d := d)) T i = (decide (carry 2 n 0 1 i = 1), false) := by
  intro i
  induction i with
  | zero => intro _; simp [qs, cntF, carry_zero]
  | succ i ih =>
    intro hi
    simp only [qs]
    rw [ih (by omega)]
    have hmk : wb (d := d) (win T ((d+3)*i)) 0 = true := by
      rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.2.1 i (by omega)
    have h1 : (wb (d := d) (win T ((d+3)*i)) 1).toNat = n / 2^i % 2 := by
      rw [wb_win _ _ _ (by omega), h.2.2.1 i (by omega), bit_digit]
    simp only [cntF, hmk, if_true]
    rw [h1, carry_succ _ _ _ _ _ (by norm_num)]
    have hc1 := carry_le_one 2 n 0 1 i (by norm_num) le_rfl
    have hS : (decide (carry 2 n 0 1 i = 1)).toNat = carry 2 n 0 1 i := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h0 <;> rw [h0] <;> rfl
    rw [hS]
    simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero, Prod.mk.injEq, and_true]
    have := Nat.mod_lt (n / 2^i) (show 0 < 2 by norm_num)
    generalize carry 2 n 0 1 i = C at *
    generalize n / 2^i % 2 = a at *
    interval_cases a <;> interval_cases C <;> simp
theorem cnt_rep {n ℓ : ℕ} {T : ℕ → Bool} (h : CntRep (d := d) n ℓ T) :
    CntRep (d := d) (n+1) (Nat.size (n+1)) (mix (cntF (d := d)) T (ℓ+1)) := by
  have hn : n < 2^ℓ := by rw [h.1]; exact Nat.lt_size_self n
  have hcar : carry 2 n 0 1 ℓ = (n+1) / 2^ℓ := by
    rw [carry_top _ _ _ _ _ hn (by positivity)]
  have hcol : ∀ i < ℓ, (cntF (d := d)).F (qs (cntF (d := d)) T i) (win T ((d+3)*i)) =
      ((decide (carry 2 n 0 1 (i+1) = 1), false),
        fun k => if k.val = 1 then (n+1).testBit i else win (d := d) T ((d+3)*i) ⟨k.val, by omega⟩) := by
    intro i hi
    have h1 := cnt_qs h (i+1) hi
    simp only [qs] at h1
    rw [← h1, cnt_qs h i hi.le]
    have hmk : wb (d := d) (win T ((d+3)*i)) 0 = true := by
      rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.2.1 i hi
    have h2 : (wb (d := d) (win T ((d+3)*i)) 1).toNat = n / 2^i % 2 := by
      rw [wb_win _ _ _ (by omega), h.2.2.1 i hi, bit_digit]
    simp only [cntF, hmk, if_true]
    rw [h2]
    have hc1 := carry_le_one 2 n 0 1 i (by norm_num) le_rfl
    have hS : (decide (carry 2 n 0 1 i = 1)).toNat = carry 2 n 0 1 i := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with h0 | h0 <;> rw [h0] <;> rfl
    rw [hS]
    congr 1
    funext k
    split_ifs
    · have := sum_digit 2 n 0 1 i (by norm_num)
      simp only [Nat.zero_div, Nat.zero_mod, Nat.add_zero] at this
      rw [← this, bit_digit]
      cases (n+1).testBit i <;> rfl
    · rfl
  have hmkℓ : wb (d := d) (win T ((d+3)*ℓ)) 0 = false := by
    rw [wb_win _ _ _ (by omega), Nat.add_zero]; exact h.2.2.2.1 _ le_rfl
  have hqℓ := cnt_qs h ℓ le_rfl
  have hold : ∀ i < ℓ, ∀ k (hk : k < d+3), mix (cntF (d := d)) T (ℓ+1) ((d+3)*i + k) =
      if k = 1 then (n+1).testBit i else T ((d+3)*i + k) := by
    intro i hi k hk
    rw [mix_col _ _ _ _ _ hk (by omega), hcol i hi]
    simp [win]
  have hn1 : n + 1 ≤ 2^ℓ := hn
  by_cases hc : (n+1) / 2^ℓ = 1
  · 
    have hpow : n + 1 = 2^ℓ := by
      have := Nat.div_add_mod (n+1) (2^ℓ); rw [hc] at this
      have : (n+1) % 2^ℓ < 2^ℓ := Nat.mod_lt _ (by positivity)
      omega
    have hnew : ∀ k (hk : k < d+3), mix (cntF (d := d)) T (ℓ+1) ((d+3)*ℓ + k) = decide (k ≤ 1) := by
      intro k hk
      rw [mix_col _ _ _ _ _ hk (by omega), hqℓ, hcar, hc]
      simp only [cntF, hmkℓ, Bool.false_eq_true, if_false, decide_true, if_true, win]
      split_ifs with hk1
      · simp [hk1]
      · rw [h.2.2.2.1 _ (by omega)]; simp; omega
    rw [hpow, Nat.size_pow]
    refine ⟨Nat.size_pow.symm, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hiℓ : i < ℓ
      · have := hold i hiℓ 0 (by omega); simp only [Nat.add_zero] at this
        rw [this]; simpa using h.2.1 i hiℓ
      · have := hnew 0 (by omega); simp only [Nat.add_zero] at this
        rw [show i = ℓ by omega, this]; rfl
    · intro i hi
      by_cases hiℓ : i < ℓ
      · rw [hold i hiℓ 1 (by omega), ← hpow]; simp
      · rw [show i = ℓ by omega, hnew 1 (by omega), Nat.testBit_two_pow]; simp
    · intro y hy
      rw [mix_ge _ _ _ _ hy]; exact h.2.2.2.1 y (by nlinarith)
    · intro i hi k hk2 hk
      by_cases hiℓ : i < ℓ
      · rw [hold i hiℓ k hk, if_neg (by omega)]; exact h.2.2.2.2 i hiℓ k hk2 hk
      · rw [show i = ℓ by omega, hnew k hk]; simp; omega
  · have hc0 : (n+1) / 2^ℓ = 0 := by
      have : (n+1)/2^ℓ ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]; omega
      omega
    have hlt : n + 1 < 2^ℓ := by
      rcases Nat.lt_or_ge (n+1) (2^ℓ) with h' | h'
      · exact h'
      · exact absurd (Nat.div_pos h' (by positivity)) (by omega)
    have hsz : Nat.size (n+1) = ℓ := by
      apply le_antisymm (Nat.size_le.mpr hlt)
      rw [h.1]; exact Nat.size_le_size (by omega)
    have hnew : ∀ k (hk : k < d+3), mix (cntF (d := d)) T (ℓ+1) ((d+3)*ℓ + k) = false := by
      intro k hk
      rw [mix_col _ _ _ _ _ hk (by omega), hqℓ, hcar, hc0]
      simp only [cntF, hmkℓ, Bool.false_eq_true, if_false, win]
      exact h.2.2.2.1 _ (by omega)
    rw [hsz]
    refine ⟨hsz.symm, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have := hold i hi 0 (by omega); simp only [Nat.add_zero] at this
      rw [this]; simpa using h.2.1 i hi
    · intro i hi
      rw [hold i hi 1 (by omega)]; simp
    · intro y hy
      by_cases hy2 : (d+3)*(ℓ+1) ≤ y
      · rw [mix_ge _ _ _ _ hy2]; exact h.2.2.2.1 y (by nlinarith)
      · have hk : y - (d+3)*ℓ < d+3 := by rw [Nat.mul_succ] at hy2; omega
        have := hnew _ hk
        rwa [Nat.add_sub_cancel' hy] at this
    · intro i hi k hk2 hk
      rw [hold i hi k hk, if_neg (by omega)]; exact h.2.2.2.2 i hi k hk2 hk
theorem cnt_to_rep {R c n ℓ : ℕ} (hd : R*c = d+1) {T : ℕ → Bool} (h : CntRep (d := d) n ℓ T) :
    Rep (d := d) R c ℓ (fun _ => 0) T := by
  refine ⟨h.2.1, h.2.2.2.1, fun _ => by positivity, ?_⟩
  intro i hi r t ht
  rw [show (d+3)*i + 2 + r.val*c + t = (d+3)*i + (2 + r.val*c + t) by ring,
    h.2.2.2.2 i hi _ (by omega) (rc_lt hd r t ht)]
  simp
theorem cntRep_zero : CntRep (d := d) 0 0 (fun _ => false) := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩ <;> intros <;> first | omega | rfl
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d R : ℕ}
def cfgAt (code : List (AI d)) (b : ℕ) (s : St R) (T : ℕ → Bool) : HC (StT code) :=
  ⟨some (tgt code.length b, .start), s.ih, 0, s.ch, T, s.cat, s.out⟩
theorem tgt_val (len b : ℕ) (h : b ≤ len) : (tgt len b).val = b := by simp [tgt]; omega
def sensSt (x : List Bool) (s : St R) : Sens :=
  ⟨if s.ih = 0 then none else x[s.ih - 1]?, s.cat[s.ch]?, s.ih == 0, s.ch == 0⟩
variable {code : List (AI d)} {x : List Bool}
theorem step_jmp {b j : ℕ} (s : St R) (T : ℕ → Bool) (hb : b ≤ code.length)
    (hc : code[b]? = some (.jmp j)) (hih : s.ih ≤ x.length + 1) (hch : s.ch ≤ s.cat.length) :
    hstepC code x (cfgAt code b s T) = some (cfgAt code j s T) := by
  simp only [hstepC, cfgAt, hstep, tgt_val _ _ hb, hc, stayAct, applyAct, Move.apply]
  rw [if_pos (by simp [hih, hch])]
  simp
theorem step_test {b j : ℕ} {p : Sens → Bool} (s : St R) (T : ℕ → Bool) (hb : b ≤ code.length)
    (hc : code[b]? = some (.test p j)) (hih : s.ih ≤ x.length + 1) (hch : s.ch ≤ s.cat.length) :
    hstepC code x (cfgAt code b s T) =
      some (cfgAt code (if p (sensSt x s) then b+1 else j) s T) := by
  simp only [hstepC, cfgAt, hstep, tgt_val _ _ hb, hc, stayAct, applyAct, Move.apply]
  rw [if_pos (by simp [hih, hch])]
  simp only [Function.update_eq_self, Option.toList, List.append_nil]
  by_cases hp : p (sensSt x s) = true
  · rw [if_pos hp]; simp only [sensSt] at hp; simp [hp]
    intro h; exact absurd (hp.symm.trans h) (by decide)
  · rw [if_neg hp]; simp only [sensSt] at hp; simp [hp]
    intro h; exact absurd h hp
theorem step_halt {b : ℕ} (s : St R) (T : ℕ → Bool) (hb : b ≤ code.length)
    (hc : code[b]? = none) (hih : s.ih ≤ x.length + 1) (hch : s.ch ≤ s.cat.length) :
    hstepC code x (cfgAt code b s T) = some ⟨none, s.ih, 0, s.ch, T, s.cat, s.out⟩ := by
  simp only [hstepC, cfgAt, hstep, tgt_val _ _ hb, hc, stayAct, applyAct, Move.apply]
  rw [if_pos (by simp [hih, hch])]
  simp
def primOf : Op R → Option Prim
  | .inL => some .inL
  | .inR => some .inR
  | .catL => some .catL
  | .catR => some .catR
  | .catW b => some (.catW b)
  | .emit b => some (.emit b)
  | _ => none
theorem step_prim {b w : ℕ} {o : Op R} {pr : Prim} (hpr : primOf o = some pr) (s : St R)
    (T : ℕ → Bool) (hb : b ≤ code.length)
    (hc : code[b]? = some (.prim pr)) (hih : s.ih ≤ x.length + 1) (hch : s.ch ≤ s.cat.length) :
    hstepC code x (cfgAt code b s T) = some (cfgAt code (b+1) (o.sem x w s) T) ∧
      (o.sem x w s).reg = s.reg ∧ (o.sem x w s).ih ≤ x.length + 1 ∧
      (o.sem x w s).ch ≤ (o.sem x w s).cat.length := by
  cases o <;> simp only [primOf, reduceCtorEq, Option.some.injEq] at hpr <;> subst hpr <;>
    simp only [hstepC, cfgAt, hstep, tgt_val _ _ hb, hc, primAct, applyAct, Op.sem]
  · 
    rw [if_pos (by simp [Move.apply]; omega)]
    simp [Move.apply]; omega
  · 
    by_cases h0 : s.ih = 0
    · rw [if_pos (by simp [Move.apply, h0]; omega)]
      simp [Move.apply, h0, hch]
    · by_cases hl : s.ih ≤ x.length
      · have : x[s.ih - 1]? ≠ none := by simp; omega
        rw [if_pos (by simp [Move.apply, h0, this]; omega)]
        simp [Move.apply, h0, this, hl]; omega
      · have : x[s.ih - 1]? = none := by simp; omega
        rw [if_pos (by simp [Move.apply, h0, this]; omega)]
        simp [Move.apply, h0, this, hl]; omega
  · 
    rw [if_pos (by simp [Move.apply]; omega)]
    simp [Move.apply]; omega
  · 
    by_cases hl : s.ch < s.cat.length
    · have : s.cat[s.ch]? ≠ none := by simp; omega
      rw [if_pos (by simp [Move.apply, this]; omega)]
      simp [Move.apply, this, hl]; omega
    · have : s.cat[s.ch]? = none := by simp; omega
      rw [if_pos (by simp [Move.apply, this]; omega)]
      simp [Move.apply, this, hl]; omega
  · 
    rename_i bb
    by_cases hl : s.ch < s.cat.length
    · have : s.cat[s.ch]? ≠ none := by simp; omega
      rw [if_pos (by simp [Move.apply, this, hl]; omega)]
      simp [Move.apply, this]; omega
    · have h2 : s.cat[s.ch]? = none := by simp; omega
      rw [if_pos (by simp [Move.apply, h2]; omega)]
      simp [Move.apply, h2, List.set_eq_of_length_le (show s.cat.length ≤ s.ch by omega)]; omega
  · 
    rw [if_pos (by simp [Move.apply]; omega)]
    simp [Move.apply]; omega
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d : ℕ}
def withBr (s : SwSpec d) (b : Q → Bool) : SwSpec d := { s with br := b }
theorem qs_withBr (s : SwSpec d) (b : Q → Bool) (T : ℕ → Bool) : qs (withBr s b) T = qs s T := by
  funext i; induction i with
  | zero => rfl
  | succ i ih => simp only [qs, ih]; rfl
theorem mix_withBr (s : SwSpec d) (b : Q → Bool) (T : ℕ → Bool) : mix (withBr s b) T = mix s T := by
  funext n; induction n with
  | zero => rfl
  | succ n ih => simp only [mix, ih, qs_withBr]; rfl
variable {R : ℕ}
def apInc (r : Fin R) : AddP R := ⟨some r, none, false, true, some r, fun _ => true⟩
def apDec (r : Fin R) : AddP R := ⟨some r, none, true, false, some r, id⟩
def apClr (r : Fin R) : AddP R := ⟨none, none, false, false, some r, fun _ => true⟩
def apMov (r s : Fin R) : AddP R := ⟨none, some s, false, false, some r, fun _ => true⟩
def apAdd (r s : Fin R) : AddP R := ⟨some r, some s, false, false, some r, fun _ => true⟩
def apSub (r s : Fin R) : AddP R := ⟨some r, some s, true, true, some r, id⟩
def apShl (r : Fin R) : AddP R := ⟨some r, some r, false, false, some r, fun _ => true⟩
def apZero (r : Fin R) (pol : Bool) : AddP R := ⟨some r, none, true, false, none, fun car => (!car) == pol⟩
def apLt (r s : Fin R) (pol : Bool) : AddP R := ⟨some r, some s, true, true, none, fun car => (!car) == pol⟩
def compileOp (R c : ℕ) (o : Op R) (b : ℕ) : List (AI d) :=
  match o with
  | .inc r => [.sweep (addF R c (apInc r)) 0]
  | .dec r => [.sweep (addF R c (apDec r)) (b+2), .jmp (b+3), .sweep (addF R c (apClr r)) 0]
  | .clr r => [.sweep (addF R c (apClr r)) 0]
  | .mov r s => [.sweep (addF R c (apMov r s)) 0]
  | .add r s => [.sweep (addF R c (apAdd r s)) 0]
  | .sub r s => [.sweep (addF R c (apSub r s)) (b+2), .jmp (b+3), .sweep (addF R c (apClr r)) 0]
  | .shl r => [.sweep (addF R c (apShl r)) 0]
  | .shr r => [.sweep (shrF R c r) 0]
  | .inL => [.prim .inL]
  | .inR => [.prim .inR]
  | .catL => [.prim .catL]
  | .catR => [.prim .catR]
  | .catW bb => [.prim (.catW bb)]
  | .emit bb => [.prim (.emit bb)]
def olen : Op R → ℕ
  | .dec _ => 3
  | .sub _ _ => 3
  | _ => 1
theorem compileOp_length (c : ℕ) (o : Op R) (b : ℕ) : (compileOp (d := d) R c o b).length = olen o := by
  cases o <;> rfl
def compileCond (R c : ℕ) : Cond R → Bool → ℕ → AI d
  | .zero r, pol, j => .sweep (addF R c (apZero r pol)) j
  | .lt r s, pol, j => .sweep (addF R c (apLt r s pol)) j
  | .odd r, pol, j => .sweep (withBr (oddF R c r) (fun q => q.1 == pol)) j
  | .inSym v, pol, j => .test (fun sn => (sn.i == v) == pol) j
  | .catSym v, pol, j => .test (fun sn => (sn.c == v) == pol) j
  | .inOrigin, pol, j => .test (fun sn => sn.io == pol) j
  | .catOrigin, pol, j => .test (fun sn => sn.co == pol) j
  | .neg cd, pol, j => compileCond R c cd (!pol) j
def plen : Prog R → ℕ
  | .skip => 0
  | .op o => olen o
  | .seq p q => plen p + plen q
  | .ite _ p q => plen p + plen q + 2
  | .loop _ p => plen p + 2
def compile (R c : ℕ) : Prog R → ℕ → List (AI d)
  | .skip, _ => []
  | .op o, b => compileOp R c o b
  | .seq p q, b => compile R c p b ++ compile R c q (b + plen p)
  | .ite cd p q, b => [compileCond R c cd true (b + plen p + 2)] ++ compile R c p (b+1) ++
      [.jmp (b + plen p + plen q + 2)] ++ compile R c q (b + plen p + 2)
  | .loop cd p, b => [compileCond R c cd true (b + plen p + 2)] ++ compile R c p (b+1) ++ [.jmp b]
theorem compile_length (c : ℕ) : ∀ (P : Prog R) (b : ℕ), (compile (d := d) R c P b).length = plen P
  | .skip, _ => rfl
  | .op o, b => compileOp_length c o b
  | .seq p q, b => by simp [compile, plen, compile_length c p, compile_length c q]
  | .ite cd p q, b => by simp [compile, plen, compile_length c p, compile_length c q]; ring
  | .loop cd p, b => by simp [compile, plen, compile_length c p]
def Seg (code : List (AI d)) (b : ℕ) (l : List (AI d)) : Prop :=
  b + l.length ≤ code.length ∧ ∀ k (hk : k < l.length), code[b+k]? = some l[k]
theorem Seg.left {code l1 l2 : List (AI d)} {b : ℕ} (h : Seg code b (l1 ++ l2)) : Seg code b l1 :=
  ⟨by have := h.1; simp at this; omega, fun k hk => by
    rw [h.2 k (by simp; omega)]; simp [List.getElem_append_left hk]⟩
theorem Seg.right {code l1 l2 : List (AI d)} {b : ℕ} (h : Seg code b (l1 ++ l2)) :
    Seg code (b + l1.length) l2 :=
  ⟨by have := h.1; simp at this; omega, fun k hk => by
    rw [show b + l1.length + k = b + (l1.length + k) by ring, h.2 _ (by simp; omega)]
    simp⟩
theorem Seg.head {code : List (AI d)} {a : AI d} {l : List (AI d)} {b : ℕ} (h : Seg code b (a :: l)) :
    code[b]? = some a ∧ b < code.length :=
  ⟨by have := h.2 0 (by simp); simpa using this, by have := h.1; simp at this; omega⟩
theorem Seg.sing {code : List (AI d)} {a : AI d} {b : ℕ} (h : Seg code b [a]) :
    code[b]? = some a ∧ b < code.length := Seg.head h
variable {code : List (AI d)} {x : List Bool}
theorem cfg_ite (b j : ℕ) (cnd : Bool) (s : St R) (T : ℕ → Bool) (hb : b ≤ code.length) :
    (⟨some (if cnd then nxT code (tgt code.length b) else nxF code j), s.ih, 0, s.ch, T, s.cat,
      s.out⟩ : HC (StT code)) = cfgAt code (if cnd then b+1 else j) s T := by
  simp only [cfgAt, nxT, nxF, tgt_val _ _ hb]; cases cnd <;> rfl
theorem sweep_gen {R c ℓ : ℕ} {b j : ℕ} {sp : SwSpec d} (s : St R) (T : ℕ → Bool) (reg : Fin R → ℕ)
    (hc : code[b]? = some (.sweep sp j)) (hb : b < code.length)
    (hR : Rep (d := d) R c ℓ reg T) (hih : s.ih ≤ x.length + 1) (hch : s.ch ≤ s.cat.length) :
    RunsTo (hstepC code x) HC.wh (cfgAt code b s T)
      (cfgAt code (if sp.br (qs sp T (ℓ+1)) then b+1 else j) s (mix sp T (ℓ+1)))
      (sweepTime d ℓ) ((d+3)*(ℓ+2)) := by
  have hc' : code[(tgt code.length b).val]? = some (.sweep sp j) := by rw [tgt_val _ _ hb.le]; exact hc
  have := sweep_run (out := s.out) (x := x) hc' hih hch T ℓ ((d+3)*(ℓ+2)) hR.1 (hR.2.1 _ le_rfl) le_rfl
  rw [cfg_ite b j _ s _ hb.le] at this
  exact this
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d R c ℓ : ℕ} {code : List (AI d)} {x : List Bool}
theorem adder_step (hd : R*c = d+1) (p : AddP R) {b j : ℕ} (s : St R) (T : ℕ → Bool)
    (hcode : code[b]? = some (.sweep (addF R c p) j)) (hb : b < code.length)
    (hR : Rep (d := d) R c ℓ s.reg T) (hih : s.ih ≤ x.length + 1) (hch : s.ch ≤ s.cat.length) :
    RunsTo (hstepC code x) HC.wh (cfgAt code b s T)
      (cfgAt code (if p.brf (decide (2^(c*ℓ) ≤ Aval p s.reg + Bval c ℓ p s.reg + p.cin.toNat))
        then b+1 else j) s (mix (addF (d := d) R c p) T (ℓ+1)))
      (sweepTime d ℓ) ((d+3)*(ℓ+2)) ∧
    Rep (d := d) R c ℓ (addReg c ℓ p s.reg) (mix (addF (d := d) R c p) T (ℓ+1)) := by
  refine ⟨?_, add_rep hd p hR⟩
  have h := sweep_gen (x := x) s T s.reg hcode hb hR hih hch
  have e : (addF (d := d) R c p).br (qs (addF (d := d) R c p) T (ℓ+1)) =
      p.brf (decide (2^(c*ℓ) ≤ Aval p s.reg + Bval c ℓ p s.reg + p.cin.toNat)) := by
    show p.brf (qs (addF (d := d) R c p) T (ℓ+1)).1 = _
    rw [add_final hd p hR]
  rw [e] at h; exact h
theorem cond_sim (hd : R*c = d+1) (hc1 : 1 ≤ c) (hℓ : 1 ≤ ℓ) (cd : Cond R) :
    ∀ (pol : Bool) (j b : ℕ) (s : St R) (T : ℕ → Bool),
    code[b]? = some (compileCond R c cd pol j) → b < code.length →
    Rep (d := d) R c ℓ s.reg T → s.ih ≤ x.length + 1 → s.ch ≤ s.cat.length →
    ∃ T' n, n ≤ sweepTime d ℓ ∧
      RunsTo (hstepC code x) HC.wh (cfgAt code b s T)
        (cfgAt code (if (cd.eval x s == pol) then b+1 else j) s T') n ((d+3)*(ℓ+2)) ∧
      Rep (d := d) R c ℓ s.reg T' := by
  have hP : 0 < 2^(c*ℓ) := by positivity
  have hB : (0:ℕ) < (d+3)*(ℓ+2) := by positivity
  have h1 : 1 ≤ sweepTime d ℓ := by simp [sweepTime]
  induction cd with
  | zero r =>
    intro pol j b s T hcode hb hR hih hch
    obtain ⟨h, hr⟩ := adder_step (x := x) hd (apZero r pol) s T hcode hb hR hih hch
    refine ⟨_, _, le_rfl, ?_, hr⟩
    have e : (apZero r pol).brf (decide (2^(c*ℓ) ≤ Aval (apZero r pol) s.reg +
        Bval c ℓ (apZero r pol) s.reg + (apZero r pol).cin.toNat)) = ((Cond.zero r).eval x s == pol) := by
      simp only [apZero, Aval, Bval, optv, Cond.eval, if_true, Bool.toNat_false, Nat.add_zero]
      congr 1
      rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq]
      omega
    rw [e] at h; exact h
  | lt r t =>
    intro pol j b s T hcode hb hR hih hch
    obtain ⟨h, hr⟩ := adder_step (x := x) hd (apLt r t pol) s T hcode hb hR hih hch
    refine ⟨_, _, le_rfl, ?_, hr⟩
    have hbt := hR.2.2.1 t
    have e : (apLt r t pol).brf (decide (2^(c*ℓ) ≤ Aval (apLt r t pol) s.reg +
        Bval c ℓ (apLt r t pol) s.reg + (apLt r t pol).cin.toNat)) =
          ((Cond.lt r t).eval x s == pol) := by
      simp only [apLt, Aval, Bval, optv, Cond.eval, if_true, Bool.toNat_true]
      congr 1
      rw [Bool.eq_iff_iff]; simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      omega
    rw [e] at h; exact h
  | odd r =>
    intro pol j b s T hcode hb hR hih hch
    have h := sweep_gen (x := x) s T s.reg hcode hb hR hih hch
    rw [qs_withBr, mix_withBr] at h
    refine ⟨_, _, le_rfl, ?_, odd_rep hd hR r⟩
    have e : (withBr (oddF (d := d) R c r) (fun q => q.1 == pol)).br (qs (oddF (d := d) R c r) T (ℓ+1))
        = ((Cond.odd r).eval x s == pol) := by
      show ((qs (oddF (d := d) R c r) T (ℓ+1)).1 == pol) = _
      rw [odd_qs hd hR hc1 hℓ r (ℓ+1) (by omega), Nat.testBit_zero]
      simp only [Cond.eval]
      rcases Nat.mod_two_eq_zero_or_one (s.reg r) with h2 | h2 <;> rw [h2] <;> rfl
    rw [e] at h; exact h
  | inSym v =>
    intro pol j b s T hcode hb hR hih hch
    exact ⟨T, 1, h1, RunsTo.single (step_test s T hb.le hcode hih hch) (by simp [cfgAt, hB])
      (by simp [cfgAt, hB]), hR⟩
  | catSym v =>
    intro pol j b s T hcode hb hR hih hch
    exact ⟨T, 1, h1, RunsTo.single (step_test s T hb.le hcode hih hch) (by simp [cfgAt, hB])
      (by simp [cfgAt, hB]), hR⟩
  | inOrigin =>
    intro pol j b s T hcode hb hR hih hch
    exact ⟨T, 1, h1, RunsTo.single (step_test s T hb.le hcode hih hch) (by simp [cfgAt, hB])
      (by simp [cfgAt, hB]), hR⟩
  | catOrigin =>
    intro pol j b s T hcode hb hR hih hch
    exact ⟨T, 1, h1, RunsTo.single (step_test s T hb.le hcode hih hch) (by simp [cfgAt, hB])
      (by simp [cfgAt, hB]), hR⟩
  | neg cd ih =>
    intro pol j b s T hcode hb hR hih hch
    obtain ⟨T', n, hn, h, hr⟩ := ih (!pol) j b s T hcode hb hR hih hch
    refine ⟨T', n, hn, ?_, hr⟩
    have e : (cd.eval x s == !pol) = ((Cond.neg cd).eval x s == pol) := by
      simp only [Cond.eval]; cases cd.eval x s <;> cases pol <;> rfl
    rw [e] at h; exact h
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d R c ℓ : ℕ} {code : List (AI d)} {x : List Bool}
def OpPost (code : List (AI d)) (x : List Bool) (R c ℓ b : ℕ) (s : St R) (T : ℕ → Bool) (b' : ℕ)
    (s' : St R) (N : ℕ) : Prop :=
  ∃ T' n, n ≤ N ∧ RunsTo (hstepC code x) HC.wh (cfgAt code b s T) (cfgAt code b' s' T') n
    ((d+3)*(ℓ+2)) ∧ Rep (d := d) R c ℓ s'.reg T' ∧ s'.ih ≤ x.length + 1 ∧ s'.ch ≤ s'.cat.length
theorem one_add (hd : R*c = d+1) (p : AddP R) (hbr : ∀ v, p.brf v = true) {b j : ℕ} (s s' : St R)
    (T : ℕ → Bool) (hcode : code[b]? = some (.sweep (addF R c p) j)) (hb : b < code.length)
    (hR : Rep (d := d) R c ℓ s.reg T) (hih : s.ih ≤ x.length + 1) (hch : s.ch ≤ s.cat.length)
    (h1 : s'.ih = s.ih) (h2 : s'.ch = s.ch) (h3 : s'.cat = s.cat) (h4 : s'.out = s.out)
    (hreg : addReg c ℓ p s.reg = s'.reg) (N : ℕ) (hN : sweepTime d ℓ ≤ N) :
    OpPost code x R c ℓ b s T (b+1) s' N := by
  obtain ⟨h, hr⟩ := adder_step (x := x) hd p s T hcode hb hR hih hch
  rw [hbr, if_pos rfl] at h
  refine ⟨_, _, hN, ?_, hreg ▸ hr, by rw [h1]; exact hih, by rw [h2, h3]; exact hch⟩
  have e : cfgAt code (b+1) s (mix (addF (d := d) R c p) T (ℓ+1)) =
      cfgAt code (b+1) s' (mix (addF (d := d) R c p) T (ℓ+1)) := by
    simp only [cfgAt, h1, h2, h3, h4]
  rw [← e]; exact h
theorem sub_like (hd : R*c = d+1) (p : AddP R) (r : Fin R) (hbr : p.brf = id) (hdst : p.dst = some r)
    {b : ℕ} (s : St R) (T : ℕ → Bool)
    (hS : Seg code b [.sweep (addF R c p) (b+2), .jmp (b+3), .sweep (addF R c (apClr r)) 0])
    (hR : Rep (d := d) R c ℓ s.reg T) (hih : s.ih ≤ x.length + 1) (hch : s.ch ≤ s.cat.length)
    (v : ℕ)
    (hv1 : 2^(c*ℓ) ≤ Aval p s.reg + Bval c ℓ p s.reg + p.cin.toNat →
      addRes c ℓ p s.reg = v)
    (hv2 : ¬ 2^(c*ℓ) ≤ Aval p s.reg + Bval c ℓ p s.reg + p.cin.toNat → v = 0) :
    OpPost code x R c ℓ b s T (b+3) (setReg s r v) (2*sweepTime d ℓ + 1) := by
  have hL := hS.1; simp only [List.length_cons, List.length_nil] at hL
  have c0 : code[b]? = some (.sweep (addF R c p) (b+2)) := by simpa using hS.2 0 (by simp)
  have c1 : code[b+1]? = some (.jmp (b+3)) := by simpa using hS.2 1 (by simp)
  have c2 : code[b+2]? = some (.sweep (addF R c (apClr r)) 0) := by simpa using hS.2 2 (by simp)
  obtain ⟨h, hr⟩ := adder_step (x := x) hd p s T c0 (by omega) hR hih hch
  rw [hbr] at h
  have hB : (0:ℕ) < (d+3)*(ℓ+2) := by positivity
  by_cases hc : 2^(c*ℓ) ≤ Aval p s.reg + Bval c ℓ p s.reg + p.cin.toNat
  · rw [id, decide_eq_true hc, if_pos rfl] at h
    have hj := step_jmp (x := x) s (mix (addF (d := d) R c p) T (ℓ+1)) (by omega) c1 hih hch
    refine ⟨mix (addF (d := d) R c p) T (ℓ+1), sweepTime d ℓ + 1, by omega, ?_, ?_, hih, hch⟩
    · have := h.trans (RunsTo.single hj (by simp [cfgAt, hB]) (by simp [cfgAt, hB]))
      exact this
    · have e : addReg c ℓ p s.reg = (setReg s r v).reg := by
        simp only [addReg, hdst, setReg]; rw [hv1 hc]
      exact e ▸ hr
  · rw [id, decide_eq_false hc] at h
    simp only [Bool.false_eq_true, if_false] at h
    let s1 : St R := setReg s r (addRes c ℓ p s.reg)
    have hr1 : Rep (d := d) R c ℓ s1.reg (mix (addF (d := d) R c p) T (ℓ+1)) := by
      have e : addReg c ℓ p s.reg = s1.reg := by simp only [addReg, hdst, s1, setReg]
      exact e ▸ hr
    obtain ⟨T2, n2, hn2, h2, hr2, -, -⟩ := one_add (x := x) hd (apClr r) (fun _ => rfl) s1 (setReg s r v)
      _ c2 (by omega) hr1 hih hch rfl rfl rfl rfl
      (by simp only [addReg, apClr, s1, setReg, addRes, Aval, Bval, optv, Function.update_idem]
          rw [hv2 hc]; simp) (sweepTime d ℓ) le_rfl
    refine ⟨T2, _, ?_, h.trans h2, hr2, hih, hch⟩
    omega
theorem op_sim (hd : R*c = d+1) {w : ℕ} (hw : w = c*ℓ) (o : Op R) (b : ℕ) (s : St R) (T : ℕ → Bool)
    (hS : Seg code b (compileOp R c o b)) (hR : Rep (d := d) R c ℓ s.reg T)
    (hih : s.ih ≤ x.length + 1) (hch : s.ch ≤ s.cat.length) :
    OpPost code x R c ℓ b s T (b + olen o) (o.sem x w s) (2*sweepTime d ℓ + 1) := by
  subst hw
  have hP : 0 < 2^(c*ℓ) := by positivity
  have hB : (0:ℕ) < (d+3)*(ℓ+2) := by positivity
  have hN : sweepTime d ℓ ≤ 2*sweepTime d ℓ + 1 := by omega
  cases o with
  | inc r =>
    obtain ⟨c0, hb⟩ := hS.sing
    exact one_add hd _ (fun _ => rfl) s ((Op.inc r).sem x (c*ℓ) s) T c0 hb hR hih hch rfl rfl rfl rfl
      (by simp [addReg, apInc, addRes, Aval, Bval, optv, Op.sem, setReg]) _ hN
  | clr r =>
    obtain ⟨c0, hb⟩ := hS.sing
    exact one_add hd _ (fun _ => rfl) s ((Op.clr r).sem x (c*ℓ) s) T c0 hb hR hih hch rfl rfl rfl rfl
      (by simp [addReg, apClr, addRes, Aval, Bval, optv, Op.sem, setReg]) _ hN
  | mov r t =>
    obtain ⟨c0, hb⟩ := hS.sing
    exact one_add hd _ (fun _ => rfl) s ((Op.mov r t).sem x (c*ℓ) s) T c0 hb hR hih hch rfl rfl rfl rfl
      (by simp [addReg, apMov, addRes, Aval, Bval, optv, Op.sem, setReg, Nat.mod_eq_of_lt (hR.2.2.1 t)])
      _ hN
  | add r t =>
    obtain ⟨c0, hb⟩ := hS.sing
    exact one_add hd _ (fun _ => rfl) s ((Op.add r t).sem x (c*ℓ) s) T c0 hb hR hih hch rfl rfl rfl rfl
      (by simp [addReg, apAdd, addRes, Aval, Bval, optv, Op.sem, setReg]) _ hN
  | shl r =>
    obtain ⟨c0, hb⟩ := hS.sing
    exact one_add hd _ (fun _ => rfl) s ((Op.shl r).sem x (c*ℓ) s) T c0 hb hR hih hch rfl rfl rfl rfl
      (by simp [addReg, apShl, addRes, Aval, Bval, optv, Op.sem, setReg, two_mul]) _ hN
  | shr r =>
    obtain ⟨c0, hb⟩ := hS.sing
    have h := sweep_gen (x := x) s T s.reg c0 hb hR hih hch
    simp only [shrF, if_true] at h
    exact ⟨_, _, hN, h, shr_rep hd hR r, hih, hch⟩
  | dec r =>
    have := sub_like (x := x) hd (apDec r) r rfl rfl s T hS hR hih hch (s.reg r - 1)
      (by intro hc; simp only [addRes, Aval, Bval, optv, apDec, if_true, Bool.toNat_false] at hc ⊢
          have := hR.2.2.1 r
          rw [show s.reg r + (2^(c*ℓ) - 1 - 0) + 0 = (s.reg r - 1) + 2^(c*ℓ) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      (by intro hc; simp only [Aval, Bval, optv, apDec, if_true, Bool.toNat_false] at hc; omega)
    exact this
  | sub r t =>
    have := sub_like (x := x) hd (apSub r t) r rfl rfl s T hS hR hih hch (s.reg r - s.reg t)
      (by intro hc; simp only [addRes, Aval, Bval, optv, apSub, if_true, Bool.toNat_true] at hc ⊢
          have := hR.2.2.1 r; have := hR.2.2.1 t
          rw [show s.reg r + (2^(c*ℓ) - 1 - s.reg t) + 1 = (s.reg r - s.reg t) + 2^(c*ℓ) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
      (by intro hc; simp only [Aval, Bval, optv, apSub, if_true, Bool.toNat_true] at hc
          have := hR.2.2.1 t; omega)
    exact this
  | inL =>
    obtain ⟨c0, hb⟩ := hS.sing
    obtain ⟨h1, h2, h3, h4⟩ := step_prim (w := c*ℓ) (o := Op.inL) rfl s T hb.le c0 hih hch
    exact ⟨T, 1, by omega, RunsTo.single h1 (by simp [cfgAt, hB]) (by simp [cfgAt, hB]), h2 ▸ hR, h3, h4⟩
  | inR =>
    obtain ⟨c0, hb⟩ := hS.sing
    obtain ⟨h1, h2, h3, h4⟩ := step_prim (w := c*ℓ) (o := Op.inR) rfl s T hb.le c0 hih hch
    exact ⟨T, 1, by omega, RunsTo.single h1 (by simp [cfgAt, hB]) (by simp [cfgAt, hB]), h2 ▸ hR, h3, h4⟩
  | catL =>
    obtain ⟨c0, hb⟩ := hS.sing
    obtain ⟨h1, h2, h3, h4⟩ := step_prim (w := c*ℓ) (o := Op.catL) rfl s T hb.le c0 hih hch
    exact ⟨T, 1, by omega, RunsTo.single h1 (by simp [cfgAt, hB]) (by simp [cfgAt, hB]), h2 ▸ hR, h3, h4⟩
  | catR =>
    obtain ⟨c0, hb⟩ := hS.sing
    obtain ⟨h1, h2, h3, h4⟩ := step_prim (w := c*ℓ) (o := Op.catR) rfl s T hb.le c0 hih hch
    exact ⟨T, 1, by omega, RunsTo.single h1 (by simp [cfgAt, hB]) (by simp [cfgAt, hB]), h2 ▸ hR, h3, h4⟩
  | catW bb =>
    obtain ⟨c0, hb⟩ := hS.sing
    obtain ⟨h1, h2, h3, h4⟩ := step_prim (w := c*ℓ) (o := Op.catW bb) rfl s T hb.le c0 hih hch
    exact ⟨T, 1, by omega, RunsTo.single h1 (by simp [cfgAt, hB]) (by simp [cfgAt, hB]), h2 ▸ hR, h3, h4⟩
  | emit bb =>
    obtain ⟨c0, hb⟩ := hS.sing
    obtain ⟨h1, h2, h3, h4⟩ := step_prim (w := c*ℓ) (o := Op.emit bb) rfl s T hb.le c0 hih hch
    exact ⟨T, 1, by omega, RunsTo.single h1 (by simp [cfgAt, hB]) (by simp [cfgAt, hB]), h2 ▸ hR, h3, h4⟩
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d R c ℓ : ℕ} {code : List (AI d)} {x : List Bool}
theorem seg3 {a j1 : AI d} {l1 : List (AI d)} {b : ℕ} (h : Seg code b ([a] ++ l1 ++ [j1])) :
    code[b]? = some a ∧ b < code.length ∧ Seg code (b+1) l1 ∧
      code[b+1+l1.length]? = some j1 ∧ b+1+l1.length < code.length := by
  obtain ⟨h1, h2⟩ := h.left.left.sing
  have h3 : Seg code (b+1) l1 := by
    have := h.left.right; simpa using this
  have e : b + ([a] ++ l1).length = b+1+l1.length := by simp; omega
  have h4 := h.right; rw [e] at h4
  obtain ⟨h5, h6⟩ := h4.sing
  exact ⟨h1, h2, h3, h5, h6⟩
theorem seg4 {a j1 : AI d} {l1 l2 : List (AI d)} {b : ℕ} (h : Seg code b ([a] ++ l1 ++ [j1] ++ l2)) :
    code[b]? = some a ∧ b < code.length ∧ Seg code (b+1) l1 ∧
      code[b+1+l1.length]? = some j1 ∧ b+1+l1.length < code.length ∧
      Seg code (b+1+l1.length+1) l2 := by
  obtain ⟨h1, h2, h3, h5, h6⟩ := seg3 h.left
  have e : b + ([a] ++ l1 ++ [j1]).length = b+1+l1.length+1 := by simp; omega
  have h4 := h.right; rw [e] at h4
  exact ⟨h1, h2, h3, h5, h6, h4⟩
theorem sim (hd : R*c = d+1) (hc1 : 1 ≤ c) (hℓ : 1 ≤ ℓ) {w : ℕ} (hw : w = c*ℓ)
    {P : Prog R} {s s' : St R} {t : ℕ} (hE : Exec x w P s s' t) :
    ∀ b (T : ℕ → Bool), Seg code b (compile R c P b) → Rep (d := d) R c ℓ s.reg T →
      s.ih ≤ x.length + 1 → s.ch ≤ s.cat.length →
      OpPost code x R c ℓ b s T (b + plen P) s' ((2*sweepTime d ℓ + 2) * t) := by
  have hB : (0:ℕ) < (d+3)*(ℓ+2) := by positivity
  induction hE with
  | skip s =>
    intro b T _ hR hih hch
    exact ⟨T, 0, le_rfl, RunsTo.refl _ (by simp [cfgAt, hB]), hR, hih, hch⟩
  | op o s =>
    intro b T hS hR hih hch
    obtain ⟨T', n, hn, h, hr, h1, h2⟩ := op_sim (x := x) hd hw o b s T hS hR hih hch
    exact ⟨T', n, by simp only [Nat.mul_one]; omega, h, hr, h1, h2⟩
  | @seq p q s s₁ s₂ t₁ t₂ _ _ ih1 ih2 =>
    intro b T hS hR hih hch
    obtain ⟨T1, n1, hn1, h1, hr1, hi1, hc1'⟩ := ih1 b T hS.left hR hih hch
    have hS2 := hS.right
    rw [compile_length] at hS2
    obtain ⟨T2, n2, hn2, h2, hr2, hi2, hc2⟩ := ih2 (b + plen p) T1 hS2 hr1 hi1 hc1'
    refine ⟨T2, n1 + n2, by rw [Nat.mul_add]; omega, ?_, hr2, hi2, hc2⟩
    have := h1.trans h2
    simp only [plen]; rwa [← Nat.add_assoc]
  | @iteT cd p q s s' t hcnd _ ih =>
    intro b T hS hR hih hch
    simp only [compile] at hS
    obtain ⟨c0, hb0, hSp, cj, hbj, -⟩ := seg4 hS
    rw [compile_length] at cj hbj
    obtain ⟨T1, n1, hn1, h1, hr1⟩ := cond_sim (x := x) hd hc1 hℓ cd true _ b s T c0 hb0 hR hih hch
    rw [hcnd] at h1; simp only [BEq.rfl, if_true] at h1
    obtain ⟨T2, n2, hn2, h2, hr2, hi2, hc2⟩ := ih (b+1) T1 hSp hr1 hih hch
    have hj := step_jmp (x := x) s' T2 hbj.le cj hi2 hc2
    refine ⟨T2, n1 + n2 + 1, by rw [Nat.mul_succ]; omega, ?_, hr2, hi2, hc2⟩
    have := (h1.trans h2).trans (RunsTo.single hj (by simp [cfgAt, hB]) (by simp [cfgAt, hB]))
    simp only [plen]; rwa [show b + (plen p + plen q + 2) = b + plen p + plen q + 2 by ring]
  | @iteF cd p q s s' t hcnd _ ih =>
    intro b T hS hR hih hch
    simp only [compile] at hS
    obtain ⟨c0, hb0, -, -, -, hSq⟩ := seg4 hS
    rw [compile_length, show b + 1 + plen p + 1 = b + plen p + 2 by ring] at hSq
    obtain ⟨T1, n1, hn1, h1, hr1⟩ := cond_sim (x := x) hd hc1 hℓ cd true _ b s T c0 hb0 hR hih hch
    rw [hcnd] at h1; simp only [show (false == true) = false from rfl, Bool.false_eq_true, if_false] at h1
    obtain ⟨T2, n2, hn2, h2, hr2, hi2, hc2⟩ := ih (b + plen p + 2) T1 hSq hr1 hih hch
    refine ⟨T2, n1 + n2, by rw [Nat.mul_succ]; omega, ?_, hr2, hi2, hc2⟩
    have := h1.trans h2
    simp only [plen]; rwa [show b + (plen p + plen q + 2) = b + plen p + 2 + plen q by ring]
  | @loopF cd p s hcnd =>
    intro b T hS hR hih hch
    simp only [compile] at hS
    obtain ⟨c0, hb0, -, -, -⟩ := seg3 hS
    obtain ⟨T1, n1, hn1, h1, hr1⟩ := cond_sim (x := x) hd hc1 hℓ cd true _ b s T c0 hb0 hR hih hch
    rw [hcnd] at h1; simp only [show (false == true) = false from rfl, Bool.false_eq_true, if_false] at h1
    refine ⟨T1, n1, by omega, ?_, hr1, hih, hch⟩
    simp only [plen]; rwa [show b + (plen p + 2) = b + plen p + 2 by ring]
  | @loopT cd p s s₁ s₂ t₁ t₂ hcnd _ _ ih1 ih2 =>
    intro b T hS hR hih hch
    have hS0 := hS
    simp only [compile] at hS
    obtain ⟨c0, hb0, hSp, cj, hbj⟩ := seg3 hS
    rw [compile_length] at cj hbj
    obtain ⟨T1, n1, hn1, h1, hr1⟩ := cond_sim (x := x) hd hc1 hℓ cd true _ b s T c0 hb0 hR hih hch
    rw [hcnd] at h1; simp only [BEq.rfl, if_true] at h1
    obtain ⟨T2, n2, hn2, h2, hr2, hi2, hc2⟩ := ih1 (b+1) T1 hSp hr1 hih hch
    have hj := step_jmp (x := x) s₁ T2 hbj.le cj hi2 hc2
    obtain ⟨T3, n3, hn3, h3, hr3, hi3, hc3⟩ := ih2 b T2 hS0 hr2 hi2 hc2
    refine ⟨T3, n1 + n2 + 1 + n3, ?_, ?_, hr3, hi3, hc3⟩
    · rw [show t₁ + t₂ + 1 = t₁ + t₂ + 1 from rfl, Nat.mul_succ, Nat.mul_add]; omega
    · exact ((h1.trans h2).trans (RunsTo.single hj (by simp [cfgAt, hB]) (by simp [cfgAt, hB]))).trans h3
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl.Comp
open CatalyticMatching.General
variable {d R : ℕ}
def pEnd (sn : Sens) : Bool := !(sn.i == none && !sn.io)
def I1 : List (AI d) := [.sweep cntF 0, .test pEnd 4, .prim .inR, .jmp 0]
def sk (τ : List Bool) (k : ℕ) : St R := ⟨fun _ => 0, k, 0, τ, []⟩
theorem sweepTime_mono (d : ℕ) {m m' : ℕ} (h : m ≤ m') : sweepTime d m ≤ sweepTime d m' := by
  unfold sweepTime
  have := Nat.mul_le_mul_right (5*d+13) (show m+1 ≤ m'+1 by omega)
  have := Nat.mul_le_mul_left (d+3) (show m+1 ≤ m'+1 by omega)
  omega
theorem init_loop {code : List (AI d)} {x τ : List Bool}
    (h0 : code[0]? = some (.sweep cntF 0)) (h1 : code[1]? = some (.test pEnd 4))
    (h2 : code[2]? = some (.prim .inR)) (h3 : code[3]? = some (.jmp 0)) (hlen : 4 ≤ code.length) :
    ∀ m k (T : ℕ → Bool), k + m = x.length + 1 → CntRep (d := d) k (Nat.size k) T →
      ∃ T' n, n ≤ (m+1)*(sweepTime d (Nat.size (x.length+2)) + 3) ∧
        RunsTo (hstepC code x) HC.wh (cfgAt code 0 (sk (R := R) τ k) T)
          (cfgAt code 4 (sk (R := R) τ (x.length+1)) T') n ((d+3)*(Nat.size (x.length+2)+2)) ∧
        CntRep (d := d) (x.length+2) (Nat.size (x.length+2)) T' := by
  intro m
  have hB : (0:ℕ) < (d+3)*(Nat.size (x.length+2)+2) := by positivity
  induction m with
  | zero =>
    intro k T hk hC
    simp only [Nat.add_zero] at hk
    subst hk
    have hc' : code[(tgt code.length 0).val]? = some (.sweep cntF 0) := by
      rw [tgt_val _ _ (by omega)]; exact h0
    have hsz : Nat.size (x.length+1) ≤ Nat.size (x.length+2) := Nat.size_le_size (by omega)
    have hs := sweep_run (out := []) (x := x) (ih := x.length+1) (ch := 0) (cat := τ) hc' (by omega)
      (by simp) T (Nat.size (x.length+1)) ((d+3)*(Nat.size (x.length+2)+2)) hC.2.1
      (hC.2.2.2.1 _ le_rfl) (Nat.mul_le_mul_left _ (by omega))
    have e : (⟨some (if (cntF (d := d)).br (qs (cntF (d := d)) T (Nat.size (x.length+1) + 1)) then
        nxT code (tgt code.length 0) else nxF code 0), x.length+1, 0, 0,
        mix (cntF (d := d)) T (Nat.size (x.length+1) + 1), τ, []⟩ : HC (StT code)) =
        cfgAt code 1 (sk (R := R) τ (x.length+1)) (mix (cntF (d := d)) T (Nat.size (x.length+1) + 1)) := by
      simp only [cntF, if_true, cfgAt, nxT, sk, tgt_val _ _ (show 0 ≤ code.length by omega)]
    rw [e] at hs
    have ht := step_test (x := x) (sk (R := R) τ (x.length+1))
      (mix (cntF (d := d)) T (Nat.size (x.length+1) + 1)) (by omega) h1 (by simp [sk]) (by simp [sk])
    have hp : pEnd (sensSt x (sk (R := R) τ (x.length+1))) = false := by
      simp [pEnd, sensSt, sk]
    rw [hp] at ht; simp only [Bool.false_eq_true, if_false] at ht
    refine ⟨_, _, ?_, hs.trans (RunsTo.single ht (by simp [cfgAt, hB]) (by simp [cfgAt, hB])),
      cnt_rep hC⟩
    have := sweepTime_mono d hsz
    omega
  | succ m ih =>
    intro k T hk hC
    have hkL : k ≤ x.length := by omega
    have hc' : code[(tgt code.length 0).val]? = some (.sweep cntF 0) := by
      rw [tgt_val _ _ (by omega)]; exact h0
    have hsz : Nat.size k ≤ Nat.size (x.length+2) := Nat.size_le_size (by omega)
    have hs := sweep_run (out := []) (x := x) (ih := k) (ch := 0) (cat := τ) hc' (by omega)
      (by simp) T (Nat.size k) ((d+3)*(Nat.size (x.length+2)+2)) hC.2.1
      (hC.2.2.2.1 _ le_rfl) (Nat.mul_le_mul_left _ (by omega))
    have e : (⟨some (if (cntF (d := d)).br (qs (cntF (d := d)) T (Nat.size k + 1)) then
        nxT code (tgt code.length 0) else nxF code 0), k, 0, 0,
        mix (cntF (d := d)) T (Nat.size k + 1), τ, []⟩ : HC (StT code)) =
        cfgAt code 1 (sk (R := R) τ k) (mix (cntF (d := d)) T (Nat.size k + 1)) := by
      simp only [cntF, if_true, cfgAt, nxT, sk, tgt_val _ _ (show 0 ≤ code.length by omega)]
    rw [e] at hs
    set T1 := mix (cntF (d := d)) T (Nat.size k + 1)
    have ht := step_test (x := x) (sk (R := R) τ k) T1 (by omega) h1 (by simp [sk]; omega) (by simp [sk])
    have hp : pEnd (sensSt x (sk (R := R) τ k)) = true := by
      simp only [pEnd, sensSt, sk]
      by_cases k0 : k = 0
      · simp [k0]
      · have : k - 1 < x.length := by omega
        simp [k0, this]
    rw [hp] at ht; simp only [if_true] at ht
    obtain ⟨hpr, -, -, -⟩ := step_prim (x := x) (w := 0) (o := Op.inR) rfl (sk (R := R) τ k) T1
      (by omega) h2 (by simp [sk]; omega) (by simp [sk])
    have e : cfgAt code (2+1) ((Op.inR : Op R).sem x 0 (sk τ k)) T1 = cfgAt code 3 (sk (R := R) τ (k+1)) T1 := by
      simp [cfgAt, Op.sem, sk, hkL]
    rw [e] at hpr
    have hj := step_jmp (x := x) (sk (R := R) τ (k+1)) T1 (by omega) h3 (by simp [sk]; omega) (by simp [sk])
    obtain ⟨T', n, hn, hr, hC'⟩ := ih (k+1) T1 (by omega) (cnt_rep hC)
    refine ⟨T', _, ?_, (((hs.trans (RunsTo.single ht (by simp [cfgAt, hB]) (by simp [cfgAt, hB]))).trans
      (RunsTo.single hpr (by simp [cfgAt, hB]) (by simp [cfgAt, hB]))).trans
      (RunsTo.single hj (by simp [cfgAt, hB]) (by simp [cfgAt, hB]))).trans hr, hC'⟩
    have := sweepTime_mono d hsz
    rw [Nat.succ_mul]
    omega
end CatalyticMatching.Impl.Comp
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General CatalyticMatching.Impl.Comp
def I2code {R : ℕ} (r0 : Fin R) : Prog R :=
  .seq (.loop (.neg .inOrigin) (.seq (.op (.inc r0)) (.op .inL))) (.op (.inc r0))
theorem logBudget_eq (L : ℕ) : logBudget L = Nat.size (L+2) := by
  unfold logBudget
  apply le_antisymm
  · rw [Nat.succ_le_iff, Nat.lt_size]; exact Nat.pow_log_le_self 2 (by omega)
  · rw [Nat.size_le]; exact Nat.lt_pow_succ_log_self (by norm_num) _
def uSt {R : ℕ} (r0 : Fin R) (L : ℕ) (τ : List Bool) (k : ℕ) : St R :=
  ⟨Function.update (fun _ => 0) r0 (L+1-k), k, 0, τ, []⟩
theorem loop_exec {R : ℕ} (r0 : Fin R) (x τ : List Bool) (w : ℕ) (hw : x.length + 2 < 2^w) :
    ∀ k ≤ x.length + 1, Exec x w (.loop (.neg .inOrigin) (.seq (.op (.inc r0)) (.op .inL)))
      (uSt r0 x.length τ k) (uSt r0 x.length τ 0) (3*k+1) := by
  intro k
  induction k with
  | zero => intro _; exact Exec.loopF (by simp [Cond.eval, uSt])
  | succ k ih =>
    intro hk
    have hb := Exec.seq (Exec.op (x := x) (w := w) (Op.inc r0) (uSt r0 x.length τ (k+1)))
      (Exec.op (x := x) (w := w) Op.inL _)
    have e : Op.sem x w Op.inL (Op.sem x w (Op.inc r0) (uSt r0 x.length τ (k+1))) =
        uSt r0 x.length τ k := by
      have hm : (x.length + 1 - (k+1) + 1) % 2^w = x.length + 1 - k := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [Op.sem, setReg, uSt, Function.update_self, Function.update_idem, hm]
      simp
    rw [e] at hb
    have := Exec.loopT (by simp [Cond.eval, uSt]) hb (ih (by omega))
    rwa [show 1 + 1 + (3*k+1) + 1 = 3*(k+1)+1 by ring] at this
theorem compileCorrect : CompileCorrect := by
  intro R c hR hc P
  have hRc : 1 ≤ R*c := Nat.mul_pos hR hc
  obtain ⟨d, hd⟩ : ∃ d, R*c = d+1 := ⟨R*c-1, by omega⟩
  let r0 : Fin R := ⟨0, hR⟩
  let C : List (AI d) := compile R c (.seq (I2code r0) P) 4
  let code : List (AI d) := I1 ++ C
  refine ⟨mkMachine code, 50*(d+3), 3*(d+3), ?_⟩
  intro x τ s' t hE
  have hℓ : logBudget x.length = Nat.size (x.length+2) := logBudget_eq _
  rw [hℓ] at hE ⊢
  set ℓ := Nat.size (x.length+2) with hℓdef
  have hℓ1 : 1 ≤ ℓ := by rw [hℓdef, Nat.succ_le_iff, Nat.lt_size]; omega
  have hw2 : x.length + 2 < 2^(c*ℓ) := lt_of_lt_of_le (Nat.lt_size_self _)
    (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hB : (0:ℕ) < (d+3)*(ℓ+2) := by positivity
  have hlenC : C.length = plen (Prog.seq (I2code r0) P) := compile_length c _ _
  have hlen : code.length = 4 + plen (Prog.seq (I2code r0) P) := by
    simp [code, I1, hlenC]; omega
  have h0 : code[0]? = some (.sweep cntF 0) := by simp [code, I1]
  have h1 : code[1]? = some (.test pEnd 4) := by simp [code, I1]
  have h2 : code[2]? = some (.prim .inR) := by simp [code, I1]
  have h3 : code[3]? = some (.jmp 0) := by simp [code, I1]
  have hseg : Seg code 4 C := by
    refine ⟨by rw [hlen, hlenC], fun k hk => ?_⟩
    simp only [code, I1]
    rw [List.getElem?_append_right (by simp)]
    simp
  obtain ⟨T1, n1, hn1, hr1, hC1⟩ := init_loop (R := R) (x := x) (τ := τ) h0 h1 h2 h3 (by omega)
    (x.length+1) 0 (fun _ => false) (by omega) (by rw [Nat.size_zero]; exact cntRep_zero)
  have hE2 : Exec x (c*ℓ) (.seq (I2code r0) P) (uSt r0 x.length τ (x.length+1)) s'
      (3*(x.length+1)+1+1 + t) := by
    have hl := loop_exec r0 x τ (c*ℓ) hw2 (x.length+1) le_rfl
    have hi := Exec.seq hl (Exec.op (x := x) (w := c*ℓ) (Op.inc r0) (uSt r0 x.length τ 0))
    have e : Op.sem x (c*ℓ) (Op.inc r0) (uSt r0 x.length τ 0) = initSt x τ := by
      simp only [Op.sem, setReg, uSt, initSt, Function.update_self, Function.update_idem]
      rw [Nat.mod_eq_of_lt (by omega)]
      congr 1
      funext r
      by_cases hr : r = r0
      · subst hr; simp [r0]
      · rw [Function.update_of_ne hr]
        have : r.val ≠ 0 := fun h => hr (Fin.ext h)
        simp [this]
    rw [e] at hi
    exact Exec.seq hi hE
  have hreg0 : (uSt r0 x.length τ (x.length+1)).reg = fun _ => 0 := by
    funext r; simp [uSt]
  have hR1 : Rep (d := d) R c ℓ (uSt r0 x.length τ (x.length+1)).reg T1 := by
    rw [hreg0]; exact cnt_to_rep hd hC1
  obtain ⟨T2, n2, hn2, hr2, -, hi2, hc2⟩ := sim (code := code) (x := x) hd hc hℓ1 rfl hE2 4 T1
    hseg hR1 (by simp [uSt]) (by simp [uSt])
  have hhalt := step_halt (x := x) s' T2 (show 4 + plen (Prog.seq (I2code r0) P) ≤ code.length by omega)
    (by rw [← hlen]; simp) hi2 hc2
  have hall := (hr1.trans hr2).trans (RunsTo.single hhalt (by simp [cfgAt, hB]) (by simp [hB]))
  have hinit : cfgAt code 0 (sk (R := R) τ 0) (fun _ => false) =
      ⟨some (⟨0, by omega⟩, .start), 0, 0, 0, fun _ => false, τ, []⟩ := by
    simp [cfgAt, sk, tgt]
  rw [hinit] at hall
  refine ⟨n1 + n2 + 1, ?_, ⟨_, by rw [run_eq_iter, hall.1]; rfl, rfl, rfl, rfl⟩, ?_⟩
  · 
    have hst : sweepTime d ℓ + 3 ≤ (ℓ+1)*(6*d+20) := by unfold sweepTime; nlinarith
    have hst2 : 2*sweepTime d ℓ + 2 ≤ (ℓ+1)*(12*d+36) := by unfold sweepTime; nlinarith
    have e1 : n1 ≤ (t + x.length + 2) * ((ℓ+1)*(6*d+20)) :=
      le_trans hn1 (Nat.mul_le_mul (by omega) hst)
    have e2 : n2 ≤ ((ℓ+1)*(12*d+36)) * (3*(t + x.length + 2)) :=
      le_trans hn2 (Nat.mul_le_mul hst2 (by omega))
    have e3 : 1 ≤ (ℓ+1)*(t + x.length + 2) := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
    nlinarith [Nat.zero_le (d*((ℓ+1)*(t + x.length + 2)))]
  · 
    intro k hk cfg hrun
    rw [run_eq_iter] at hrun
    obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.mp hrun
    have h4 : h.wh < (d+3)*(ℓ+2) := hall.2 k hk h hh
    show h.wh < 3*(d+3)*ℓ
    have : (d+3)*(ℓ+2) ≤ 3*(d+3)*ℓ := by nlinarith
    omega
end CatalyticMatching.Impl
end


