-- Prove2me | solution 1 for CutRankSched.Impl.top_machine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:08:52.888695+00:00
-- url     : https://prove2.me/submissions/d7c1ee97-f33c-4e52-a66b-0da4bb8fab0a

import Definitions.hex_89.hex_49.Def_DetDLP_PolyTBridge
import Definitions.hex_a3.hex_df.Def_CutRankSched_Impl_Base
section
set_option autoImplicit false
namespace CutRankSched.Impl.TopAux
open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.GuardedCompiler
open DetDLP.PolyTBridge
theorem step_len {r s l : ℕ} (p : BitProgram.Program r s l) {a b : BitProgram.Cfg r s l}
    (h : BitProgram.step p a = some b) (j : Fin s) :
    (b.stacks j).length ≤ (a.stacks j).length + 1 := by
  obtain ⟨pc, regs, S⟩ := a
  cases pc with
  | none => simp at h
  | some lab =>
    simp only [BitProgram.step, Option.map_some, Option.some.injEq] at h
    subst h
    cases p.code lab <;> simp only [BitProgram.execInstr] <;>
      first
      | omega
      | (by_cases hj : j = ‹Fin s› <;>
          simp [Function.update_apply, hj] <;> omega)
      | skip
theorem trace_len {r s l : ℕ} {p : BitProgram.Program r s l} {n : ℕ}
    {a b : BitProgram.Cfg r s l} (h : BitProgram.Trace p n a b) (j : Fin s) :
    (b.stacks j).length ≤ (a.stacks j).length + n := by
  induction h with
  | refl => simp
  | cons hs _ ih => have := step_len p hs j; omega
section Table
variable {Q : Type} [Fintype Q]
def GoesB (ops : Q → Op Q) (start : Q) (n : ℕ) (q : Q) (d : Mem) (u : Option Q) (e : Mem)
    (Bd : Port → ℕ) : Prop :=
  ∀ r : Reg, ∃ r' : Reg, ∃ m ≤ n,
    BitProgram.Trace (table ops start) m (cfg (some q) r d) (cfg u r' e) ∧
    ∀ k c, k ≤ m → BitProgram.Trace (table ops start) k (cfg (some q) r d) c →
      ∀ j : Port, (c.stacks (port j)).length ≤ Bd j
variable {ops : Q → Op Q} {start q t : Q} {u : Option Q} {d e g : Mem} {n m : ℕ} {Bd : Port → ℕ}
theorem GoesB.of_goes (h : Goes ops start n q d u e) (hb : ∀ j, (d j).length + n ≤ Bd j) :
    GoesB ops start n q d u e Bd := by
  intro r
  obtain ⟨r', m, hm, tr⟩ := h r
  refine ⟨r', m, hm, tr, ?_⟩
  intro k c hk hc j
  have := trace_len hc (port j)
  simp only [cfg, physical_get] at this
  have := hb j
  omega
theorem GoesB.trans (h : GoesB ops start n q d (some t) e Bd) (h' : GoesB ops start m t e u g Bd) :
    GoesB ops start (n + m) q d u g Bd := by
  intro r
  obtain ⟨r1, m1, hm1, tr1, b1⟩ := h r
  obtain ⟨r2, m2, hm2, tr2, b2⟩ := h' r1
  exact ⟨r2, m1 + m2, by omega, tr1.trans tr2,
    trace_prefix_bound_trans (P := fun c : BitProgram.Cfg _ _ _ =>
      ∀ j : Port, (c.stacks (port j)).length ≤ Bd j) tr1 b1 b2⟩
theorem GoesB.mono (h : GoesB ops start n q d u e Bd) (hn : n ≤ m) :
    GoesB ops start m q d u e Bd := by
  intro r
  obtain ⟨r', k, hk, tr, b⟩ := h r
  exact ⟨r', k, by omega, tr, b⟩
theorem GoesB.zero : GoesB ops start 0 q d (some q) d Bd ↔ ∀ j, (d j).length ≤ Bd j := by
  constructor
  · intro h j
    obtain ⟨r', k, hk, tr, b⟩ := h (fun _ => false)
    have := b 0 _ (Nat.zero_le _) (.refl _) j
    simpa [cfg] using this
  · intro h
    exact GoesB.of_goes Goes.refl (by simpa using h)
end Table
section Relabel
variable {r s l l' : ℕ}
def relab (φ : Fin l → Fin l') (tgt : Fin l') : BitProgram.Instr r s l → BitProgram.Instr r s l'
  | .halt => .goto tgt
  | .goto n => .goto (φ n)
  | .set d v n => .set d v (φ n)
  | .copy d a n => .copy d a (φ n)
  | .bnot d a n => .bnot d a (φ n)
  | .band d a b n => .band d a b (φ n)
  | .bor d a b n => .bor d a b (φ n)
  | .bxor d a b n => .bxor d a b (φ n)
  | .branch t y n => .branch t (φ y) (φ n)
  | .push st a n => .push st a (φ n)
  | .peek st v pr n => .peek st v pr (φ n)
  | .pop st v pr n => .pop st v pr (φ n)
def mapCfg (φ : Fin l → Fin l') (tgt : Fin l') (c : BitProgram.Cfg r s l) : BitProgram.Cfg r s l' :=
  ⟨some (c.pc.elim tgt φ), c.regs, c.stacks⟩
theorem relab_step (p : BitProgram.Program r s l) (p' : BitProgram.Program r s l')
    (φ : Fin l → Fin l') (tgt : Fin l') (hcode : ∀ a, p'.code (φ a) = relab φ tgt (p.code a))
    {a b : BitProgram.Cfg r s l} (h : BitProgram.step p a = some b) :
    BitProgram.step p' (mapCfg φ tgt a) = some (mapCfg φ tgt b) := by
  obtain ⟨pc, regs, S⟩ := a
  cases pc with
  | none => simp at h
  | some lab =>
    simp only [BitProgram.step, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [BitProgram.step, mapCfg, Option.elim, Option.map_some, hcode]
    cases p.code lab <;> simp [relab, BitProgram.execInstr, mapCfg] <;> split_ifs <;> rfl
theorem relab_trace (p : BitProgram.Program r s l) (p' : BitProgram.Program r s l')
    (φ : Fin l → Fin l') (tgt : Fin l') (hcode : ∀ a, p'.code (φ a) = relab φ tgt (p.code a))
    {n : ℕ} {a b : BitProgram.Cfg r s l} (h : BitProgram.Trace p n a b) :
    BitProgram.Trace p' n (mapCfg φ tgt a) (mapCfg φ tgt b) := by
  induction h with
  | refl => exact .refl _
  | cons hs _ ih => exact .cons (relab_step p p' φ tgt hcode hs) ih
end Relabel
section Transfer
variable {Q Q' : Type} [Fintype Q] [Fintype Q']
def mapOp (emb : Q → Q') (q0 : Q') : Op Q → Op Q'
  | .jump t => .jump (emb t)
  | .push k b t => .push k b (emb t)
  | .read rm k f => .read rm k (fun o => emb (f o))
  | .stop => .jump q0
theorem goes_transfer {ops : Q → Op Q} {ops' : Q' → Op Q'} (emb : Q → Q') (q0 : Q')
    (hops : ∀ q, ops' (emb q) = mapOp emb q0 (ops q)) {start : Q} {start' : Q'}
    {n : ℕ} {q : Q} {d : Mem} {u : Option Q} {e : Mem}
    (h : Goes ops start n q d u e) :
    Goes ops' start' n (emb q) d (some (u.elim q0 emb)) e := by
  let φ : Fin (Fintype.card (Q × Fin 3)) → Fin (Fintype.card (Q' × Fin 3)) := fun a =>
    addr (emb ((Fintype.equivFin (Q × Fin 3)).symm a).1) ((Fintype.equivFin (Q × Fin 3)).symm a).2
  have hφ : ∀ q i, φ (addr q i) = addr (emb q) i := by intro q i; simp [φ, addr]
  have hcode : ∀ a, (table ops' start').code (φ a) =
      relab φ (addr q0 0) ((table ops start).code a) := by
    intro a
    obtain ⟨⟨q, i⟩, rfl⟩ := (Fintype.equivFin (Q × Fin 3)).surjective a
    change (table ops' start').code (φ (addr q i)) = relab φ (addr q0 0) ((table ops start).code (addr q i))
    rw [hφ, table_code, table_code, hops]
    cases ops q with
    | jump t => simp [mapOp, instr, relab, hφ]
    | push k b t => simp only [mapOp, instr]; split_ifs <;> simp [relab, hφ]
    | read rm k f =>
      simp only [mapOp, instr]; split_ifs <;> simp [relab, hφ]
    | stop => simp [mapOp, instr, relab]
  intro r
  obtain ⟨r', m, hm, tr⟩ := h r
  refine ⟨r', m, hm, ?_⟩
  have := relab_trace _ _ φ (addr q0 0) hcode tr
  convert this using 1
  · simp [mapCfg, cfg, hφ]
  · cases u <;> simp [mapCfg, cfg, hφ]
end Transfer
theorem compile_trace_envelope' {r s l : ℕ} (p : BitProgram.Program r s l)
    (anchor : Fin s → ℤ) (bound : ℕ)
    {a b : BitProgram.Cfg r s l} {sourceSteps : ℕ}
    (tr : BitProgram.Trace p sourceSteps a b) {c : LocatedCfg (primitive p)}
    (hcfg : c.config = primitiveCfg p a)
    (hposition : ∀ i, c.position i = anchor i - ((a.stacks i).length : ℤ))
    (henvelope : ∀ i, -(bound : ℤ) - 7 ≤ c.lower i ∧ c.upper i ≤ anchor i + 7)
    (hstacks : ∀ prefixSteps intermediate, prefixSteps ≤ sourceSteps →
      BitProgram.Trace p prefixSteps a intermediate →
      ∀ i, ((intermediate.stacks i).length : ℤ) ≤ anchor i + bound) :
    ∃ time ≤ 7 * sourceSteps, ∃ d : LocatedCfg (primitive p),
      Computation.Trace (locatedStep (primitive p)) time c d ∧
      d.config = primitiveCfg p b ∧
      (∀ i, d.position i = anchor i - ((b.stacks i).length : ℤ)) ∧
      ∀ i, -(bound : ℤ) - 7 ≤ d.lower i ∧ d.upper i ≤ anchor i + 7 := by
  induction tr generalizing c with
  | refl => exact ⟨0, by omega, c, .refl c, hcfg, hposition, henvelope⟩
  | @cons sourceSteps a next final hs ht ih =>
      obtain ⟨time₁, htime₁, middle, hrun₁, hcfg₁, hshift⟩ :=
        primitive_located_step p hs hcfg
      have hposition₁ : ∀ i,
          middle.position i = anchor i - ((next.stacks i).length : ℤ) := by
        intro i
        rw [hshift i, hposition i]
        omega
      have henvelope₁ : ∀ i, -(bound : ℤ) - 7 ≤ middle.lower i ∧
          middle.upper i ≤ anchor i + 7 := by
        apply locatedTrace_envelope_of_margin hrun₁ htime₁
          (fun _ => -(bound : ℤ) - 7) (fun i => anchor i + 7) henvelope
        intro i
        have hlength := hstacks 0 a (by omega) (.refl a) i
        rw [hposition i]
        omega
      have hstacks₁ : ∀ prefixSteps intermediate, prefixSteps ≤ sourceSteps →
          BitProgram.Trace p prefixSteps next intermediate →
          ∀ i, ((intermediate.stacks i).length : ℤ) ≤ anchor i + bound := by
        intro prefixSteps intermediate hle htrace
        exact hstacks (prefixSteps + 1) intermediate (by omega) (.cons hs htrace)
      obtain ⟨time₂, htime₂, d, hrun₂, hcfg₂, hposition₂, henvelope₂⟩ :=
        ih hcfg₁ hposition₁ henvelope₁ hstacks₁
      exact ⟨time₁ + time₂, by omega, d, hrun₁.trans hrun₂,
        hcfg₂, hposition₂, henvelope₂⟩
theorem compile_space_anchor {r s l : ℕ} (p : BitProgram.Program r s l)
    {input : List Bool} {final : BitProgram.Cfg r s l} {N B : ℕ}
    (tr : BitProgram.Trace p N (BitProgram.initial p input) final)
    (hstacks : ∀ k c, k ≤ N → BitProgram.Trace p k (BitProgram.initial p input) c →
      ∀ i, (c.stacks i).length ≤ (if i = p.inputStack then input.length else 0) + B) :
    ∃ time ≤ 7 * N, ∃ d : LocatedCfg (primitive p),
      Computation.Trace (locatedStep (primitive p)) time (locatedInit (primitive p) input) d ∧
      d.config = primitiveCfg p final ∧
      ∀ k c, k ≤ time → Computation.Trace (locatedStep (primitive p)) k
          (locatedInit (primitive p) input) c →
        visitedSpace c ≤ input.length + s * (B + 15) := by
  let anchor : Fin s → ℤ := fun i => if i = p.inputStack then input.length else 0
  have hposition : ∀ i : Fin s, (locatedInit (primitive p) input).position i =
      anchor i - (((BitProgram.initial p input).stacks i).length : ℤ) := by
    intro i
    by_cases hi : i = p.inputStack <;> simp [locatedInit, anchor, hi]
  have henvelope : ∀ i : Fin s, -(B : ℤ) - 7 ≤ (locatedInit (primitive p) input).lower i ∧
      (locatedInit (primitive p) input).upper i ≤ anchor i + 7 := by
    intro i
    show -(B : ℤ) - 7 ≤ 0 ∧ (if i = p.inputStack then Int.ofNat (input.length - 1) else 0) ≤
      (if i = p.inputStack then (input.length : ℤ) else 0) + 7
    split_ifs <;> simp <;> omega
  have hst : ∀ prefixSteps intermediate, prefixSteps ≤ N →
      BitProgram.Trace p prefixSteps (BitProgram.initial p input) intermediate →
      ∀ i, ((intermediate.stacks i).length : ℤ) ≤ anchor i + B := by
    intro k c hk hc i
    have := hstacks k c hk hc i
    simp only [anchor]
    split_ifs at this ⊢ <;> omega
  obtain ⟨time, htime, d, hrun, hcfg, _, hspace⟩ :=
    compile_trace_envelope' p anchor B tr (primitive_initial p input).symm hposition henvelope hst
  refine ⟨time, htime, d, hrun, hcfg, ?_⟩
  intro k c hk hc
  apply (locatedTrace_prefix_space hrun hc hk).trans
  apply (visitedSpace_le_of_envelope d (fun _ => -(B : ℤ) - 7) (fun i => anchor i + 7) hspace).trans
  have hw : ∀ i, (anchor i + 7 - (-(B : ℤ) - 7) + 1).toNat =
      (if i = p.inputStack then input.length else 0) + (B + 15) := by
    intro i; simp only [anchor]; split_ifs <;> omega
  change (∑ i : Fin s, (anchor i + 7 - (-(B : ℤ) - 7) + 1).toNat) ≤ _
  rw [Finset.sum_congr rfl (fun i _ => hw i)]
  simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
end CutRankSched.Impl.TopAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl.TopAux
open OAI.Algorithms.SubexponentialSAT
open DetDLP.PolyTBridge Groundwork Groundwork.TM
inductive L1 where
  | a0 | a1 | a2 | a3 (b : Bool) | a4 (b : Bool)
  | b0 | b1 | b2 | b3 (b : Bool) | b4 (b : Bool)
  | dr (h : Bool) | dr2 (h : Bool) | c0 (h : Bool)
  | r0 (h : Bool) | r1 (h : Bool) | r2 (h b : Bool) | r3 (h : Bool)
  | r4 (h : Bool) | r5 (h b : Bool) | r6 (h : Bool) | r7 (h : Bool)
  deriving Fintype
inductive L3 where
  | s0 | m1 (a : Bool) | p1 (a b : Bool) | m2 (a : Bool) | p2 (a b : Bool) | fin (a : Bool) | halt
  deriving Fintype
inductive TL (N : Type) where
  | one (x : L1) | br (x : N) | three (x : L3)
  deriving Fintype
abbrev pC : Port := .hi .main
abbrev pY : Port := .lo .main
section
variable {N : Type}
def ops1 (goBr : TL N) : L1 → Op (TL N)
  | .a0 => .read true .raw fun _ => .one .a1
  | .a1 => .read true .raw fun o => if o = some true then .one .a2 else .one .b0
  | .a2 => .read true .raw fun o => .one (.a3 (o.getD false))
  | .a3 b => .push .tmp b (.one (.a4 b))
  | .a4 b => .push pC b (.one .a1)
  | .b0 => .read true .raw fun _ => .one .b1
  | .b1 => .read true .raw fun o => if o = some true then .one .b2 else .one (.c0 false)
  | .b2 => .read true .raw fun o => .one (.b3 (o.getD false))
  | .b3 b => .read true pC fun o => if o.isSome then .one (.b4 b) else .one (.dr b)
  | .b4 b => .push pY b (.one .b1)
  | .dr h => .read true .raw fun o => if o = some true then .one (.dr2 h) else .one (.c0 h)
  | .dr2 h => .read true .raw fun o => .one (.dr (h || o.getD false))
  | .c0 h => .read true .raw fun _ => .one (.r0 h)
  | .r0 h => .read true pC fun o => if o.isSome then .one (.r0 h) else .one (.r1 h)
  | .r1 h => .read true .tmp fun o => o.elim (.one (.r3 h)) fun b => .one (.r2 h b)
  | .r2 h b => .push .raw b (.one (.r1 h))
  | .r3 h => .push .raw false (.one (.r4 h))
  | .r4 h => .read true pY fun o => o.elim (.one (.r7 h)) fun b => .one (.r5 h b)
  | .r5 h b => .push .raw b (.one (.r6 h))
  | .r6 h => .push .raw true (.one (.r4 h))
  | .r7 h => .push .raw h goBr
def ops3 : L3 → Op (TL N)
  | .s0 => .read true .raw fun o => .three (.m1 (o.getD false))
  | .m1 a => .read true .raw fun o => o.elim (.three (.m2 a)) fun b => .three (.p1 a b)
  | .p1 a b => .push pY b (.three (.m1 a))
  | .m2 a => .read true pY fun o => o.elim (.three (.fin a)) fun b => .three (.p2 a b)
  | .p2 a b => .push .tmp b (.three (.m2 a))
  | .fin a => .push .raw a (.three .halt)
  | .halt => .stop
end
def M1 (x t c y : List Bool) : Mem
  | .raw => x
  | .tmp => t
  | .hi .main => c
  | .lo .main => y
  | _ => []
section M1
variable (x t c y z : List Bool)
@[simp] theorem M1_raw : M1 x t c y .raw = x := rfl
@[simp] theorem M1_tmp : M1 x t c y .tmp = t := rfl
@[simp] theorem M1_C : M1 x t c y pC = c := rfl
@[simp] theorem M1_Y : M1 x t c y pY = y := rfl
@[simp] theorem M1_upd_raw : Function.update (M1 x t c y) .raw z = M1 z t c y := by
  funext j; rcases j with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;> simp [M1]
@[simp] theorem M1_upd_tmp : Function.update (M1 x t c y) .tmp z = M1 x z c y := by
  funext j; rcases j with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;> simp [M1]
@[simp] theorem M1_upd_C : Function.update (M1 x t c y) pC z = M1 x t z y := by
  funext j; rcases j with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;> simp [M1]
@[simp] theorem M1_upd_Y : Function.update (M1 x t c y) pY z = M1 x t c z := by
  funext j; rcases j with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;> simp [M1]
theorem M1_frame : M1 x [] [] [] = DetDLP.PolyTBridge.frame x [] [] := by
  funext j; rcases j with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;> rfl
end M1
theorem efr_nil : Encoding.frame [] = [false] := rfl
theorem efr_cons (b : Bool) (w : List Bool) :
    Encoding.frame (b :: w) = true :: b :: Encoding.frame w := rfl
section Prog
variable (P : Fr)
abbrev Lab := TL (Phase (Control P))
noncomputable def opsT : Lab P → Op (Lab P)
  | .one x => ops1 (.br (.run .beginInput)) x
  | .br x => mapOp TL.br (.three .s0) (lower (program P) x)
  | .three x => ops3 x
abbrev st0 : Lab P := .one .a0
variable {P}
theorem rdT {q : Lab P} {d : Mem} {k : Port} {next : Option Bool → Lab P}
    (h : opsT P q = .read true k next) :
    Goes (opsT P) (st0 P) 3 q d (some (next (d k).head?)) (Function.update d k (d k).tail) := by
  simpa [afterRead] using go_read true k next h
theorem puT {q t : Lab P} {d : Mem} {k : Port} {b : Bool} (h : opsT P q = .push k b t) :
    Goes (opsT P) (st0 P) 2 q d (some t) (Function.update d k (b :: d k)) :=
  go_push k b h
theorem loopA (E t c rest : List Bool) :
    Goes (opsT P) (st0 P) (10 * E.length + 3) (.one .a1) (M1 (Encoding.frame E ++ rest) t c [])
      (some (.one .b0)) (M1 rest (E.reverse ++ t) (E.reverse ++ c) []) := by
  induction E generalizing t c with
  | nil =>
    have h := rdT (P := P) (q := .one .a1) (d := M1 (false :: rest) t c []) rfl
    rw [efr_nil]
    simpa using h
  | cons b E ih =>
    have h1 := rdT (P := P) (q := .one .a1) (d := M1 (true :: b :: (Encoding.frame E ++ rest)) t c []) rfl
    have h2 := rdT (P := P) (q := .one .a2) (d := M1 (b :: (Encoding.frame E ++ rest)) t c []) rfl
    have h3 := puT (P := P) (q := .one (.a3 b)) (d := M1 (Encoding.frame E ++ rest) t c []) rfl
    have h4 := puT (P := P) (q := .one (.a4 b)) (d := M1 (Encoding.frame E ++ rest) (b :: t) c []) rfl
    simp at h1 h2 h3 h4
    have h := h1.trans (h2.trans (h3.trans (h4.trans (ih (b :: t) (b :: c)))))
    rw [efr_cons]
    simpa using h.mono (m := 10 * (E.length + 1) + 3) (by omega)
def Bd (len B : ℕ) (j : Port) : ℕ := if j = .raw then len + B else B
theorem smallB {n len B : ℕ} {q : Lab P} {x t c y : List Bool} {u : Option (Lab P)} {e : Mem}
    (h : Goes (opsT P) (st0 P) n q (M1 x t c y) u e) (hn : n ≤ 3) (hx : x.length ≤ len)
    (ht : t.length + 3 ≤ B) (hc : c.length + 3 ≤ B) (hy : y.length + 3 ≤ B) :
    GoesB (opsT P) (st0 P) n q (M1 x t c y) u e (Bd len B) := by
  apply GoesB.of_goes h
  intro j
  rcases j with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;> simp [M1, Bd] <;> omega
theorem drain (len B : ℕ) (w rest t y : List Bool) (h : Bool)
    (hx : (Encoding.frame w ++ rest).length ≤ len) (ht : t.length + 3 ≤ B) (hy : y.length + 3 ≤ B) :
    GoesB (opsT P) (st0 P) (6 * w.length + 3) (.one (.dr h)) (M1 (Encoding.frame w ++ rest) t [] y)
      (some (.one (.c0 (h || w.any id)))) (M1 rest t [] y) (Bd len B) := by
  induction w generalizing h with
  | nil =>
    rw [efr_nil] at hx ⊢
    have h1 := rdT (P := P) (q := .one (.dr h)) (d := M1 (false :: rest) t [] y) rfl
    simp at h1
    simpa using smallB h1 le_rfl hx ht (by simp; omega) hy
  | cons b w ih =>
    rw [efr_cons] at hx ⊢
    simp only [List.cons_append, List.length_cons, List.length_append] at hx
    have hx' : (Encoding.frame w ++ rest).length + 2 ≤ len := by
      simp only [List.length_append]; omega
    have h1 := rdT (P := P) (q := .one (.dr h)) (d := M1 (true :: b :: (Encoding.frame w ++ rest)) t [] y) rfl
    have h2 := rdT (P := P) (q := .one (.dr2 h)) (d := M1 (b :: (Encoding.frame w ++ rest)) t [] y) rfl
    simp at h1 h2
    have g1 := smallB (len := len) h1 le_rfl (by simp; omega) ht (by simp; omega) hy
    have g2 := smallB (len := len) h2 le_rfl (by simp; omega) ht (by simp; omega) hy
    have g := g1.trans (g2.trans (ih (h || b) (by omega)))
    simpa [Bool.or_assoc] using g.mono (m := 6 * (w.length + 1) + 3) (by omega)
theorem loopB (len B : ℕ) (Lw rest t cnt y : List Bool)
    (hx : (Encoding.frame Lw ++ rest).length ≤ len) (ht : t.length + 3 ≤ B)
    (hcy : cnt.length + y.length + 3 ≤ B) :
    GoesB (opsT P) (st0 P) (11 * Lw.length + 3) (.one .b1) (M1 (Encoding.frame Lw ++ rest) t cnt y)
      (some (.one (.c0 ((Lw.drop cnt.length).any id))))
      (M1 rest t (cnt.drop Lw.length) ((Lw.take cnt.length).reverse ++ y)) (Bd len B) := by
  induction Lw generalizing cnt y with
  | nil =>
    rw [efr_nil] at hx ⊢
    have h1 := rdT (P := P) (q := .one .b1) (d := M1 (false :: rest) t cnt y) rfl
    simp at h1
    simpa using smallB h1 le_rfl hx ht (by omega) (by omega)
  | cons b w ih =>
    rw [efr_cons] at hx ⊢
    simp only [List.cons_append, List.length_cons, List.length_append] at hx
    have hx' : (Encoding.frame w ++ rest).length + 2 ≤ len := by
      simp only [List.length_append]; omega
    have h1 := rdT (P := P) (q := .one .b1) (d := M1 (true :: b :: (Encoding.frame w ++ rest)) t cnt y) rfl
    have h2 := rdT (P := P) (q := .one .b2) (d := M1 (b :: (Encoding.frame w ++ rest)) t cnt y) rfl
    simp at h1 h2
    have g1 := smallB (len := len) h1 le_rfl (by simp; omega) ht (by omega) (by omega)
    have g2 := smallB (len := len) h2 le_rfl (by simp; omega) ht (by omega) (by omega)
    cases cnt with
    | nil =>
      have h3 := rdT (P := P) (q := .one (.b3 b)) (d := M1 (Encoding.frame w ++ rest) t [] y) rfl
      simp at h3
      have g3 := smallB (len := len) h3 le_rfl (by omega) ht (by simp; omega) (by omega)
      have g := g1.trans (g2.trans (g3.trans (drain len B w rest t y b (by omega) ht (by omega))))
      simpa using g.mono (m := 11 * (w.length + 1) + 3) (by omega)
    | cons c cnt =>
      simp only [List.length_cons] at hcy
      have h3 := rdT (P := P) (q := .one (.b3 b)) (d := M1 (Encoding.frame w ++ rest) t (c :: cnt) y) rfl
      have h4 := puT (P := P) (q := .one (.b4 b)) (d := M1 (Encoding.frame w ++ rest) t cnt y) rfl
      simp at h3 h4
      have g3 := smallB (len := len) h3 le_rfl (by omega) ht (by simp; omega) (by omega)
      have g4 := smallB (len := len) h4 (by omega) (by omega) ht (by omega) (by omega)
      have g := g1.trans (g2.trans (g3.trans (g4.trans (ih cnt (b :: y) (by omega) (by simp; omega)))))
      simpa using g.mono (m := 11 * (w.length + 1) + 3) (by omega)
theorem loopR0 (h : Bool) (x t c y : List Bool) :
    Goes (opsT P) (st0 P) (3 * c.length + 3) (.one (.r0 h)) (M1 x t c y)
      (some (.one (.r1 h))) (M1 x t [] y) := by
  induction c with
  | nil =>
    have h1 := rdT (P := P) (q := .one (.r0 h)) (d := M1 x t [] y) rfl
    simpa using h1
  | cons b c ih =>
    have h1 := rdT (P := P) (q := .one (.r0 h)) (d := M1 x t (b :: c) y) rfl
    simp at h1
    simpa using (h1.trans ih).mono (m := 3 * (c.length + 1) + 3) (by omega)
theorem loopR1 (h : Bool) (x t y : List Bool) :
    Goes (opsT P) (st0 P) (5 * t.length + 3) (.one (.r1 h)) (M1 x t [] y)
      (some (.one (.r3 h))) (M1 (t.reverse ++ x) [] [] y) := by
  induction t generalizing x with
  | nil =>
    have h1 := rdT (P := P) (q := .one (.r1 h)) (d := M1 x [] [] y) rfl
    simpa using h1
  | cons b t ih =>
    have h1 := rdT (P := P) (q := .one (.r1 h)) (d := M1 x (b :: t) [] y) rfl
    have h2 := puT (P := P) (q := .one (.r2 h b)) (d := M1 x t [] y) rfl
    simp at h1 h2
    simpa using (h1.trans (h2.trans (ih (b :: x)))).mono (m := 5 * (t.length + 1) + 3) (by omega)
theorem loopR4 (h : Bool) (x y : List Bool) :
    Goes (opsT P) (st0 P) (7 * y.length + 3) (.one (.r4 h)) (M1 x [] [] y)
      (some (.one (.r7 h))) (M1 (y.reverse.flatMap (fun b => [true, b]) ++ x) [] [] []) := by
  induction y generalizing x with
  | nil =>
    have h1 := rdT (P := P) (q := .one (.r4 h)) (d := M1 x [] [] []) rfl
    simpa using h1
  | cons b y ih =>
    have h1 := rdT (P := P) (q := .one (.r4 h)) (d := M1 x [] [] (b :: y)) rfl
    have h2 := puT (P := P) (q := .one (.r5 h b)) (d := M1 x [] [] y) rfl
    have h3 := puT (P := P) (q := .one (.r6 h)) (d := M1 (b :: x) [] [] y) rfl
    simp at h1 h2 h3
    simpa using (h1.trans (h2.trans (h3.trans (ih (true :: b :: x))))).mono
      (m := 7 * (y.length + 1) + 3) (by omega)
theorem efr_flat (w : List Bool) : Encoding.frame w = w.flatMap (fun b => [true, b]) ++ [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [efr_cons, ih]; simp
theorem rebuild (h : Bool) (t c y : List Bool) :
    Goes (opsT P) (st0 P) (3 * c.length + 5 * t.length + 7 * y.length + 13) (.one (.r0 h)) (M1 [] t c y)
      (some (.br (.run .beginInput))) (M1 (h :: (Encoding.frame y.reverse ++ t.reverse)) [] [] []) := by
  have g1 := loopR0 (P := P) h [] t c y
  have g2 := loopR1 (P := P) h [] t y
  simp only [List.append_nil] at g2
  have g3 := puT (P := P) (q := .one (.r3 h)) (d := M1 t.reverse [] [] y) rfl
  simp at g3
  have g4 := loopR4 (P := P) h (false :: t.reverse) y
  have g5 := puT (P := P) (q := .one (.r7 h)) (d := M1 (y.reverse.flatMap (fun b => [true, b]) ++ false :: t.reverse) [] [] []) rfl
  simp at g5
  have g := g1.trans (g2.trans (g3.trans (g4.trans g5)))
  rw [efr_flat]
  simpa using g.mono (by omega)
theorem phase1 (E Lw : List Bool) (B : ℕ) (hB : 20 * E.length + 20 ≤ B) :
    GoesB (opsT P) (st0 P) (11 * Lw.length + 40 * E.length + 40) (.one .a0)
      (M1 (Encoding.encodeList id [E, Lw]) [] [] [])
      (some (.br (.run .beginInput))) (M1 (CutRankSched.Impl.compact E Lw) [] [] [])
      (Bd (Encoding.encodeList id [E, Lw]).length B) := by
  set len := (Encoding.encodeList id [E, Lw]).length with hlen
  have hin : Encoding.encodeList id [E, Lw] =
      true :: (Encoding.frame E ++ true :: (Encoding.frame Lw ++ [false])) := rfl
  have hfl : ∀ w : List Bool, (Encoding.frame w).length = 2 * w.length + 1 := by
    intro w; rw [efr_flat]; simp; induction w <;> simp_all; omega
  have hl : len = 2 * E.length + 2 * Lw.length + 5 := by
    rw [hlen, hin]; simp [hfl]; omega
  have s1 := rdT (P := P) (q := .one .a0) (d := M1 (Encoding.encodeList id [E, Lw]) [] [] []) rfl
  rw [hin] at s1; simp at s1
  have s2 := loopA (P := P) E [] [] (true :: (Encoding.frame Lw ++ [false]))
  have s3 := rdT (P := P) (q := .one .b0) (d := M1 (true :: (Encoding.frame Lw ++ [false]))
    E.reverse E.reverse []) rfl
  simp at s2 s3
  have seg1 := GoesB.of_goes (Bd := Bd len B) (s1.trans (s2.trans s3)) (by
    intro j
    rcases j with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;> simp [M1, Bd, hin, hfl] <;> omega)
  have seg2 := loopB (P := P) len B Lw [false] E.reverse E.reverse [] (by simp [hfl]; omega)
    (by simp; omega) (by simp; omega)
  simp only [List.length_reverse, List.append_nil] at seg2
  have s4 := rdT (P := P) (q := .one (.c0 ((Lw.drop E.length).any id)))
    (d := M1 [false] E.reverse (E.reverse.drop Lw.length) (Lw.take E.length).reverse) rfl
  simp at s4
  have s5 := rebuild (P := P) ((Lw.drop E.length).any id) E.reverse (E.reverse.drop Lw.length)
    (Lw.take E.length).reverse
  have s45 := s4.trans s5
  have hC : (E.reverse.drop Lw.length).length ≤ E.length := by simp
  have hY : ((Lw.take E.length).reverse).length ≤ E.length := by simp
  have seg3 := GoesB.of_goes (Bd := Bd len B) s45 (by
    intro j
    rcases j with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;> simp [M1, Bd] <;> omega)
  have g := seg1.trans (seg2.trans seg3)
  have hc : (Lw.drop E.length).any id :: (Encoding.frame (Lw.take E.length) ++ E) =
      CutRankSched.Impl.compact E Lw := rfl
  simp only [List.reverse_reverse, hc] at g
  exact g.mono (by simp at hC hY ⊢; omega)
theorem loopM1 (a : Bool) (w x t : List Bool) :
    Goes (opsT P) (st0 P) (5 * w.length + 3) (.three (.m1 a)) (M1 w t [] x)
      (some (.three (.m2 a))) (M1 [] t [] (w.reverse ++ x)) := by
  induction w generalizing x with
  | nil =>
    have h1 := rdT (P := P) (q := .three (.m1 a)) (d := M1 [] t [] x) rfl
    simpa using h1
  | cons b w ih =>
    have h1 := rdT (P := P) (q := .three (.m1 a)) (d := M1 (b :: w) t [] x) rfl
    have h2 := puT (P := P) (q := .three (.p1 a b)) (d := M1 w t [] x) rfl
    simp at h1 h2
    simpa using (h1.trans (h2.trans (ih (b :: x)))).mono (m := 5 * (w.length + 1) + 3) (by omega)
theorem loopM2 (a : Bool) (w t : List Bool) :
    Goes (opsT P) (st0 P) (5 * w.length + 3) (.three (.m2 a)) (M1 [] t [] w)
      (some (.three (.fin a))) (M1 [] (w.reverse ++ t) [] []) := by
  induction w generalizing t with
  | nil =>
    have h1 := rdT (P := P) (q := .three (.m2 a)) (d := M1 [] t [] []) rfl
    simpa using h1
  | cons b w ih =>
    have h1 := rdT (P := P) (q := .three (.m2 a)) (d := M1 [] t [] (b :: w)) rfl
    have h2 := puT (P := P) (q := .three (.p2 a b)) (d := M1 [] t [] w) rfl
    simp at h1 h2
    simpa using (h1.trans (h2.trans (ih (b :: t)))).mono (m := 5 * (w.length + 1) + 3) (by omega)
theorem phase3 (res : List Bool) :
    Goes (opsT P) (st0 P) (10 * res.length + 20) (.three .s0) (M1 res [] [] []) none
      (M1 [res.head?.getD false] res.tail [] []) := by
  have h1 := rdT (P := P) (q := .three .s0) (d := M1 res [] [] []) rfl
  simp at h1
  have h2 := loopM1 (P := P) (res.head?.getD false) res.tail [] []
  have h3 := loopM2 (P := P) (res.head?.getD false) res.tail.reverse []
  have h4 := puT (P := P) (q := .three (.fin (res.head?.getD false)))
    (d := M1 [] (res.tail.reverse.reverse ++ []) [] []) rfl
  have h5 := go_stop (ops := opsT P) (start := st0 P) (q := .three .halt)
    (d := Function.update (M1 [] (res.tail.reverse.reverse ++ []) [] []) .raw
      [res.head?.getD false]) rfl
  simp at h2 h3 h4 h5
  have g := h1.trans (h2.trans (h3.trans (h4.trans h5)))
  simpa using g.mono (by simp; omega)
end Prog
end CutRankSched.Impl.TopAux
end

section
set_option autoImplicit false
namespace CutRankSched.Impl
open Groundwork Groundwork.TM
open OAI.Algorithms.SubexponentialSAT OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
namespace TopAux
open DetDLP.PolyTBridge OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.GuardedCompiler
theorem compact_length_le (E Lw : List Bool) : (compact E Lw).length ≤ 3 * E.length + 2 := by
  have hfl : ∀ w : List Bool, (Encoding.frame w).length = 2 * w.length + 1 := by
    intro w; rw [efr_flat]; simp; induction w <;> simp_all; omega
  simp [compact, hfl]; omega
theorem input_length (E Lw : List Bool) :
    (Encoding.encodeList id [E, Lw]).length = 2 * E.length + 2 * Lw.length + 5 := by
  have hfl : ∀ w : List Bool, (Encoding.frame w).length = 2 * w.length + 1 := by
    intro w; rw [efr_flat]; simp; induction w <;> simp_all; omega
  have hin : Encoding.encodeList id [E, Lw] =
      true :: (Encoding.frame E ++ true :: (Encoding.frame Lw ++ [false])) := rfl
  rw [hin]; simp [hfl]; omega
theorem initial_eq (P : Fr) (w : List Bool) :
    BitProgram.initial (table (opsT P) (st0 P)) w =
      cfg (some (st0 P)) (fun _ => false) (M1 w [] [] []) := by
  refine congrArg (BitProgram.Cfg.mk _ _) ?_
  funext j
  obtain ⟨i, rfl⟩ := port.surjective j
  rcases i with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;> simp [table, physical, M1]
end TopAux
open DetDLP.PolyTBridge OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.GuardedCompiler TopAux in
theorem top_machine (P : Fr) :
    ∃ (M : PrimitiveMachine) (out : Fin M.tapeCount) (c : ℕ),
      ∀ (E Lw res : List Bool) (T : ℕ),
        P.Within (st (wd (compact E Lw)) [] [] []) T (st (wd res) [] [] []) →
        ∃ (time : ℕ) (final : LocatedCfg M),
          Trace (locatedStep M) time (locatedInit M (Encoding.encodeList id [E, Lw])) final ∧
          final.config.state = Sum.inl (res.head?.getD false) ∧
          final.config.tapes out = Turing.Tape.mk₁ (res.tail.map some) ∧
          time ≤ c * ((Encoding.encodeList id [E, Lw]).length + T + res.length + 1) ∧
          ∀ (k : ℕ) (c' : LocatedCfg M), k ≤ time →
            Trace (locatedStep M) k (locatedInit M (Encoding.encodeList id [E, Lw])) c' →
            visitedSpace c' ≤ (Encoding.encodeList id [E, Lw]).length +
              c * (E.length + T + res.length + 1) := by
  let p := table (opsT P) (st0 P)
  let s := Fintype.card Port
  let ov := overhead P
  refine ⟨primitive p, port .tmp, (s + 10) * (400 + ov), ?_⟩
  intro E Lw res T hW
  obtain ⟨n, hn, hrun⟩ := hW
  set w := compact E Lw with hw
  set input := Encoding.encodeList id [E, Lw] with hinput
  set ln := input.length with hlen
  have hlen' : ln = 2 * E.length + 2 * Lw.length + 5 := input_length E Lw
  have hcw : w.length ≤ 3 * E.length + 2 := compact_length_le E Lw
  have ha := prepass P w
  have hb : Travels P (overhead P * n) (atLabel P (some P.entry) none) (frame [] [] (wd w))
      (some .scanMain) (frame [] [] (wd res)) := simulate_run P hrun
  have hc := postpass P res
  have habc := ha.trans (hb.trans hc)
  have htr := goes_transfer (ops := lower (program P)) (ops' := opsT P) TL.br (.three .s0)
    (fun _ => rfl) (start' := st0 P) habc
  simp only [Option.map_none, Option.elim_none] at htr
  have h3 := phase3 (P := P) res
  rw [M1_frame] at h3
  have h23 := htr.trans h3
  have hres : len res = 3 * res.length + 2 := len_listBool res
  set N23 := 20 * w.length + 14 + (ov * n + (13 * len res + 10)) + (10 * res.length + 20) with hN23
  have hN23 : N23 ≤ 60 * E.length + 54 + ov * T + 49 * res.length + 56 := by
    have : ov * n ≤ ov * T := Nat.mul_le_mul_left _ hn
    rw [hN23, hres]; omega
  set B := 20 * E.length + 20 + (60 * E.length + 54 + ov * T + 49 * res.length + 56) with hB
  have g23 := GoesB.of_goes (Bd := Bd ln B) h23 (by
    intro j
    rcases j with _ | _ | k | k <;> (try rcases k with _ | _ | _ | _) <;>
      simp [Bd, DetDLP.PolyTBridge.pack, Groundwork.TM.st] <;> omega)
  have g1 := phase1 (P := P) E Lw B (by omega)
  rw [M1_frame (compact E Lw)] at g1
  have g := g1.trans g23
  obtain ⟨r', m, hm, tr, hbd⟩ := g (fun _ => false)
  rw [← initial_eq P input] at tr hbd
  obtain ⟨time, htime, d, hrund, hcfg, hspace⟩ := compile_space_anchor p (N := m) (B := B) tr (by
    intro k c hk hc i
    obtain ⟨j, rfl⟩ := port.surjective i
    have := hbd k c hk hc j
    have hip : p.inputStack = port .raw := rfl
    rw [hip]
    by_cases hj : j = .raw
    · subst hj; simp [Bd] at this ⊢; omega
    · have : port j ≠ port .raw := fun h => hj (port.injective h)
      simp [Bd, hj] at *; omega)
  refine ⟨time, d, hrund, ?_, ?_, ?_, ?_⟩
  · rw [hcfg, primitive_halted p _ rfl]
    simp [p, table, cfg, physical, M1]
  · change (d.config).tapes (port .tmp) = _
    rw [hcfg, primitive_tape]
    simp [cfg, physical, M1]
  · have : time ≤ 7 * (11 * Lw.length + 40 * E.length + 40 + N23) := by omega
    have hX : 7 * (11 * Lw.length + 40 * E.length + 40 + N23) ≤ (s + 10) * (400 + ov) * (ln + T + res.length + 1) := by
      have h1 : 7 * (11 * Lw.length + 40 * E.length + 40 + N23) ≤ 7 * ((400 + ov) * (ln + T + res.length + 1)) := by
        have : ov * T ≤ ov * (ln + T + res.length + 1) := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      have h2 : 7 * ((400 + ov) * (ln + T + res.length + 1)) ≤ (s + 10) * ((400 + ov) * (ln + T + res.length + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [mul_assoc]; omega
    omega
  · intro k c' hk hc'
    have := hspace k c' hk hc'
    rw [← hlen] at this
    have hX : s * (B + 15) ≤ (s + 10) * (400 + ov) * (E.length + T + res.length + 1) := by
      have h1 : B + 15 ≤ (400 + ov) * (E.length + T + res.length + 1) := by
        have : ov * T ≤ ov * (E.length + T + res.length + 1) := Nat.mul_le_mul_left _ (by omega)
        nlinarith
      calc s * (B + 15) ≤ s * ((400 + ov) * (E.length + T + res.length + 1)) := Nat.mul_le_mul_left _ h1
        _ ≤ (s + 10) * ((400 + ov) * (E.length + T + res.length + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    exact this.trans (Nat.add_le_add_left hX _)
end CutRankSched.Impl
end
open Groundwork Groundwork.TM
open OAI.Algorithms.SubexponentialSAT OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace
open CutRankSched.Impl
theorem solution (P : Fr) :
    ∃ (M : PrimitiveMachine) (out : Fin M.tapeCount) (c : ℕ),
      ∀ (E Lw res : List Bool) (T : ℕ),
        P.Within (st (wd (compact E Lw)) [] [] []) T (st (wd res) [] [] []) →
        ∃ (time : ℕ) (final : LocatedCfg M),
          Trace (locatedStep M) time (locatedInit M (Encoding.encodeList id [E, Lw])) final ∧
          final.config.state = Sum.inl (res.head?.getD false) ∧
          final.config.tapes out = Turing.Tape.mk₁ (res.tail.map some) ∧
          time ≤ c * ((Encoding.encodeList id [E, Lw]).length + T + res.length + 1) ∧
          ∀ (k : ℕ) (c' : LocatedCfg M), k ≤ time →
            Trace (locatedStep M) k (locatedInit M (Encoding.encodeList id [E, Lw])) c' →
            visitedSpace c' ≤ (Encoding.encodeList id [E, Lw]).length +
              c * (E.length + T + res.length + 1) :=
  CutRankSched.Impl.top_machine P

