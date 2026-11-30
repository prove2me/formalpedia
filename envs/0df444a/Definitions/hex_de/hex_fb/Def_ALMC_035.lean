-- Prove2me | Definitions.hex_de.hex_fb.Def_ALMC_035
-- name    : ALMC_035
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:31:11.715315+00:00
-- url     : https://prove2.me/theorems/defbaf19-cb26-4243-bdef-2206d4bb0694
-- title:
--   Almost-linear modular composition library, part 035
-- statement:
--   Part `ALMC_035` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.M.AL2OfFlat` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_015`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_6f.hex_18.Def_ALMC_015

section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC FT
def isGS : RingGate → Bool
  | .sub u _ => if u = .integer 0 then false else true
  | _ => false
def gsubs (F : Circuit) : ℕ := (F.gates.filter isGS).length
theorem gateC_lins' {a M : ℕ} (g : RingGate) :
    (gateC a M g).additions + (gateC a M g).negations =
      (if RingGate.isMul g then 0 else 1) + (if isGS g then 1 else 0) := by
  have h1 := @opC_lins a M
  cases g with
  | add u v =>
    simp only [gateC, pairC, DivisionFree.Circuit.additions, DivisionFree.Circuit.negations,
      RingGate.isMul, isGS]
    have := h1 u; have := h1 v; simp; omega
  | mul u v =>
    simp only [gateC, pairC, DivisionFree.Circuit.additions, DivisionFree.Circuit.negations,
      RingGate.isMul, isGS]
    have := h1 u; have := h1 v; simp; omega
  | sub u v =>
    by_cases hu : u = .integer 0
    · simp only [gateC, hu, if_true, DivisionFree.Circuit.additions,
        DivisionFree.Circuit.negations, RingGate.isMul, isGS]
      have := h1 v; simp; omega
    · simp only [gateC, hu, if_false, DivisionFree.Circuit.additions,
        DivisionFree.Circuit.negations, RingGate.isMul, isGS]
      have := h1 u; have := h1 v; simp; omega
theorem chainC_lins' {a M : ℕ} (gs : List RingGate) (k : ℕ) (hk : a + k ≤ M) :
    (chainC a M gs k).additions + (chainC a M gs k).negations =
      ∑ i ∈ Finset.range k, ((if RingGate.isMul (gs.getD i ofDflt) then 0 else 1) +
        (if isGS (gs.getD i ofDflt) then 1 else 0)) := by
  induction k with
  | zero => simp [chainC, initC_lins]
  | succ k ih =>
    simp only [chainC, DivisionFree.Circuit.additions, DivisionFree.Circuit.negations]
    have h1 := ih (by omega)
    have h2 := stepC_lins (a := a) (M := M) k (gs.getD k ofDflt) (by omega)
    have h3 := gateC_lins' (a := a) (M := M) (gs.getD k ofDflt)
    rw [Finset.sum_range_succ]; omega
theorem count_gs_sum (gs : List RingGate) (dflt : RingGate) :
    (gs.filter isGS).length =
      ∑ i ∈ Finset.range gs.length, if isGS (gs.getD i dflt) then 1 else 0 := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.filter_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ← ih]
    cases isGS g <;> simp
theorem ofFlat'_muls (F : Circuit) (a b : ℕ) :
    (ofFlat' F a b).multiplications = muls F := by
  simp only [ofFlat', DivisionFree.Circuit.multiplications]
  rw [chainC_muls _ _ (le_refl _), outC_muls, Nat.add_zero, muls]
  exact (count_mul_sum F.gates ofDflt).symm
theorem ofFlat'_cost (F : Circuit) (a b : ℕ) :
    (ofFlat' F a b).cost = F.cost + gsubs F := by
  have h1 := chainC_lins' (a := a) (M := a + F.gates.length) F.gates F.gates.length (le_refl _)
  have h2 := outC_lins (a := a) (M := a + F.gates.length) F.outputs b
  rw [Finset.sum_add_distrib, ← count_lin_sum, ← count_gs_sum] at h1
  have h3 := ofFlat'_muls F a b
  have h5 := cost_eq_muls_add_lins F
  unfold lins at h5
  unfold gsubs
  show (ofFlat' F a b).additions + (ofFlat' F a b).negations + (ofFlat' F a b).multiplications = _
  rw [h3]
  simp only [ofFlat', DivisionFree.Circuit.additions, DivisionFree.Circuit.negations]
  omega
theorem gs_le_lins (l : List RingGate) :
    (l.filter isGS).length ≤ (l.filter (fun g => !RingGate.isMul g)).length := by
  rw [count_gs_sum l ofDflt, count_lin_sum l ofDflt]
  apply Finset.sum_le_sum
  intro i _
  cases l.getD i ofDflt with
  | add u v => simp [isGS, RingGate.isMul]
  | mul u v => simp [isGS, RingGate.isMul]
  | sub u v => simp only [isGS, RingGate.isMul]; split_ifs <;> simp_all
def GI (P : List RingGate) (s : St) : Prop := ∃ rest, s.gs = P ++ rest ∧ ∀ g ∈ rest, isGS g = false
theorem GI_snoc {P : List RingGate} {s s' : St} {g : RingGate} (h : GI P s)
    (hs : s'.gs = s.gs ++ [g]) (hg : isGS g = false) : GI P s' := by
  obtain ⟨rest, h1, h2⟩ := h
  refine ⟨rest ++ [g], by rw [hs, h1, List.append_assoc], ?_⟩
  intro g' hg'
  rw [List.mem_append, List.mem_singleton] at hg'
  rcases hg' with h' | h'
  · exact h2 g' h'
  · subst h'; exact hg
theorem GI_contrib {P : List RingGate} {s : St} (h : GI P s) (p : ℕ) (w c : Wire) :
    GI P (contrib p w c s) := by
  cases w with
  | gate j => exact GI_snoc h rfl rfl
  | input j =>
    by_cases hp : p ≤ j
    · exact GI_snoc (g := .add (s.ax.getD (j - p) z0) c) h (by simp [contrib, hp]) rfl
    · simpa [contrib, hp] using h
  | integer z => exact h
theorem GI_gstep {P : List RingGate} {s : St} (h : GI P s) (p i : ℕ) (g : RingGate) :
    GI P (gstep p i g s) := by
  cases g with
  | add u v => exact GI_contrib (GI_contrib h _ _ _) _ _ _
  | sub u v =>
    exact GI_contrib (GI_contrib (GI_snoc h rfl (by simp [isGS, z0])) _ _ _) _ _ _
  | mul u v =>
    exact GI_contrib (GI_contrib (GI_snoc (GI_snoc h rfl rfl) rfl rfl) _ _ _) _ _ _
theorem flatT_gsubs (F : Circuit) (p n : ℕ) : gsubs (flatT F p n) ≤ lins F := by
  have h0 : GI (FT.prep p F) (tStart F p n) := ⟨[], by simp [tStart], fun g hg => by simp at hg⟩
  have h1 : ∀ k s, GI (FT.prep p F) s → GI (FT.prep p F) (outPhase p F.outputs k s) := by
    intro k; induction k with
    | zero => intro s h; exact h
    | succ k ih => intro s h; exact GI_contrib (ih s h) _ _ _
  have h2 : ∀ k s, GI (FT.prep p F) s → GI (FT.prep p F) (gatePhase p F.gates k s) := by
    intro k; induction k with
    | zero => intro s h; exact h
    | succ k ih => intro s h; exact ih _ (GI_gstep h _ _ _)
  obtain ⟨rest, hr, hn⟩ := h2 F.gates.length _ (h1 F.outputs.length _ h0)
  have hrest : rest.filter isGS = [] :=
    List.filter_eq_nil_iff.mpr (fun g hg => by simp [hn g hg])
  have hc : ((FT.prep p F).filter (fun g => !RingGate.isMul g)).length = lins F :=
    (tStart_count F p n).2
  have e : gsubs (flatT F p n) = ((FT.prep p F ++ rest).filter isGS).length := by
    show ((tFinal F p n).gs.filter isGS).length = _
    unfold tFinal; rw [hr]
  rw [e, List.filter_append, List.length_append, hrest, List.length_nil, Nat.add_zero, ← hc]
  exact gs_le_lins _
theorem flatT_cost_gs (F : Circuit) (p n m : ℕ) (hm : F.outputs.length = m) :
    (flatT F p n).cost + gsubs (flatT F p n) ≤ 7 * F.cost + m := by
  have hg := flatT_gsubs F p n
  have hmul : muls (flatT F p n) = 3 * muls F := flatT'_muls F p n
  have h1 : lins (flatT F p n) = cL (tFinal F p n) := rfl
  have h2 := (gatePhase_count p F.gates F.gates.length
    (outPhase p F.outputs F.outputs.length (tStart F p n))).2
  have h3 := (outPhase_count p F.outputs F.outputs.length (tStart F p n)).2
  have h4 := (tStart_count F p n).2
  have h5 := cost_eq_muls_add_lins F
  have h6 : F.cost = F.gates.length := rfl
  have h7 := cost_eq_muls_add_lins (flatT F p n)
  unfold tFinal at h1
  omega
theorem ofFlat_flatT_cost (F : Circuit) (p n m a b : ℕ) (hm : F.outputs.length = m) :
    (ofFlat' (flatT F p n) a b).cost ≤ 7 * F.cost + m := by
  rw [ofFlat'_cost]; exact flatT_cost_gs F p n m hm
theorem ofFlat_flatT_muls (F : Circuit) (p n a b : ℕ) :
    (ofFlat' (flatT F p n) a b).multiplications = 3 * muls F := by
  rw [ofFlat'_muls]; exact flatT'_muls F p n
theorem ofFlat'_eval_list {F : Circuit} {a b : ℕ} (hF : Valid F a) (hb : F.outputs.length = b)
    {R : Type} [CommRing R] (x : Fin a → R) :
    List.ofFn (fun o => (ofFlat' F a b).eval x o) = leval F (List.ofFn x) := by
  have hgs : ∀ i (h : i < F.gates.length), F.gates[i].valid a i := fun i h => hF.1 ⟨i, h⟩
  unfold leval
  symm
  apply List.ext_getElem
  · simp [hb]
  · intro o h1 h2
    simp only [List.getElem_map, List.getElem_ofFn, ofFlat', DivisionFree.Circuit.eval_comp,
      outC, DivisionFree.Circuit.eval_wire, DivisionFree.Circuit.eval_bundle]
    rw [chainC_eval x F.gates hgs (le_refl _) _ (le_refl _)]
    have ho : o < F.outputs.length := by simpa using h1
    rw [opC_eval _ _ (le_refl _)
        (by rw [List.getD_eq_getElem _ _ ho]; exact hF.2 _ (List.getElem_mem ho)),
      List.getD_eq_getElem _ _ ho]
theorem ofFn_dot {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R) :
    FT.dot (List.ofFn u) (List.ofFn v) = ∑ i, u i * v i := by
  rw [dot_eq_sum _ _ (by simp), List.length_ofFn, Finset.sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
  simp
def mOpC (a M : ℕ) : Wire → List Instr
  | .input i => if i < M then [.wire [i]] else [.const 0 1]
  | .integer z => [.const z 1]
  | .gate j => if a + j < M then [.wire [a + j]] else [.const 0 1]
theorem rep_wire1 {I : Type} {c : ℕ} (eI : I ≃ Fin c) (i0 : I) (t : ℕ) (ht : (eI i0).val = t) :
    PRep [.wire [t]] (DivisionFree.Circuit.wire (fun _ : PUnit => i0)) eI eUnit :=
  PRep.wire _ eI eUnit [t] (by rw [List.ofFn_succ, List.ofFn_zero]; simp [ht])
theorem mOpC_rep (a M : ℕ) (w : Wire) :
    PRep (mOpC a M w) (opC a M w) (en (Fin M)) eUnit := by
  cases w with
  | input i =>
    simp only [mOpC, opC]
    split_ifs with h
    · exact rep_wire1 _ _ _ rfl
    · exact PRep.zero _ _
  | integer z => exact PRep.integer z _ _
  | gate j =>
    simp only [mOpC, opC]
    split_ifs with h
    · exact rep_wire1 _ _ _ rfl
    · exact PRep.zero _ _
def mPairC (a M : ℕ) (u v : Wire) : List Instr :=
  pcomp (ppair (mOpC a M u) (mOpC a M v)) [.wire [0, 1]]
theorem mPairC_rep (a M : ℕ) (u v : Wire) :
    PRep (mPairC a M u v) (pairC a M u v) (en (Fin M)) eBool := by
  unfold mPairC pairC
  refine rep_comp (rep_pair (mOpC_rep a M u) (mOpC_rep a M v)) ?_
  refine rep_wire' _ _ _ _ rfl ?_
  intro o; cases o <;> rfl
def mGateC (a M : ℕ) : RingGate → List Instr
  | .add u v => pcomp (mPairC a M u v) [.add]
  | .mul u v => pcomp (mPairC a M u v) [.mul]
  | .sub u v =>
    if u = .integer 0 then pcomp (mOpC a M v) [.neg]
    else pcomp (ppair (mOpC a M u) (pcomp (mOpC a M v) [.neg])) (pcomp [.wire [0, 1]] [.add])
theorem mGateC_rep (a M : ℕ) (g : RingGate) :
    PRep (mGateC a M g) (gateC a M g) (en (Fin M)) eUnit := by
  cases g with
  | add u v => simp only [mGateC, gateC]; exact rep_comp (mPairC_rep a M u v) PRep.add
  | mul u v => simp only [mGateC, gateC]; exact rep_comp (mPairC_rep a M u v) PRep.mul
  | sub u v =>
    simp only [mGateC, gateC]
    split_ifs with hu
    · exact rep_comp (mOpC_rep a M v) PRep.neg
    · refine rep_comp (rep_pair (mOpC_rep a M u) (rep_comp (mOpC_rep a M v) PRep.neg))
        (rep_comp ?_ PRep.add)
      refine rep_wire' _ _ _ _ rfl ?_
      intro o; cases o <;> rfl
def mStepC (a M k : ℕ) (g : RingGate) : List Instr :=
  pcomp (pbundle ((List.range M).map fun i => if i = a + k then mGateC a M g else [.wire [i]]))
    [.wire (List.range M)]
theorem mStepC_rep (a M k : ℕ) (g : RingGate) :
    PRep (mStepC a M k g) (stepC a M k g) (en (Fin M)) (en (Fin M)) := by
  unfold mStepC stepC
  refine rep_comp (rep_bundle_fin (eO := eUnit) _ _ rfl (fun j => ?_)) ?_
  · show PRep (if _ then _ else _) _ _ _
    by_cases hj : (j : ℕ) = a + k
    · rw [if_pos hj, if_pos hj]; exact mGateC_rep a M g
    · rw [if_neg hj, if_neg hj]; exact rep_wire1 _ _ _ rfl
  · exact rep_wire_range _ _ _ _ rfl (fun o => by simp)
def mInitC (a M : ℕ) : List Instr :=
  pcomp (pbundle ((List.range M).map fun i => if i < a then [.wire [i]] else [.const 0 1]))
    [.wire (List.range M)]
theorem mInitC_rep (a M : ℕ) : PRep (mInitC a M) (initC a M) (en (Fin a)) (en (Fin M)) := by
  unfold mInitC initC
  refine rep_comp (rep_bundle_fin (eO := eUnit) _ _ rfl (fun j => ?_)) ?_
  · show PRep (if _ then _ else _) _ _ _
    by_cases hj : (j : ℕ) < a
    · rw [if_pos hj, dif_pos hj]; exact rep_wire1 _ _ _ rfl
    · rw [if_neg hj, dif_neg hj]; exact PRep.zero _ _
  · exact rep_wire_range _ _ _ _ rfl (fun o => by simp)
def mChainC (a M : ℕ) (gs : List RingGate) : ℕ → List Instr
  | 0 => mInitC a M
  | k + 1 => pcomp (mChainC a M gs k) (mStepC a M k (gs.getD k ofDflt))
theorem mChainC_rep (a M : ℕ) (gs : List RingGate) (k : ℕ) :
    PRep (mChainC a M gs k) (chainC a M gs k) (en (Fin a)) (en (Fin M)) := by
  induction k with
  | zero => exact mInitC_rep a M
  | succ k ih => exact rep_comp ih (mStepC_rep a M k _)
def mOutC (a M : ℕ) (outs : List Wire) (b : ℕ) : List Instr :=
  pcomp (pbundle ((List.range b).map fun o => mOpC a M (outs.getD o (.integer 0))))
    [.wire (List.range b)]
theorem mOutC_rep (a M : ℕ) (outs : List Wire) (b : ℕ) :
    PRep (mOutC a M outs b) (outC a M outs b) (en (Fin M)) (en (Fin b)) := by
  unfold mOutC outC
  refine rep_comp (rep_bundle_fin (eO := eUnit) _ _ rfl (fun j => ?_)) ?_
  · exact mOpC_rep a M _
  · exact rep_wire_range _ _ _ _ rfl (fun o => by simp)
def mOfFlat (F : Circuit) (a b : ℕ) : List Instr :=
  pcomp (mChainC a (a + F.gates.length) F.gates F.gates.length)
    (mOutC a (a + F.gates.length) F.outputs b)
theorem mOfFlat_rep (F : Circuit) (a b : ℕ) :
    PRep (mOfFlat F a b) (ofFlat' F a b) (en (Fin a)) (en (Fin b)) := by
  unfold mOfFlat ofFlat'
  exact rep_comp (mChainC_rep _ _ _ _) (mOutC_rep _ _ _ _)
end AlmostLinearModComp.Composition.M
end


