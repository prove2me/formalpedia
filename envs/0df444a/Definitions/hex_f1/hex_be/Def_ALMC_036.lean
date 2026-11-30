-- Prove2me | Definitions.hex_f1.hex_be.Def_ALMC_036
-- name    : ALMC_036
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:12:55.453486+00:00
-- url     : https://prove2.me/theorems/f1bec392-4839-5b38-8042-07ef5a5a7179
-- title:
--   Almost-linear modular composition library, part 036
-- statement:
--   Part `ALMC_036` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.M.AL2Univ`, `Solutions.M.AL2Tellegen`, `Solutions.AL.BasisCoordinateTranspose`, `Solutions.AL.BasisTransposeBlock`, `Solutions.AL.BasisEvaluationCost`, `Solutions.AL.BasisPrefixTranspose`, `Solutions.AL.BasisMomentBlockCircuit`, `Solutions.AL.BasisMomentArrayCircuit`, `Solutions.AL.BasisPreparationCircuit`, `Solutions.AL.TwoPassCircuit`, `Solutions.M.AL2Prep`, `Solutions.AL.DyadicCompositionCircuit`, `Solutions.AL.BasisPreparationCost`, `Solutions.AL.ModularCompositionCircuit`, `Solutions.AL.ModularCompositionUniversality`, `Solutions.AL.OptimizedCompositionCircuit`, `Solutions.M.AL3Top`, `Solutions.AL.OptimizedClosedBudget` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_034`, `Definitions.Def_ALMC_035`, `Definitions.Def_ALMC_037`, `Definitions.Def_ALMC_038`, `Definitions.Def_ALMC_039`, `Definitions.Def_ALMC_040`, `Definitions.Def_ALMC_041`, `Definitions.Def_ALMC_042`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Ring.ULift
import Definitions.hex_b6.hex_ff.Def_ALMC_034
import Definitions.hex_de.hex_fb.Def_ALMC_035
import Definitions.hex_34.hex_b2.Def_ALMC_037
import Definitions.hex_48.hex_e8.Def_ALMC_038
import Definitions.hex_34.hex_f4.Def_ALMC_039
import Definitions.hex_68.hex_7b.Def_ALMC_040
import Definitions.hex_de.hex_45.Def_ALMC_041
import Definitions.hex_f1.hex_56.Def_ALMC_042

section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
theorem fastFullMultiplier_circuit_univ (n : ℕ) :
    (fastFullMultiplier.{u} n).circuit = (fastFullMultiplier.{0} n).circuit := by
  unfold fastFullMultiplier
  by_cases hn : 1 ≤ n
  · simp only [dif_pos hn]; rfl
  · simp only [dif_neg hn]; rfl
theorem fastMultiplier_circuit_univ (n : ℕ) :
    (fastMultiplier.{u} n).circuit = (fastMultiplier.{0} n).circuit := by
  unfold fastMultiplier FullMultiplier.truncate
  simp only [fastFullMultiplier_circuit_univ.{u}]
theorem truncatedLiftAux_univ {I O : Type} (q : ℕ) (C : DivisionFree.Circuit I O)
    (fO : Fintype O) :
    truncatedLiftAux.{u} q fO C = truncatedLiftAux.{0} q fO C := by
  classical
  induction C with
  | wire s => rfl
  | zero => rfl
  | integer z => rfl
  | add => rfl
  | neg => rfl
  | mul =>
    simp only [truncatedLiftAux, Circuit.truncatedLiftMul, fastMultiplier_circuit_univ.{u}]
  | comp first second ihf ihs =>
    simp only [truncatedLiftAux, ihf, ihs]
  | pair left right ihl ihr =>
    simp only [truncatedLiftAux, ihl, ihr]
  | @bundle I J O inst branches ih =>
    by_cases hj : Nonempty J
    · simp only [truncatedLiftAux, dif_pos hj, ih]
    · simp only [truncatedLiftAux, dif_neg hj]
theorem truncatedLift_univ {I O : Type} [Fintype O] (q : ℕ) (C : DivisionFree.Circuit I O) :
    truncatedLift.{u} q C = truncatedLift.{0} q C :=
  truncatedLiftAux_univ q C _
theorem hankelSolveCircuit_univ (n : ℕ) :
    hankelSolveCircuit.{u} n = hankelSolveCircuit.{0} n := by
  unfold hankelSolveCircuit
  rw [fastMultiplier_circuit_univ.{u}]
theorem henselBase_univ {P : Type} (n : ℕ) (s : Fin n → P) :
    henselBase.{u} n s = henselBase.{0} n s := by
  unfold henselBase
  rw [hankelSolveCircuit_univ.{u}]
theorem momentProductCircuit_univ (R : Type u) [CommRing R]
    {Γ Β : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β] (W : ℕ)
    (f : Γ → Fin W) (g : Β → Fin W) :
    momentProductCircuit R W f g = momentProductCircuit ℤ W f g := by
  unfold momentProductCircuit
  rw [fastFullMultiplier_circuit_univ.{u}]
theorem momentLiftCircuit_univ (R : Type u) [CommRing R]
    {Γ Β Α : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Β] [DecidableEq Β] [Fintype Α]
    (q W : ℕ) (f : Γ → Fin W) (g : Β → Fin W) (select : Α → Fin (2*W)) :
    momentLiftCircuit R q W f g select = momentLiftCircuit ℤ q W f g select := by
  unfold momentLiftCircuit
  rw [momentProductCircuit_univ (TruncatedRing R q), momentProductCircuit_univ (TruncatedRing ℤ q),
    truncatedLift_univ.{u}]
theorem momentActionCircuit_univ (R : Type u) [CommRing R]
    {P Γ : Type} [Fintype P] [Fintype Γ] [DecidableEq Γ]
    (n L q W : ℕ) (selectData : Γ × Fin L → P)
    (f : Γ → Fin W) (g : Fin n → Fin W) (select : Fin n → Fin (2*W)) :
    momentActionCircuit R n L q W selectData f g select =
      momentActionCircuit ℤ n L q W selectData f g select := by
  unfold momentActionCircuit
  rw [momentLiftCircuit_univ R, momentLiftCircuit_univ ℤ]
theorem coordinateSolveCircuit_univ {P : Type} [Fintype P] (n : ℕ) (selectModulus : Fin n → P)
    (action : ∀ q, DivisionFree.Circuit (P ⊕ Block n q) (Block n q)) (q : ℕ)
    (rhs : DivisionFree.Circuit (P ⊕ Block n q) (Block n q)) :
    coordinateSolveCircuit.{u} n selectModulus action q rhs =
      coordinateSolveCircuit.{0} n selectModulus action q rhs := by
  unfold coordinateSolveCircuit
  rw [henselBase_univ.{u}]
theorem basisCoordinateCircuit_univ (R : Type u) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    basisCoordinateCircuit R L es h hh = basisCoordinateCircuit ℤ L es h hh := by
  have e1 : basisCurrentAction R L es h hh = basisCurrentAction ℤ L es h hh := by
    funext q; unfold basisCurrentAction; rw [momentActionCircuit_univ R, momentActionCircuit_univ ℤ]
  have e2 : basisMixedAction R L es h hh L = basisMixedAction ℤ L es h hh L := by
    unfold basisMixedAction; rw [momentActionCircuit_univ R, momentActionCircuit_univ ℤ]
  unfold basisCoordinateCircuit
  rw [e1, e2, coordinateSolveCircuit_univ.{u}]
end AlmostLinear
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC FT
open AlmostLinear AlmostLinear.Hensel Matrix
universe u
theorem adjoint_univ {P : Type} {n m : ℕ}
    (A : DivisionFree.Circuit (P ⊕ Fin n) (Fin m)) (B : DivisionFree.Circuit (P ⊕ Fin m) (Fin n))
    (h : ∀ (S : Type) [CommRing S] (d : P → S) (x : Fin n → S) (y : Fin m → S),
      A.eval (Sum.elim d x) ⬝ᵥ y = x ⬝ᵥ B.eval (Sum.elim d y))
    {R : Type u} [CommRing R] (d : P → R) (x : Fin n → R) (y : Fin m → R) :
    A.eval (Sum.elim d x) ⬝ᵥ y = x ⬝ᵥ B.eval (Sum.elim d y) := by
  let v : P ⊕ (Fin n ⊕ Fin m) → R := Sum.elim d (Sum.elim x y)
  let φ : MvPolynomial (P ⊕ (Fin n ⊕ Fin m)) ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) v
  let D : P → MvPolynomial (P ⊕ (Fin n ⊕ Fin m)) ℤ := fun p => MvPolynomial.X (Sum.inl p)
  let X : Fin n → MvPolynomial (P ⊕ (Fin n ⊕ Fin m)) ℤ :=
    fun i => MvPolynomial.X (Sum.inr (Sum.inl i))
  let Y : Fin m → MvPolynomial (P ⊕ (Fin n ⊕ Fin m)) ℤ :=
    fun j => MvPolynomial.X (Sum.inr (Sum.inr j))
  have hDX : (fun i => φ (Sum.elim D X i)) = Sum.elim d x := by
    funext i; cases i <;> simp [φ, D, X, v]
  have hDY : (fun i => φ (Sum.elim D Y i)) = Sum.elim d y := by
    funext i; cases i <;> simp [φ, D, Y, v]
  have hX : ∀ i, φ (X i) = x i := fun i => by simp [φ, X, v]
  have hY : ∀ j, φ (Y j) = y j := fun j => by simp [φ, Y, v]
  have hA : ∀ j, φ (A.eval (Sum.elim D X) j) = A.eval (Sum.elim d x) j := fun j => by
    rw [DivisionFree.Circuit.eval_map φ, hDX]
  have hB : ∀ i, φ (B.eval (Sum.elim D Y) i) = B.eval (Sum.elim d y) i := fun i => by
    rw [DivisionFree.Circuit.eval_map φ, hDY]
  have key := congrArg φ (h _ D X Y)
  simp only [dotProduct, map_sum, map_mul, hA, hB, hX, hY] at key
  simpa only [dotProduct] using key
theorem en_sum_symm_castLE {P : Type} [HasEnum P] (N : ℕ) (i : Fin (HasEnum.card P))
    (hle : HasEnum.card P ≤ HasEnum.card P + N) :
    (en (P ⊕ Fin N)).symm (Fin.castLE hle i) = Sum.inl ((en P).symm i) := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [en_inl, Equiv.apply_symm_apply]; rfl
theorem en_sum_symm_natAdd {P : Type} [HasEnum P] (N : ℕ) (j : Fin N) :
    (en (P ⊕ Fin N)).symm (Fin.natAdd (HasEnum.card P) j) = Sum.inr j := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [en_inr]; rfl
theorem ofFn_sum_split {P : Type} [HasEnum P] {N : ℕ} {R : Type*} (d : P → R) (x : Fin N → R) :
    List.ofFn (n := HasEnum.card (P ⊕ Fin N)) (fun k => Sum.elim d x ((en (P ⊕ Fin N)).symm k)) =
      List.ofFn (fun i => d ((en P).symm i)) ++ List.ofFn x := by
  show List.ofFn (n := HasEnum.card P + N) _ = _
  rw [List.ofFn_add]
  simp only [en_sum_symm_castLE, en_sum_symm_natAdd, Sum.elim_inl, Sum.elim_inr]
theorem ofFn_getD_eq {R : Type*} [Zero R] (l : List R) (n : ℕ) (h : l.length = n) :
    List.ofFn (fun i : Fin n => l.getD i.val 0) = l := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ h2]
theorem rep_list_eval {P : Type} [HasEnum P] {N M : ℕ} {F : Circuit}
    {C : DivisionFree.Circuit (P ⊕ Fin N) (Fin M)}
    (hR : Rep F C (en (P ⊕ Fin N)) (en (Fin M))) (S : Type) [CommRing S] (d : List S)
    (x : Fin N → S) (hd : d.length = HasEnum.card P) :
    leval F (d ++ List.ofFn x) =
      List.ofFn (C.eval (Sum.elim (fun i => d.getD (en P i).val 0) x)) := by
  have e := hR.eval S (Sum.elim (fun i => d.getD (en P i).val 0) x)
  have e2 := ofFn_sum_split (P := P) (fun i => d.getD (en P i).val 0) x
  simp only [Equiv.apply_symm_apply] at e2
  rw [ofFn_getD_eq d _ hd] at e2
  rw [← e2]
  exact e
theorem rightHom_of_rep {P : Type} [HasEnum P] {N M : ℕ} {F : Circuit}
    {C : DivisionFree.Circuit (P ⊕ Fin N) (Fin M)}
    (hR : Rep F C (en (P ⊕ Fin N)) (en (Fin M)))
    (hH : ∀ (S : Type) [CommRing S] (a : P → S) (c : S) (x : Fin N → S),
      C.eval (Sum.elim a (fun i => c * x i)) = fun j => c * C.eval (Sum.elim a x) j) :
    RightHom F (HasEnum.card P) N := by
  intro S _ d x c hd hx
  obtain ⟨xx, rfl⟩ : ∃ xx : Fin N → S, x = List.ofFn xx := ⟨_, (ofFn_getD_eq x N hx).symm⟩
  rw [List.map_ofFn, rep_list_eval hR S d _ hd, rep_list_eval hR S d _ hd, List.map_ofFn]
  congr 1
  exact hH S _ c xx
abbrev bcP (L : ℕ) (es : List ℕ) (h : ℕ) : ℕ := HasEnum.card (BasisCoordinateFixed L es h)
abbrev bcN (L : ℕ) (es : List ℕ) : ℕ := 2 ^ es.sum * L
def bcF (L : ℕ) (es : List ℕ) (h : ℕ) : Circuit :=
  PF.flatten (mFlattenBlockCircuit (bcP L es h) (2 ^ es.sum) L (mBasisCoordinateCircuit L es h))
def bcG (L : ℕ) (es : List ℕ) (h : ℕ) : Circuit := FT.flatT (bcF L es h) (bcP L es h) (bcN L es)
noncomputable def bcCore (L : ℕ) (es : List ℕ) (h : ℕ) :
    DivisionFree.Circuit (BasisCoordinateFixed L es h ⊕ Fin (bcN L es)) (Fin (bcN L es)) :=
  .comp (.wire fun k : Fin (bcP L es h + bcN L es) =>
      (en (BasisCoordinateFixed L es h ⊕ Fin (bcN L es))).symm k)
    (FT.ofFlat' (bcG L es h) (bcP L es h + bcN L es) (bcN L es))
theorem bcF_rep (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Rep (bcF L es h) (basisCoordinateFlatCircuit.{0} ℤ L es h hh)
      (en (BasisCoordinateFixed L es h ⊕ Fin (bcN L es))) (en (Fin (bcN L es))) :=
  (mFlattenBlockCircuit_rep (P := BasisCoordinateFixed L es h) (2 ^ es.sum) L
    (mBasisCoordinateCircuit_rep ℤ L es h hh)).flatten_rep
theorem bcF_rightHom (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    RightHom (bcF L es h) (bcP L es h) (bcN L es) :=
  rightHom_of_rep (bcF_rep L es h hh)
    (by intro S _ a c x; exact basisCoordinateFlatCircuit_homogeneous ℤ L es h hh S a c x)
theorem bcCore_adjoint0 (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) (S : Type) [CommRing S]
    (d : BasisCoordinateFixed L es h → S) (x y : Fin (bcN L es) → S) :
    (basisCoordinateFlatCircuit.{0} ℤ L es h hh).eval (Sum.elim d x) ⬝ᵥ y =
      x ⬝ᵥ (bcCore L es h).eval (Sum.elim d y) := by
  have hR := bcF_rep L es h hh
  have hV : Valid (bcF L es h) (bcP L es h + bcN L es) := hR.valid
  have hT := flatT_correct (F := bcF L es h) (p := bcP L es h) (n := bcN L es) (m := bcN L es)
    hV hR.len (bcF_rightHom L es h hh) S
    (List.ofFn fun i => d ((en _).symm i)) (List.ofFn y) (List.ofFn x) (by simp) (by simp)
    (by simp)
  have eB := hR.eval S (Sum.elim d x)
  rw [ofFn_sum_split (P := BasisCoordinateFixed L es h) (N := bcN L es) d x] at eB
  have eG : leval (FT.flatT (bcF L es h) (bcP L es h) (bcN L es))
      ((List.ofFn fun i => d ((en (BasisCoordinateFixed L es h)).symm i)) ++ List.ofFn y) =
      List.ofFn ((bcCore L es h).eval (Sum.elim d y)) := by
    rw [← ofFn_sum_split (P := BasisCoordinateFixed L es h) (N := bcN L es) d y]
    have e1 := ofFlat'_eval_list (a := HasEnum.card (BasisCoordinateFixed L es h ⊕ Fin (bcN L es)))
      (flatT_valid hV hR.len) (flatT_len hV hR.len)
      (fun k => Sum.elim d y ((en (BasisCoordinateFixed L es h ⊕ Fin (bcN L es))).symm k))
    refine e1.symm.trans ?_
    simp only [bcCore, DivisionFree.Circuit.eval_comp_function,
      DivisionFree.Circuit.eval_wire_function] <;> rfl
  rw [eB] at hT
  rw [eG, ofFn_dot, ofFn_dot] at hT
  calc (basisCoordinateFlatCircuit.{0} ℤ L es h hh).eval (Sum.elim d x) ⬝ᵥ y
      = y ⬝ᵥ (basisCoordinateFlatCircuit.{0} ℤ L es h hh).eval (Sum.elim d x) :=
        dotProduct_comm _ _
    _ = (bcCore L es h).eval (Sum.elim d y) ⬝ᵥ x := hT
    _ = x ⬝ᵥ (bcCore L es h).eval (Sum.elim d y) := dotProduct_comm _ _
theorem bcCore_adjoint (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) {R : Type u}
    [CommRing R] (d : BasisCoordinateFixed L es h → R) (x y : Fin (bcN L es) → R) :
    (basisCoordinateFlatCircuit.{u} R L es h hh).eval (Sum.elim d x) ⬝ᵥ y =
      x ⬝ᵥ (bcCore L es h).eval (Sum.elim d y) := by
  have e : basisCoordinateFlatCircuit.{u} R L es h hh =
      basisCoordinateFlatCircuit.{0} ℤ L es h hh := by
    unfold basisCoordinateFlatCircuit; rw [AlmostLinear.basisCoordinateCircuit_univ R]
  rw [e]
  exact adjoint_univ _ _ (by intro S _ d x y; exact bcCore_adjoint0 L es h hh S d x y) d x y
theorem basisCoordinateCircuit_univ (R : Type u) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    basisCoordinateCircuit.{u} R L es h hh = basisCoordinateCircuit.{0} ℤ L es h hh :=
  AlmostLinear.basisCoordinateCircuit_univ R L es h hh
theorem bcCore_cost_le (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (bcCore L es h).cost ≤ 7 * (basisCoordinateCircuit.{0} ℤ L es h hh).cost + bcN L es := by
  have hR := bcF_rep L es h hh
  have h1 := ofFlat_flatT_cost (bcF L es h) (bcP L es h) (bcN L es) (bcN L es)
    (bcP L es h + bcN L es) (bcN L es) hR.len
  have h2 : (bcF L es h).cost = (basisCoordinateCircuit.{0} ℤ L es h hh).cost :=
    hR.cost.trans (flattenBlockCircuit_cost _ _ _)
  simp only [bcCore, DivisionFree.Circuit.comp_cost, DivisionFree.Circuit.wire_cost, Nat.zero_add]
  rw [← h2]; exact h1
theorem bcCore_multiplications (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (bcCore L es h).multiplications =
      3 * (basisCoordinateCircuit.{0} ℤ L es h hh).multiplications := by
  have hR := bcF_rep L es h hh
  have h1 : (FT.ofFlat' (bcG L es h) (bcP L es h + bcN L es) (bcN L es)).multiplications =
      3 * muls (bcF L es h) := ofFlat_flatT_muls _ _ _ _ _
  simp only [bcCore, DivisionFree.Circuit.comp_multiplications,
    DivisionFree.Circuit.wire_multiplications, Nat.zero_add]
  rw [h1, hR.muls, basisCoordinateFlatCircuit, flattenBlockCircuit_multiplications]
def mBcCore (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp [.wire (List.range (bcP L es h + bcN L es))]
    (mOfFlat (bcG L es h) (bcP L es h + bcN L es) (bcN L es))
theorem mBcCore_rep (L : ℕ) (es : List ℕ) (h : ℕ) :
    PRep (mBcCore L es h) (bcCore L es h)
      (en (BasisCoordinateFixed L es h ⊕ Fin (bcN L es))) (en (Fin (bcN L es))) := by
  unfold mBcCore bcCore
  refine rep_comp (rep_wire_range _ _ (en (Fin (bcP L es h + bcN L es))) _ rfl (fun o => ?_))
    (mOfFlat_rep _ _ _)
  rw [Equiv.apply_symm_apply]; rfl
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic
open DivisionFree.LinearStraightLine
open AlmostLinearModComp.Composition.M (bcCore bcCore_adjoint bcCore_cost_le
  bcCore_multiplications basisCoordinateCircuit_univ)
universe u
noncomputable def basisCoordinateTransposeCircuit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Circuit (BasisCoordinateFixed L es h ⊕ Fin (2 ^ es.sum * L)) (Fin (2 ^ es.sum * L)) :=
  .comp (.wire (Sum.map id (reverseIndex (2 ^ es.sum) L)))
    (.comp (bcCore L es h) (.wire (reverseIndex (2 ^ es.sum) L)))
theorem basisCoordinateTransposeCircuit_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateTransposeCircuit R L es h hh).cost ≤
      7 * (basisCoordinateCircuit R L es h hh).cost + 2 ^ es.sum * L := by
  simp only [basisCoordinateTransposeCircuit, Circuit.comp_cost, Circuit.wire_cost,
    Nat.zero_add, Nat.add_zero]
  rw [basisCoordinateCircuit_univ]
  exact bcCore_cost_le L es h hh
theorem basisCoordinateTransposeCircuit_multiplications (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateTransposeCircuit R L es h hh).multiplications =
      3 * (basisCoordinateCircuit R L es h hh).multiplications := by
  simp only [basisCoordinateTransposeCircuit, Circuit.comp_multiplications,
    Circuit.wire_multiplications, Nat.zero_add, Nat.add_zero]
  rw [basisCoordinateCircuit_univ]
  exact bcCore_multiplications L es h hh
theorem basisCoordinateTransposeCircuit_eval {R : Type u} [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (d : BasisCoordinateFixed L es h → R) (x : Fin (2 ^ es.sum * L) → R) :
    (basisCoordinateTransposeCircuit R L es h hh).eval (Sum.elim d x) =
      reverseFlat ((bcCore L es h).eval (Sum.elim d (reverseFlat x))) := by
  have hin : (fun i => Sum.elim d x (Sum.map id (reverseIndex (2 ^ es.sum) L) i)) =
      Sum.elim d (reverseFlat x) := by
    funext i; cases i <;> rfl
  simp only [basisCoordinateTransposeCircuit, Circuit.eval_comp_function,
    Circuit.eval_wire_function]
  rw [hin]
  rfl
private theorem transposeFlat_injective {R : Type u} [CommRing R] (n q : ℕ) :
    Function.Injective (fun x : Fin (n * q) → R => toBlocks (unflatten (r := n) (q := q) x)) := by
  intro x y hxy
  have hu : unflatten x = unflatten y := by
    funext i
    exact toTruncated_injective q (congrFun hxy i)
  simpa only [flatten_unflatten] using congrArg flatten hu
theorem basisCoordinateFlatCircuit_coefficientMap {R : Type u} [CommRing R]
    (L : ℕ) (hL : 0 < L) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ)
    (x : Fin (2 ^ es.sum * L) → R) :
    (basisCoordinateFlatCircuit R L es h hh).eval (Sum.elim (Sum.elim a M) x) =
      coefficientMap (matrixCoefficients (basisChange (2 ^ es.sum) L a es b h)) x := by
  apply transposeFlat_injective (2 ^ es.sum) L
  dsimp only
  rw [basisCoordinateFlatCircuit_quotient L hL es h hh a b M hM, coefficientMap_quotient]
theorem basisCoordinateTransposeCircuit_coefficientMap {R : Type u} [CommRing R]
    (L : ℕ) (hL : 0 < L) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ)
    (x : Fin (2 ^ es.sum * L) → R) :
    (basisCoordinateTransposeCircuit R L es h hh).eval (Sum.elim (Sum.elim a M) x) =
      coefficientMap (blockTranspose
        (matrixCoefficients (basisChange (2 ^ es.sum) L a es b h))) x := by
  have hd : (bcCore L es h).eval (Sum.elim (Sum.elim a M) (reverseFlat x)) =
      reverseFlat (coefficientMap (blockTranspose
        (matrixCoefficients (basisChange (2 ^ es.sum) L a es b h))) x) := by
    apply dotProduct_eq
    intro z
    calc (bcCore L es h).eval (Sum.elim (Sum.elim a M) (reverseFlat x)) ⬝ᵥ z
        = z ⬝ᵥ (bcCore L es h).eval (Sum.elim (Sum.elim a M) (reverseFlat x)) :=
          dotProduct_comm _ _
      _ = (basisCoordinateFlatCircuit R L es h hh).eval (Sum.elim (Sum.elim a M) z) ⬝ᵥ
            reverseFlat x :=
          (bcCore_adjoint L es h hh (Sum.elim a M) z (reverseFlat x)).symm
      _ = coefficientMap (matrixCoefficients (basisChange (2 ^ es.sum) L a es b h)) z ⬝ᵥ
            reverseFlat x := by
          rw [basisCoordinateFlatCircuit_coefficientMap L hL es h hh a b M hM]
      _ = z ⬝ᵥ reverseFlat (coefficientMap (blockTranspose
            (matrixCoefficients (basisChange (2 ^ es.sum) L a es b h))) x) :=
          coefficientMap_pairing hL _ z x
      _ = _ := dotProduct_comm _ _
  rw [basisCoordinateTransposeCircuit_eval, hd, reverseFlat_involutive]
theorem basisCoordinateTransposeCircuit_correct {R : Type u} [CommRing R]
    (L : ℕ) (hL : 0 < L) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ)
    (x : Fin (2 ^ es.sum * L) → R) :
    toBlocks (unflatten ((basisCoordinateTransposeCircuit R L es h hh).eval
      (Sum.elim (Sum.elim a M) x))) =
        (basisChange (2 ^ es.sum) L a es b h)ᵀ *ᵥ toBlocks (unflatten x) := by
  rw [basisCoordinateTransposeCircuit_coefficientMap L hL es h hh a b M hM,
    ← matrixCoefficients_transpose]
  exact coefficientMap_quotient ((basisChange (2 ^ es.sum) L a es b h)ᵀ) x
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
noncomputable def basisCoordinateBlockTranspose (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Circuit (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L)
      (Block (2 ^ es.sum) L) :=
  Circuit.comp
    (Circuit.wire fun z : BasisCoordinateFixed L es h ⊕ Fin (2 ^ es.sum * L) =>
      Sum.elim (Sum.inl : BasisCoordinateFixed L es h →
          BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L)
        (fun t => Sum.inr (finProdFinEquiv.symm t)) z)
    (Circuit.comp (basisCoordinateTransposeCircuit R L es h hh)
      (Circuit.wire fun ij : Block (2 ^ es.sum) L => finProdFinEquiv ij))
theorem basisCoordinateBlockTranspose_cost (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateBlockTranspose R L es h hh).cost =
      (basisCoordinateTransposeCircuit R L es h hh).cost := by
  simp [basisCoordinateBlockTranspose, Circuit.cost, Circuit.additions,
    Circuit.negations, Circuit.multiplications]
theorem basisCoordinateBlockTranspose_multiplications (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateBlockTranspose R L es h hh).multiplications =
      (basisCoordinateTransposeCircuit R L es h hh).multiplications := by
  simp [basisCoordinateBlockTranspose, Circuit.multiplications]
theorem basisCoordinateBlockTranspose_constantBits (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateBlockTranspose R L es h hh).constantBits =
      (basisCoordinateTransposeCircuit R L es h hh).constantBits := by
  simp [basisCoordinateBlockTranspose, Circuit.constantBits]
theorem basisCoordinateBlockTranspose_eval {R : Type u} [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (d : BasisCoordinateFixed L es h → R) (x : Block (2 ^ es.sum) L → R)
    (ij : Block (2 ^ es.sum) L) :
    (basisCoordinateBlockTranspose R L es h hh).eval (Sum.elim d x) ij =
      (basisCoordinateTransposeCircuit R L es h hh).eval
        (Sum.elim d (flatten (fun i j => x (i, j)))) (finProdFinEquiv ij) := by
  have hinput : (fun z : BasisCoordinateFixed L es h ⊕ Fin (2 ^ es.sum * L) =>
      ((Sum.elim d x)
        (Sum.elim (Sum.inl : BasisCoordinateFixed L es h →
            BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L)
          (fun t => Sum.inr (finProdFinEquiv.symm t)) z))) =
      (Sum.elim d (flatten (fun i j => x (i, j)))) := by
    funext z
    cases z with
    | inl p => rfl
    | inr t => simp [flatten]
  change (Circuit.comp
      (Circuit.wire fun z : BasisCoordinateFixed L es h ⊕ Fin (2 ^ es.sum * L) =>
        Sum.elim (Sum.inl : BasisCoordinateFixed L es h →
            BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L)
          (fun t => Sum.inr (finProdFinEquiv.symm t)) z)
      (Circuit.comp (basisCoordinateTransposeCircuit R L es h hh)
        (Circuit.wire fun ij : Block (2 ^ es.sum) L => finProdFinEquiv ij))).eval
      (Sum.elim d x) ij = _
  rw [Circuit.eval_comp, Circuit.eval_comp]
  change (basisCoordinateTransposeCircuit R L es h hh).eval
      (fun z : BasisCoordinateFixed L es h ⊕ Fin (2 ^ es.sum * L) =>
        (Sum.elim d x) (Sum.elim (Sum.inl : BasisCoordinateFixed L es h →
            BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L)
          (fun t => Sum.inr (finProdFinEquiv.symm t)) z)) (finProdFinEquiv ij) = _
  rw [hinput]
theorem basisCoordinateBlockTranspose_correct {R : Type u} [CommRing R]
    (L : ℕ) (hL : 0 < L) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (a : Fin (2 ^ es.sum) → R) (b : Fin es.length → R[X])
    (M : BasisMomentIndex es h × Fin L → R)
    (hM : ∀ γ, toTruncated (fun j => M (γ, j)) = basisMomentData L es h a b γ)
    (x : Block (2 ^ es.sum) L → R) :
    quotientBlock ((basisCoordinateBlockTranspose R L es h hh).eval
      (Sum.elim (Sum.elim a M) x)) =
        (basisChange (2 ^ es.sum) L a es b h)ᵀ *ᵥ quotientBlock x := by
  let flatOut := (basisCoordinateTransposeCircuit R L es h hh).eval
    (Sum.elim (Sum.elim a M) (flatten (fun i j => x (i, j))))
  have hflat := basisCoordinateTransposeCircuit_correct L hL es h hh a b M hM
    (flatten (fun i j => x (i, j)))
  have hresult : toBlocks (unflatten flatOut) =
      (basisChange (2 ^ es.sum) L a es b h)ᵀ *ᵥ quotientBlock x := by
    rw [show unflatten (flatten (fun i j => x (i, j))) = (fun i j => x (i, j)) from
      unflatten_flatten _] at hflat
    change toBlocks (unflatten flatOut) =
      (basisChange (2 ^ es.sum) L a es b h)ᵀ *ᵥ toBlocks (fun i j => x (i, j))
    exact hflat
  calc
    quotientBlock ((basisCoordinateBlockTranspose R L es h hh).eval
        (Sum.elim (Sum.elim a M) x)) = toBlocks (unflatten flatOut) := by
      ext i
      change toTruncated (fun j =>
        (basisCoordinateBlockTranspose R L es h hh).eval
          (Sum.elim (Sum.elim a M) x) (i, j)) =
        toTruncated (fun j => unflatten flatOut i j)
      exact congrArg (toTruncated (R := R) (q := L)) (by
        funext j
        rw [basisCoordinateBlockTranspose_eval L es h hh (Sum.elim a M) x (i, j)]
        rfl)
    _ = _ := hresult
end AlmostLinear
end
section
namespace AlmostLinear
universe u
def basisStepCostBound (L : ℕ) (es : List ℕ) : ℕ :=
  2_400_387 * L * 2 ^ es.sum * 2 ^ es.length *
    basisCoordinateLogFactor L (3 * 2 ^ es.length * 2 ^ es.sum) *
      (Nat.clog 2 L + 1)
theorem basisCoordinateCircuit_cost_le_stepBound (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateCircuit R L es h hh).cost ≤ basisStepCostBound L es :=
  basisCoordinateCircuit_cost_explicit_width R L es h hh
theorem basisEvaluationState_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (k : ℕ) (hk : k ≤ es.sum) :
    (basisEvaluationState R L es k hk).cost ≤ k * basisStepCostBound L es := by
  induction k with
  | zero => simp [basisEvaluationState]
  | succ k ih =>
      rw [basisEvaluationState_cost_succ]
      calc
        _ ≤ basisStepCostBound L es + k * basisStepCostBound L es :=
          Nat.add_le_add (basisCoordinateCircuit_cost_le_stepBound R L es k (by omega))
            (ih (by omega))
        _ = (k + 1) * basisStepCostBound L es := by ring
theorem basisEvaluationCircuit_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (k : ℕ) (hk : k ≤ es.sum) :
    (basisEvaluationCircuit R L es k hk).cost ≤ k * basisStepCostBound L es := by
  rw [basisEvaluationCircuit_cost]
  exact basisEvaluationState_cost_le R L es k hk
theorem basisCoordinateTransposeCircuit_cost_le_stepBound (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisCoordinateTransposeCircuit R L es h hh).cost ≤
      7 * basisStepCostBound L es + 2 ^ es.sum * L := by
  exact (basisCoordinateTransposeCircuit_cost_le R L es h hh).trans
    (Nat.add_le_add_right
      (Nat.mul_le_mul_left 7 (basisCoordinateCircuit_cost_le_stepBound R L es h hh)) _)
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
variable {R : Type u} [CommRing R]
noncomputable def basisPrefixTransposeStage (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Circuit (BasisEvaluationInput L es) (BasisEvaluationInput L es) :=
  .pair (.wire Sum.inl)
    (.comp (.wire (basisEvaluationStageSelect L es h hh))
      (basisCoordinateBlockTranspose R L es h hh))
noncomputable def basisPrefixTransposeState (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) :
    (k : ℕ) → k ≤ es.sum → Circuit (BasisEvaluationInput L es) (BasisEvaluationInput L es)
  | 0, _ => .wire id
  | k + 1, hk =>
      .comp (basisPrefixTransposeState R L es k (by omega))
        (basisPrefixTransposeStage R L es k (by omega))
noncomputable def basisPrefixTransposeCircuit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (k : ℕ) (hk : k ≤ es.sum) :
    Circuit (BasisEvaluationInput L es) (Block (2 ^ es.sum) L) :=
  .comp (basisPrefixTransposeState R L es k hk) (.wire Sum.inr)
theorem basisPrefixTransposeStage_cost (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisPrefixTransposeStage R L es h hh).cost =
      (basisCoordinateTransposeCircuit R L es h hh).cost := by
  simp only [basisPrefixTransposeStage, Circuit.pair_cost, Circuit.comp_cost,
    Circuit.wire_cost, Nat.zero_add, basisCoordinateBlockTranspose_cost]
theorem basisPrefixTransposeState_cost_succ (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k + 1 ≤ es.sum) :
    (basisPrefixTransposeState R L es (k + 1) hk).cost =
      (basisPrefixTransposeState R L es k (by omega)).cost +
        (basisCoordinateTransposeCircuit R L es k (by omega)).cost := by
  simp only [basisPrefixTransposeState, Circuit.comp_cost, basisPrefixTransposeStage_cost]
theorem basisPrefixTransposeCircuit_cost (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k ≤ es.sum) :
    (basisPrefixTransposeCircuit R L es k hk).cost =
      (basisPrefixTransposeState R L es k hk).cost := by
  simp only [basisPrefixTransposeCircuit, Circuit.comp_cost, Circuit.wire_cost, Nat.add_zero]
theorem basisPrefixTransposeCircuit_constantBits (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k ≤ es.sum) :
    (basisPrefixTransposeCircuit R L es k hk).constantBits =
      (basisPrefixTransposeState R L es k hk).constantBits := by
  simp only [basisPrefixTransposeCircuit, Circuit.comp_constantBits, Circuit.constantBits,
    Nat.add_zero]
theorem basisPrefixTransposeState_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (k : ℕ) (hk : k ≤ es.sum) :
    (basisPrefixTransposeState R L es k hk).cost ≤
      k * (7 * basisStepCostBound L es + 2 ^ es.sum * L) := by
  induction k with
  | zero => simp [basisPrefixTransposeState]
  | succ k ih =>
      rw [basisPrefixTransposeState_cost_succ]
      calc
        _ ≤ k * (7 * basisStepCostBound L es + 2 ^ es.sum * L) +
            (7 * basisStepCostBound L es + 2 ^ es.sum * L) :=
          Nat.add_le_add (ih (by omega))
            (basisCoordinateTransposeCircuit_cost_le_stepBound R L es k (by omega))
        _ = _ := by ring
theorem basisPrefixTransposeCircuit_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (k : ℕ) (hk : k ≤ es.sum) :
    (basisPrefixTransposeCircuit R L es k hk).cost ≤
      k * (7 * basisStepCostBound L es + 2 ^ es.sum * L) := by
  rw [basisPrefixTransposeCircuit_cost]
  exact basisPrefixTransposeState_cost_le R L es k hk
theorem basisPrefixTransposeStage_eval_left (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (z : BasisEvaluationInput L es → R) (p : BasisEvaluationParameters L es) :
    (basisPrefixTransposeStage R L es h hh).eval z (Sum.inl p) = z (Sum.inl p) := by
  simp only [basisPrefixTransposeStage, Circuit.eval_pair_inl, Circuit.eval_wire]
theorem basisPrefixTransposeStage_eval_right (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (z : BasisEvaluationInput L es → R) (i : Block (2 ^ es.sum) L) :
    (basisPrefixTransposeStage R L es h hh).eval z (Sum.inr i) =
      (basisCoordinateBlockTranspose R L es h hh).eval
        (Sum.elim (Sum.elim (fun j => z (Sum.inl (Sum.inl j)))
          (fun p => z (Sum.inl (Sum.inr ⟨⟨h, hh⟩, p⟩))))
          (fun j => z (Sum.inr j))) i := by
  simp only [basisPrefixTransposeStage, Circuit.eval_pair_inr, Circuit.eval_comp_function,
    Circuit.eval_wire_function]
  congr 1
  funext j
  cases j with
  | inl p => cases p <;> rfl
  | inr p => rfl
theorem basisPrefixTransposeState_eval_left (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k ≤ es.sum) (z : BasisEvaluationInput L es → R) (p : BasisEvaluationParameters L es) :
    (basisPrefixTransposeState R L es k hk).eval z (Sum.inl p) = z (Sum.inl p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [basisPrefixTransposeState, Circuit.eval_comp_function,
        basisPrefixTransposeStage_eval_left, ih]
theorem basisPrefixTransposeState_correct (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (b : Fin es.length → R[X]) (k : ℕ) (hk : k ≤ es.sum)
    (z : BasisEvaluationInput L es → R)
    (hM : ∀ h (hh : h < es.sum), h < k → ∀ γ : BasisMomentIndex es h,
      toTruncated (fun j => z (Sum.inl (Sum.inr ⟨⟨h, hh⟩, (γ, j)⟩))) =
        basisMomentData L es h (fun i => z (Sum.inl (Sum.inl i))) b γ) :
    quotientBlock (fun i => (basisPrefixTransposeState R L es k hk).eval z (Sum.inr i)) =
      (basisChainMatrix (2 ^ es.sum) L (fun i => z (Sum.inl (Sum.inl i))) es b k)ᵀ *ᵥ
        quotientBlock (fun i => z (Sum.inr i)) := by
  induction k with
  | zero =>
      simp only [basisPrefixTransposeState, Circuit.eval_wire, id_eq,
        basisChainMatrix_zero, Matrix.transpose_one, Matrix.one_mulVec]
  | succ k ih =>
      let hh : k < es.sum := by omega
      have hrec := ih (by omega) (fun h hhs hhk γ => hM h hhs (by omega) γ)
      have hstep :
          quotientBlock (fun i => (basisPrefixTransposeStage R L es k hh).eval
              ((basisPrefixTransposeState R L es k (by omega)).eval z) (Sum.inr i)) =
            (basisChange (2 ^ es.sum) L (fun i => z (Sum.inl (Sum.inl i))) es b k)ᵀ *ᵥ
              quotientBlock (fun i =>
                (basisPrefixTransposeState R L es k (by omega)).eval z (Sum.inr i)) := by
        have hm : ∀ γ : BasisMomentIndex es k,
            toTruncated (fun j => (basisPrefixTransposeState R L es k (by omega)).eval z
              (Sum.inl (Sum.inr ⟨⟨k, hh⟩, (γ, j)⟩))) =
              basisMomentData L es k
                (fun i => (basisPrefixTransposeState R L es k (by omega)).eval z
                  (Sum.inl (Sum.inl i))) b γ := by
          intro γ
          simpa only [basisPrefixTransposeState_eval_left] using hM k hh (Nat.lt_succ_self k) γ
        have hs := basisCoordinateBlockTranspose_correct L hL es k hh
          (fun i => (basisPrefixTransposeState R L es k (by omega)).eval z
            (Sum.inl (Sum.inl i))) b
          (fun p => (basisPrefixTransposeState R L es k (by omega)).eval z
            (Sum.inl (Sum.inr ⟨⟨k, hh⟩, p⟩))) hm
          (fun i => (basisPrefixTransposeState R L es k (by omega)).eval z (Sum.inr i))
        simpa only [basisPrefixTransposeStage_eval_right, basisPrefixTransposeState_eval_left] using hs
      simp only [basisPrefixTransposeState, Circuit.eval_comp_function]
      rw [hstep, hrec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        basisChange_correct (2 ^ es.sum) L hL (fun i => z (Sum.inl (Sum.inl i))) es b k]
theorem basisPrefixTransposeCircuit_correct (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (b : Fin es.length → R[X]) (k : ℕ) (hk : k ≤ es.sum)
    (z : BasisEvaluationInput L es → R)
    (hM : ∀ h (hh : h < es.sum), h < k → ∀ γ : BasisMomentIndex es h,
      toTruncated (fun j => z (Sum.inl (Sum.inr ⟨⟨h, hh⟩, (γ, j)⟩))) =
        basisMomentData L es h (fun i => z (Sum.inl (Sum.inl i))) b γ) :
    quotientBlock ((basisPrefixTransposeCircuit R L es k hk).eval z) =
      (basisChainMatrix (2 ^ es.sum) L (fun i => z (Sum.inl (Sum.inl i))) es b k)ᵀ *ᵥ
        quotientBlock (fun i => z (Sum.inr i)) := by
  simpa only [basisPrefixTransposeCircuit, Circuit.eval_comp_function, Circuit.eval_wire_function] using
    basisPrefixTransposeState_correct L hL es b k hk z hM
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
variable {R : Type u} [CommRing R]
noncomputable def basisMomentHankelStage (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) :
    Circuit (BasisEvaluationInput L es) (BasisEvaluationInput L es) :=
  .pair (.wire Sum.inl)
    (.comp (.wire (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
      (truncatedHankelCircuit.{u} (2 ^ es.sum) L))
noncomputable def basisMomentBlockCircuit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h ≤ es.sum) :
    Circuit (BasisEvaluationInput L es) (Block (2 ^ es.sum) L) :=
  .comp (basisMomentHankelStage R L es) (basisPrefixTransposeCircuit R L es h hh)
theorem basisMomentHankelStage_cost (L : ℕ) (es : List ℕ) :
    (basisMomentHankelStage R L es).cost = (truncatedHankelCircuit.{u} (2 ^ es.sum) L).cost := by
  simp only [basisMomentHankelStage, Circuit.pair_cost, Circuit.comp_cost,
    Circuit.wire_cost, Nat.zero_add]
theorem basisMomentHankelStage_constantBits (L : ℕ) (es : List ℕ) :
    (basisMomentHankelStage R L es).constantBits =
      (truncatedHankelCircuit.{u} (2 ^ es.sum) L).constantBits := by
  simp only [basisMomentHankelStage, Circuit.constantBits, Nat.zero_add]
theorem basisMomentBlockCircuit_cost (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h ≤ es.sum) :
    (basisMomentBlockCircuit R L es h hh).cost =
      (truncatedHankelCircuit.{u} (2 ^ es.sum) L).cost +
        (basisPrefixTransposeCircuit R L es h hh).cost := by
  simp only [basisMomentBlockCircuit, Circuit.comp_cost, basisMomentHankelStage_cost]
theorem basisMomentBlockCircuit_constantBits (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h ≤ es.sum) :
    (basisMomentBlockCircuit R L es h hh).constantBits =
      (truncatedHankelCircuit.{u} (2 ^ es.sum) L).constantBits +
        (basisPrefixTransposeCircuit R L es h hh).constantBits := by
  simp only [basisMomentBlockCircuit, Circuit.comp_constantBits, basisMomentHankelStage_constantBits]
theorem basisMomentBlockCircuit_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h ≤ es.sum) :
    (basisMomentBlockCircuit R L es h hh).cost ≤
      (L + (fastMultiplier.{u} L).cost) *
        ((fastSeriesInverse.{u} (2 ^ es.sum)).cost + (fastMultiplier.{u} (2 ^ es.sum)).cost) +
      h * (7 * basisStepCostBound L es + 2 ^ es.sum * L) := by
  rw [basisMomentBlockCircuit_cost]
  exact Nat.add_le_add (truncatedHankelCircuit_cost_le (2 ^ es.sum) L)
    (basisPrefixTransposeCircuit_cost_le R L es h hh)
theorem basisMomentHankelStage_eval_left (L : ℕ) (es : List ℕ)
    (z : BasisEvaluationInput L es → R) (p : BasisEvaluationParameters L es) :
    (basisMomentHankelStage R L es).eval z (Sum.inl p) = z (Sum.inl p) := by
  simp only [basisMomentHankelStage, Circuit.eval_pair_inl, Circuit.eval_wire]
theorem basisMomentHankelStage_eval_right (L : ℕ) (es : List ℕ)
    (z : BasisEvaluationInput L es → R) (i : Block (2 ^ es.sum) L) :
    (basisMomentHankelStage R L es).eval z (Sum.inr i) =
      (truncatedHankelCircuit.{u} (2 ^ es.sum) L).eval
        (Sum.elim (fun j => z (Sum.inl (Sum.inl j))) (fun j => z (Sum.inr j))) i := by
  simp only [basisMomentHankelStage, Circuit.eval_pair_inr, Circuit.eval_comp_function,
    Circuit.eval_wire_function]
  congr 1
  funext j
  cases j <;> rfl
theorem basisMomentHankelStage_quotient (L : ℕ) (es : List ℕ)
    (z : BasisEvaluationInput L es → R) :
    quotientBlock (fun i => (basisMomentHankelStage R L es).eval z (Sum.inr i)) =
      hankel (monicPolynomial (2 ^ es.sum)
        (fun i => algebraMap R (Truncated R L) (z (Sum.inl (Sum.inl i))))) (2 ^ es.sum) *ᵥ
          quotientBlock (fun i => z (Sum.inr i)) := by
  simpa only [basisMomentHankelStage_eval_right] using
    truncatedHankelCircuit_correct (2 ^ es.sum) L
      (fun j => z (Sum.inl (Sum.inl j))) (fun j => z (Sum.inr j))
theorem basisMomentBlockCircuit_hankel (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (b : Fin es.length → R[X]) (h : ℕ) (hh : h ≤ es.sum)
    (z : BasisEvaluationInput L es → R)
    (hM : ∀ j (hj : j < es.sum), j < h → ∀ γ : BasisMomentIndex es j,
      toTruncated (fun k => z (Sum.inl (Sum.inr ⟨⟨j, hj⟩, (γ, k)⟩))) =
        basisMomentData L es j (fun i => z (Sum.inl (Sum.inl i))) b γ) :
    quotientBlock ((basisMomentBlockCircuit R L es h hh).eval z) =
      (basisChainMatrix (2 ^ es.sum) L (fun i => z (Sum.inl (Sum.inl i))) es b h)ᵀ *ᵥ
        (hankel (monicPolynomial (2 ^ es.sum)
          (fun i => algebraMap R (Truncated R L) (z (Sum.inl (Sum.inl i))))) (2 ^ es.sum) *ᵥ
            quotientBlock (fun i => z (Sum.inr i))) := by
  have hm : ∀ j (hj : j < es.sum), j < h → ∀ γ : BasisMomentIndex es j,
      toTruncated (fun k => (basisMomentHankelStage R L es).eval z
        (Sum.inl (Sum.inr ⟨⟨j, hj⟩, (γ, k)⟩))) =
        basisMomentData L es j
          (fun i => (basisMomentHankelStage R L es).eval z (Sum.inl (Sum.inl i))) b γ := by
    intro j hj hjh γ
    simpa only [basisMomentHankelStage_eval_left] using hM j hj hjh γ
  have hp := basisPrefixTransposeCircuit_correct L hL es b h hh
    ((basisMomentHankelStage R L es).eval z) hm
  simp only [basisMomentHankelStage_eval_left] at hp
  rw [basisMomentHankelStage_quotient] at hp
  simpa only [basisMomentBlockCircuit, Circuit.eval_comp_function] using hp
theorem basisMomentBlockCircuit_correct (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (b : Fin es.length → R[X]) (h : ℕ) (hh : h ≤ es.sum)
    (z : BasisEvaluationInput L es → R)
    (hM : ∀ j (hj : j < es.sum), j < h → ∀ γ : BasisMomentIndex es j,
      toTruncated (fun k => z (Sum.inl (Sum.inr ⟨⟨j, hj⟩, (γ, k)⟩))) =
        basisMomentData L es j (fun i => z (Sum.inl (Sum.inl i))) b γ)
    (β : List ℕ) (hβ : β.length = es.length + 1)
    (hseed : quotientBlock (fun i => z (Sum.inr i)) =
      basisMomentSeed (2 ^ es.sum) L (fun i => z (Sum.inl (Sum.inl i))) es b h β)
    (e : Fin (2 ^ es.sum)) :
    toTruncated (fun j => (basisMomentBlockCircuit R L es h hh).eval z (e, j)) =
      basisMomentArray (2 ^ es.sum) L (fun i => z (Sum.inl (Sum.inl i))) es b h
        (digitAdd (chainIndex es h e.val) β) := by
  have hp := basisMomentBlockCircuit_hankel L hL es b h hh z hM
  rw [hseed] at hp
  exact (congrFun hp e).trans
    (basisMomentArray_block_eq_transpose (2 ^ es.sum) L
      (fun i => z (Sum.inl (Sum.inl i))) es b h hh β hβ e).symm
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic Hensel
open scoped BigOperators
universe u
variable {R : Type u} [CommRing R]
noncomputable def basisMomentBlockFromMemory (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (β : BasisMomentBlockIndex es h) :
    Circuit (BasisPreparationInput L es h) (Block (2 ^ es.sum) L) :=
  .comp (.pair (previousEvaluationDataCircuit L es h)
      (.comp (.wire Sum.inl) (basisMomentSeedCircuit R L es h hh β)))
    (basisMomentBlockCircuit R L es h hh.le)
theorem basisMomentBlockFromMemory_cost (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (β : BasisMomentBlockIndex es h) :
    (basisMomentBlockFromMemory R L es h hh β).cost =
      (basisMomentSeedCircuit R L es h hh β).cost +
        (basisMomentBlockCircuit R L es h hh.le).cost := by
  simp only [basisMomentBlockFromMemory, Circuit.comp_cost, Circuit.pair_cost,
    previousEvaluationDataCircuit_cost, Circuit.wire_cost, Nat.zero_add]
theorem basisMomentBlockFromMemory_constantBits (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (β : BasisMomentBlockIndex es h) :
    (basisMomentBlockFromMemory R L es h hh β).constantBits =
      (basisMomentSeedCircuit R L es h hh β).constantBits +
        (basisMomentBlockCircuit R L es h hh.le).constantBits := by
  simp only [basisMomentBlockFromMemory, Circuit.comp_constantBits, Circuit.constantBits,
    previousEvaluationDataCircuit_constantBits, Nat.zero_add]
theorem basisMomentBlockFromMemory_correct (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) (β : BasisMomentBlockIndex es h)
    (z : BasisPreparationInput L es h → R) (hz : PreparationCorrect L es h z)
    (e : Fin (2 ^ es.sum)) :
    toTruncated (fun t => (basisMomentBlockFromMemory R L es h hh β).eval z (e, t)) =
      basisMomentArray (2 ^ es.sum) L (preparationModulus L es h z) es
        (preparationTargets L es h z) h
          (digitAdd (chainIndex es h e.val) (basisMomentOffset es h β)) := by
  let params := (previousEvaluationDataCircuit L es h).eval z
  let seed := (basisMomentSeedCircuit R L es h hh β).eval (fun p => z (.inl p))
  let state : BasisEvaluationInput L es → R :=
    Sum.elim (Sum.elim (preparationModulus L es h z) (fun p => params (.inr p))) seed
  have hm : ∀ j (hj : j < es.sum), j < h → ∀ γ : BasisMomentIndex es j,
      toTruncated (fun t => state (.inl (.inr ⟨⟨j, hj⟩, (γ, t)⟩))) =
        basisMomentData L es j (fun i => state (.inl (.inl i)))
          (preparationTargets L es h z) γ := by
    intro j hj hjh γ
    exact hz.previous L es h z j hj hjh γ
  have hinput : Sum.elim (preparationModulus L es h z)
      (fun p => z (.inl (.inr p))) = (fun p : BasisSeedInput es => z (.inl p)) := by
    funext p
    cases p <;> rfl
  have hs0 := basisMomentSeedCircuit_correct L es h hh β
    (preparationModulus L es h z) (fun p => z (.inl (.inr p)))
  rw [hinput] at hs0
  have hs : quotientBlock (fun p => state (.inr p)) =
      basisMomentSeed (2 ^ es.sum) L (fun i => state (.inl (.inl i))) es
        (preparationTargets L es h z) h (basisMomentOffset es h β) := by
    exact hs0
  have hb := basisMomentBlockCircuit_correct L hL es (preparationTargets L es h z)
    h hh.le state hm (basisMomentOffset es h β) (basisMomentOffset_length es h β) hs e
  change toTruncated (fun t => (basisMomentBlockCircuit R L es h hh.le).eval state (e, t)) =
    basisMomentArray (2 ^ es.sum) L (preparationModulus L es h z) es
      (preparationTargets L es h z) h
        (digitAdd (chainIndex es h e.val) (basisMomentOffset es h β)) at hb
  have hstate : state = Sum.elim params seed := by
    funext p
    rcases p with (i | p) | p
    · exact (previousEvaluationDataCircuit_modulus L es h z i).symm
    · rfl
    · rfl
  rw [hstate] at hb
  simpa only [basisMomentBlockFromMemory, Circuit.eval_comp_function,
    Circuit.eval_pair_function, Circuit.eval_wire_function, params, seed] using hb
noncomputable def basisMomentArrayCircuit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    Circuit (BasisPreparationInput L es h) (BasisMomentIndex es h × Fin L) :=
  .comp (.bundle (basisMomentBlockFromMemory R L es h hh))
    (.wire fun p => (basisMomentBlockIndexOf es h hh p.1,
      (basisMomentLocalColumn es h hh p.1, p.2)))
theorem basisMomentArrayCircuit_cost (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisMomentArrayCircuit R L es h hh).cost =
      ∑ β : BasisMomentBlockIndex es h,
        ((basisMomentSeedCircuit R L es h hh β).cost +
          (basisMomentBlockCircuit R L es h hh.le).cost) := by
  simp only [basisMomentArrayCircuit, Circuit.comp_cost, Circuit.bundle_cost,
    Circuit.wire_cost, Nat.add_zero, basisMomentBlockFromMemory_cost]
theorem basisMomentArrayCircuit_constantBits (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    (basisMomentArrayCircuit R L es h hh).constantBits =
      ∑ β : BasisMomentBlockIndex es h,
        ((basisMomentSeedCircuit R L es h hh β).constantBits +
          (basisMomentBlockCircuit R L es h hh.le).constantBits) := by
  simp only [basisMomentArrayCircuit, Circuit.comp_constantBits, Circuit.constantBits,
    Nat.add_zero, basisMomentBlockFromMemory_constantBits]
theorem basisMomentArrayCircuit_correct (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) (z : BasisPreparationInput L es h → R)
    (hz : PreparationCorrect L es h z) (γ : BasisMomentIndex es h) :
    toTruncated (fun t => (basisMomentArrayCircuit R L es h hh).eval z (γ, t)) =
      basisMomentData L es h (preparationModulus L es h z) (preparationTargets L es h z) γ := by
  simp only [basisMomentArrayCircuit, Circuit.eval_comp_function,
    Circuit.eval_wire_function, Circuit.eval_bundle]
  rw [basisMomentBlockFromMemory_correct L hL es h hh _ z hz]
  change basisMomentArray _ _ _ _ _ _ _ = basisMomentArray _ _ _ _ _ _ γ.val
  rw [basisMomentIndex_decomposition es h hh γ]
end AlmostLinear
end
section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic
universe u
variable {R : Type u} [CommRing R]
noncomputable def prepareBasisMoments (R : Type u) [CommRing R] (L : ℕ) (es : List ℕ) :
    (k : ℕ) → k ≤ es.sum → Circuit (BasisOriginalInput es) (BasisPreparationInput L es k)
  | 0, _ => .pair (.wire id) .zero
  | k + 1, hk =>
      .comp (prepareBasisMoments R L es k (by omega))
        (.comp (.pair (.wire id) (basisMomentArrayCircuit R L es k (by omega)))
          (appendPreparationCircuit L es k))
theorem prepareBasisMoments_original (L : ℕ) (es : List ℕ) (k : ℕ) (hk : k ≤ es.sum)
    (x : BasisOriginalInput es → R) (p : BasisOriginalInput es) :
    (prepareBasisMoments R L es k hk).eval x (.inl p) = x p := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [prepareBasisMoments, Circuit.eval_comp_function,
        Circuit.eval_pair_function, Circuit.eval_wire_function, id_eq,
        appendPreparationCircuit_original]
      exact ih (by omega)
theorem prepareBasisMoments_correct (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (k : ℕ) (hk : k ≤ es.sum) (x : BasisOriginalInput es → R) :
    PreparationCorrect L es k ((prepareBasisMoments R L es k hk).eval x) := by
  induction k with
  | zero => intro j; exact Fin.elim0 j
  | succ k ih =>
      let prev := (prepareBasisMoments R L es k (by omega)).eval x
      have hp : PreparationCorrect L es k prev := ih (by omega)
      have hn : ∀ γ, toTruncated (fun t =>
          (basisMomentArrayCircuit R L es k (by omega)).eval prev (γ, t)) =
          basisMomentData L es k (preparationModulus L es k prev)
            (preparationTargets L es k prev) γ :=
        fun γ => basisMomentArrayCircuit_correct L hL es k (by omega) prev hp γ
      simpa only [prepareBasisMoments, Circuit.eval_comp_function,
        Circuit.eval_pair_function, Circuit.eval_wire_function, id_eq, prev] using
        PreparationCorrect.append L es k prev
          ((basisMomentArrayCircuit R L es k (by omega)).eval prev) hp hn
theorem prepareBasisMoments_array (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (k : ℕ) (hk : k ≤ es.sum) (x : BasisOriginalInput es → R)
    (j : Fin k) (γ : BasisMomentIndex es j.val) :
    toTruncated (fun t => (prepareBasisMoments R L es k hk).eval x (.inr ⟨j, (γ, t)⟩)) =
      basisMomentData L es j.val (fun i => x (.inl i))
        (fun i => vectorPolynomial (2 ^ es.sum) (fun l => x (.inr (i, l)))) γ := by
  have hp := prepareBasisMoments_correct L hL es k hk x j γ
  change toTruncated (fun t => (prepareBasisMoments R L es k hk).eval x
      (.inr ⟨j, (γ, t)⟩)) =
    basisMomentData L es j.val
      (fun i => (prepareBasisMoments R L es k hk).eval x (.inl (.inl i)))
      (fun i => vectorPolynomial (2 ^ es.sum) (fun l =>
        (prepareBasisMoments R L es k hk).eval x (.inl (.inr (i, l))))) γ at hp
  simpa only [prepareBasisMoments_original] using hp
theorem prepareBasisMoments_cost_zero (L : ℕ) (es : List ℕ) :
    (prepareBasisMoments R L es 0 (Nat.zero_le _)).cost = 0 := by
  simp [prepareBasisMoments]
theorem prepareBasisMoments_cost_succ (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k + 1 ≤ es.sum) :
    (prepareBasisMoments R L es (k + 1) hk).cost =
      (prepareBasisMoments R L es k (by omega)).cost +
        (basisMomentArrayCircuit R L es k (by omega)).cost := by
  simp only [prepareBasisMoments, Circuit.comp_cost, Circuit.pair_cost, Circuit.wire_cost,
    appendPreparationCircuit_cost, Nat.zero_add, Nat.add_zero]
theorem prepareBasisMoments_constantBits_zero (L : ℕ) (es : List ℕ) :
    (prepareBasisMoments R L es 0 (Nat.zero_le _)).constantBits = 0 := rfl
theorem prepareBasisMoments_constantBits_succ (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k + 1 ≤ es.sum) :
    (prepareBasisMoments R L es (k + 1) hk).constantBits =
      (prepareBasisMoments R L es k (by omega)).constantBits +
        (basisMomentArrayCircuit R L es k (by omega)).constantBits := by
  simp only [prepareBasisMoments, Circuit.comp_constantBits, Circuit.constantBits,
    appendPreparationCircuit_constantBits, Nat.zero_add, Nat.add_zero]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
variable {R : Type u} [CommRing R]
def twoPassInputAdapter (L : ℕ) (es : List ℕ) :
    BasisEvaluationInput L es →
      BasisPreparationInput L es es.sum ⊕ Block (2 ^ es.sum) L
  | .inl (.inl a) => .inl (.inl (.inl a))
  | .inl (.inr M) => .inl (.inr M)
  | .inr p => .inr p
noncomputable def twoPassEvaluationData (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (x : BasisOriginalInput es → R)
    (p : Block (2 ^ es.sum) L → R) :
    BasisEvaluationInput L es → R := fun z =>
  match z with
  | .inl (.inl a) => x (.inl a)
  | .inl (.inr M) =>
      (prepareBasisMoments R L es es.sum le_rfl).eval x (.inr M)
  | .inr q => p q
noncomputable def twoPassCircuit (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) :
    Circuit (BasisOriginalInput es ⊕ Block (2 ^ es.sum) L)
      (Block (2 ^ es.sum) L) :=
  Circuit.comp
    (Circuit.pair
      (Circuit.comp (Circuit.wire Sum.inl)
        (prepareBasisMoments R L es es.sum le_rfl))
      (Circuit.wire Sum.inr))
    (Circuit.comp (Circuit.wire (twoPassInputAdapter L es))
      (basisEvaluationCircuit R L es es.sum le_rfl))
theorem twoPassCircuit_eval (L : ℕ) (es : List ℕ)
    (x : BasisOriginalInput es → R) (p : Block (2 ^ es.sum) L → R) :
    (twoPassCircuit R L es).eval (Sum.elim x p) =
      (basisEvaluationCircuit R L es es.sum le_rfl).eval
        (twoPassEvaluationData R L es x p) := by
  let prep := prepareBasisMoments R L es es.sum le_rfl
  have hOrig : (fun o : BasisOriginalInput es => Sum.elim x p (.inl o)) = x := by
    funext o
    rfl
  have hPrep : prep.eval (fun o : BasisOriginalInput es => Sum.elim x p (.inl o)) =
      prep.eval x := congrArg (prep.eval) hOrig
  have hinput : (fun o : BasisEvaluationInput L es =>
      (Sum.elim (prep.eval (fun o => Sum.elim x p (.inl o))) p)
        (twoPassInputAdapter L es o)) =
      twoPassEvaluationData R L es x p := by
    funext o
    cases o with
    | inl params =>
        cases params with
        | inl a =>
            change prep.eval (fun o => Sum.elim x p (.inl o)) (.inl (.inl a)) =
              x (.inl a)
            rw [hPrep]
            exact prepareBasisMoments_original L es es.sum le_rfl x (.inl a)
        | inr M =>
            change prep.eval (fun o => Sum.elim x p (.inl o)) (.inr M) =
              prep.eval x (.inr M)
            exact congrFun hPrep (.inr M)
    | inr q => rfl
  funext i
  simp only [twoPassCircuit, Circuit.eval_comp_function, Circuit.eval_pair_function,
    Circuit.eval_wire_function]
  change (basisEvaluationCircuit R L es es.sum le_rfl).eval
      (fun o => Sum.elim (prep.eval (fun o => Sum.elim x p (.inl o))) p
        (twoPassInputAdapter L es o)) i = _
  rw [hinput]
theorem twoPassCircuit_cost (L : ℕ) (es : List ℕ) :
    (twoPassCircuit R L es).cost =
      (prepareBasisMoments R L es es.sum le_rfl).cost +
        (basisEvaluationCircuit R L es es.sum le_rfl).cost := by
  simp [twoPassCircuit, Circuit.comp_cost, Circuit.pair_cost, Circuit.wire_cost]
theorem twoPassCircuit_constantBits (L : ℕ) (es : List ℕ) :
    (twoPassCircuit R L es).constantBits =
      (prepareBasisMoments R L es es.sum le_rfl).constantBits +
        (basisEvaluationCircuit R L es es.sum le_rfl).constantBits := by
  simp [twoPassCircuit, Circuit.comp_constantBits, Circuit.constantBits]
theorem twoPassCircuit_correct (L : ℕ) (hL : 0 < L) (es : List ℕ)
    (x : BasisOriginalInput es → R) (p : Block (2 ^ es.sum) L → R) :
    quotientBlock ((twoPassCircuit R L es).eval (Sum.elim x p)) =
      digitBasisMatrix (2 ^ es.sum) L (dyadicRadices es)
        (fun i => x (.inl i))
        (fun i => vectorPolynomial (2 ^ es.sum) (fun l =>
          x (.inr (Fin.cast (dyadicRadices_length es) i, l)))) *ᵥ
          quotientBlock p := by
  let b : Fin es.length → R[X] :=
    fun i => vectorPolynomial (2 ^ es.sum) (fun l => x (.inr (i, l)))
  let z := twoPassEvaluationData R L es x p
  have hM : ∀ h (hh : h < es.sum), ∀ γ : BasisMomentIndex es h,
      toTruncated (fun j => z (Sum.inl (Sum.inr ⟨⟨h, hh⟩, (γ, j)⟩))) =
        basisMomentData L es h (fun i => z (Sum.inl (Sum.inl i))) b γ := by
    intro h hh γ
    simpa [z, twoPassEvaluationData, b] using
      (prepareBasisMoments_array L hL es es.sum le_rfl x ⟨h, hh⟩ γ)
  have hcorrect := basisEvaluationCircuit_digitBasis L hL es b z hM
  rw [twoPassCircuit_eval]
  simpa [z, twoPassEvaluationData, b] using hcorrect
end AlmostLinear
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC
open AlmostLinear AlmostLinear.Hensel DivisionFree.PolynomialArithmetic

theorem rep_partialWire_map {I O : Type} [HasEnum I] [HasEnum O] [Fintype I]
    (select : O → Option I) (f : ℕ → ℕ) (t : List ℕ)
    (ht : t = (List.range (HasEnum.card O)).map f)
    (h : ∀ o, f (en O o).val = (select o).elim (HasEnum.card I) (fun i => (en I i).val)) :
    PRep (mPartialWire (HasEnum.card I) t) (DivisionFree.Circuit.partialWire select) (en I) (en O) := by
  subst ht
  exact mPartialWire_rep select _ (by simp) (fun o => by simp [h o])
def cOrig (es : List ℕ) : ℕ := 2 ^ es.sum + es.length * 2 ^ es.sum
theorem card_orig (es : List ℕ) : HasEnum.card (BasisOriginalInput es) = cOrig es := rfl
theorem card_prep (L : ℕ) (es : List ℕ) (h : ℕ) :
    HasEnum.card (BasisPreparationInput L es h) = cOrig es + sigOff L es h := by
  show HasEnum.card (BasisOriginalInput es) +
    HasEnum.card (Σ j : Fin h, BasisMomentIndex es j.val × Fin L) = _
  rw [card_sig]; rfl
def mSeedTI (es : List ℕ) (i : ℕ) : List Instr :=
  mPartialWire (cOrig es) ((List.range (2 ^ es.sum + 2 ^ es.sum)).map fun o =>
    if o < 2 ^ es.sum then o
    else if i < es.length then 2 ^ es.sum + i * 2 ^ es.sum + (o - 2 ^ es.sum) else cOrig es)
theorem mSeedTI_rep (es : List ℕ) (i : Fin (es.length + 1)) :
    PRep (mSeedTI es i.val) (basisSeedTargetInput es i) (en (BasisSeedInput es))
      (en (Fin (2 ^ es.sum) ⊕ Fin (2 ^ es.sum))) := by
  unfold mSeedTI basisSeedTargetInput
  refine rep_partialWire_map (I := BasisSeedInput es) (O := Fin (2 ^ es.sum) ⊕ Fin (2 ^ es.sum))
    _ _ _ rfl ?_
  intro o
  rcases o with j | j
  · have hj := j.isLt
    (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val]); simp [hj]
  · induction i using Fin.lastCases with
    | last => (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val]); simp [cOrig]
    | cast k =>
      have hk := k.isLt
      (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val]); simp [hk] <;> omega
def seedW (es : List ℕ) (h : ℕ) (i : ℕ) : ℕ :=
  if i < es.length then 2 ^ (es.take i).sum else 2 ^ h
theorem seedW_eq (es : List ℕ) (h : ℕ) (i : Fin (es.length + 1)) :
    seedW es h i.val = basisSeedWeight es h i := by
  induction i using Fin.lastCases with
  | last => simp [seedW, basisSeedWeight]
  | cast k => simp [seedW, basisSeedWeight, k.isLt]
def mSeedTC (L : ℕ) (es : List ℕ) (h : ℕ) (i : ℕ) : List Instr :=
  pcomp (mSeedTI es i) (mDeformedTargetCircuit (2 ^ es.sum) L (seedW es h i))
theorem mSeedTC_rep (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) (i : Fin (es.length + 1)) :
    PRep (mSeedTC L es h i.val) (basisSeedTargetCircuit L es h hh i) (en (BasisSeedInput es))
      (en (Block (2 ^ es.sum) L)) := by
  unfold mSeedTC basisSeedTargetCircuit
  rw [seedW_eq]
  exact rep_comp (mSeedTI_rep es i) (mDeformedTargetCircuit_rep _ L _ _)
def mSeedDI (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp (ppair
      (mPartialWire (cOrig es) ((List.range (2 ^ es.sum * L)).map fun o =>
        if o % L = 0 then o / L else cOrig es))
      (pbundle ((List.range (es.length + 1)).map (mSeedTC L es h))))
    [.wire (List.range ((2 ^ es.sum + (es.length + 1) * 2 ^ es.sum) * L))]
theorem mSeedDI_rep (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    PRep (mSeedDI L es h) (basisSeedDyadicInput L es h hh) (en (BasisSeedInput es))
      (en ((Fin (2 ^ es.sum) ⊕ (Fin (es.length + 1) × Fin (2 ^ es.sum))) × Fin L)) := by
  unfold mSeedDI basisSeedDyadicInput
  refine rep_comp (rep_pair (rep_partialWire_map (I := BasisSeedInput es)
      (O := Fin (2 ^ es.sum) × Fin L) _ _ _ rfl ?_)
    (rep_bundle_fin (eO := en (Block (2 ^ es.sum) L)) _ _ rfl (fun i => mSeedTC_rep L es h hh i)))
    (rep_wire_range _ _ _ _ (by rfl) ?_)
  · rintro ⟨j, l⟩
    have hl := l.isLt
    have e := divmod_pair (i := j.val) hl
    (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
    simp only [card_fin]
    rw [e.1, e.2]
    by_cases h0 : l.val = 0
    · rw [if_pos h0, if_pos h0]; (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
    · rw [if_neg h0, if_neg h0]; simp [cOrig]
  · rintro ⟨i | ⟨i, j⟩, l⟩
    · (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val]) <;> simp
    · (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val]) <;> simp <;> ring
theorem blockDigit_ofFn (es : List ℕ) (h : ℕ) (β : BasisMomentBlockIndex es h) :
    List.ofFn (basisMomentBlockDigit es h β) =
      List.ofFn (fun i : Fin (es.length + 1) => β.1.getD i.val 0) := by
  congr 1; funext i
  simp only [basisMomentBlockDigit]
  rw [List.getD_eq_getElem]
def mSeed (L : ℕ) (es : List ℕ) (h : ℕ) (β : List ℕ) : List Instr :=
  pcomp (mSeedDI L es h)
    (mTruncatedLift L (mDyadicProductCircuit (2 ^ es.sum) (es.length + 1)
      (List.ofFn (chainExponent es h))
      (List.ofFn (fun i : Fin (es.length + 1) => β.getD i.val 0))))
theorem mSeed_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum)
    (β : BasisMomentBlockIndex es h) :
    PRep (mSeed L es h β.1) (basisMomentSeedCircuit R L es h hh β) (en (BasisSeedInput es))
      (en (Block (2 ^ es.sum) L)) := by
  unfold mSeed basisMomentSeedCircuit
  rw [← blockDigit_ofFn]
  exact rep_comp (mSeedDI_rep L es h hh)
    (mTruncatedLift_rep L (mDyadicProductCircuit_rep (TruncatedRing R L) (2 ^ es.sum)
      (es.length + 1) (chainExponent es h) (basisMomentBlockDigit es h β)))
def revI (q t : ℕ) : ℕ := q - (t % q + 1) + q * (t / q)
theorem reverseIndex_val (r q : ℕ) (t : Fin (r * q)) :
    (reverseIndex r q t).val = revI q t.val := by
  simp [reverseIndex, revI, finProdFinEquiv, Fin.divNat, Fin.modNat, Fin.rev]
def mBasisCoordinateTransposeCircuit (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp [.wire ((List.range (cFix L es h + 2 ^ es.sum * L)).map fun o =>
      if o < cFix L es h then o else cFix L es h + revI L (o - cFix L es h))]
    (pcomp (mBcCore L es h) [.wire ((List.range (2 ^ es.sum * L)).map (revI L))])
theorem mBasisCoordinateTransposeCircuit_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) :
    PRep (mBasisCoordinateTransposeCircuit L es h) (basisCoordinateTransposeCircuit R L es h hh)
      (en (BasisCoordinateFixed L es h ⊕ Fin (2 ^ es.sum * L))) (en (Fin (2 ^ es.sum * L))) := by
  unfold mBasisCoordinateTransposeCircuit basisCoordinateTransposeCircuit
  refine rep_comp (rep_wire_map' _ _ _ (fun o => if o < cFix L es h then o else cFix L es h + revI L (o - cFix L es h)) _ (by rfl) ?_)
    (rep_comp (mBcCore_rep L es h) (rep_wire_map' _ _ _ (revI L) _ (by rfl) ?_))
  · rintro (p | t)
    · have hp : (en (BasisCoordinateFixed L es h) p).val < cFix L es h := (en _ p).isLt
      have e1 : (en (BasisCoordinateFixed L es h ⊕ Fin (2 ^ es.sum * L)) (.inl p)).val =
          (en (BasisCoordinateFixed L es h) p).val := rfl
      rw [e1, if_pos hp]
      try rfl
    · have e1 : (en (BasisCoordinateFixed L es h ⊕ Fin (2 ^ es.sum * L)) (.inr t)).val =
          cFix L es h + t.val := rfl
      rw [e1, if_neg (by omega), Nat.add_sub_cancel_left]
      (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
      simp only [card_fixed, reverseIndex_val]
  · intro t
    (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
    rw [reverseIndex_val]
def mBasisCoordinateBlockTranspose (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp [.wire (List.range (cFix L es h + 2 ^ es.sum * L))]
    (pcomp (mBasisCoordinateTransposeCircuit L es h) [.wire (List.range (2 ^ es.sum * L))])
theorem mBasisCoordinateBlockTranspose_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) :
    PRep (mBasisCoordinateBlockTranspose L es h) (basisCoordinateBlockTranspose R L es h hh)
      (en (BasisCoordinateFixed L es h ⊕ Block (2 ^ es.sum) L)) (en (Block (2 ^ es.sum) L)) := by
  unfold mBasisCoordinateBlockTranspose basisCoordinateBlockTranspose
  refine rep_comp (rep_wire_range _ _ _ _ (by rfl) ?_)
    (rep_comp (mBasisCoordinateTransposeCircuit_rep R L es h hh) (rep_wire_range _ _ _ _ (by rfl) ?_))
  · rintro (p | t)
    · (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
    · (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
      simp only [card_fin]
      congr 1
      simp only [finProdFinEquiv_symm_apply]
      erw [en_pair]
      simp only [card_fin, Fin.coe_divNat, Fin.coe_modNat, en_fin]
      exact Nat.div_add_mod' _ _
  · rintro ⟨i, j⟩
    (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
    simp [finProdFinEquiv] <;> ring
def mBasisPrefixTransposeStage (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  ppair [.wire (List.range (cPar L es))]
    (pcomp [.wire ((List.range (cFix L es h + 2 ^ es.sum * L)).map (selT L es h))]
      (mBasisCoordinateBlockTranspose L es h))
theorem mBasisPrefixTransposeStage_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    PRep (mBasisPrefixTransposeStage L es h) (basisPrefixTransposeStage R L es h hh)
      (en (BasisEvaluationInput L es)) (en (BasisEvaluationInput L es)) := by
  unfold mBasisPrefixTransposeStage basisPrefixTransposeStage
  exact rep_pair (rep_wire_range _ _ _ _ (by rw [card_params]) (fun o => rfl))
    (rep_comp (rep_wire_map' _ _ _ (selT L es h) _ (by rfl) (selT_spec L es h hh))
      (mBasisCoordinateBlockTranspose_rep R L es h hh))
def mBasisPrefixTransposeState (L : ℕ) (es : List ℕ) : ℕ → List Instr
  | 0 => [.wire (List.range (cPar L es + 2 ^ es.sum * L))]
  | k + 1 => pcomp (mBasisPrefixTransposeState L es k) (mBasisPrefixTransposeStage L es k)
theorem mBasisPrefixTransposeState_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) :
    ∀ (k : ℕ) (hk : k ≤ es.sum),
      PRep (mBasisPrefixTransposeState L es k) (basisPrefixTransposeState R L es k hk)
        (en (BasisEvaluationInput L es)) (en (BasisEvaluationInput L es))
  | 0, _ => rep_wire_range _ _ _ _ (by rw [card_sum, card_params]; rfl) (fun o => rfl)
  | k + 1, hk => rep_comp (mBasisPrefixTransposeState_rep R L es k (by omega))
      (mBasisPrefixTransposeStage_rep R L es k (by omega))
def mBasisPrefixTransposeCircuit (L : ℕ) (es : List ℕ) (k : ℕ) : List Instr :=
  pcomp (mBasisPrefixTransposeState L es k)
    [.wire ((List.range (2 ^ es.sum * L)).map (cPar L es + ·))]
theorem mBasisPrefixTransposeCircuit_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (k : ℕ)
    (hk : k ≤ es.sum) :
    PRep (mBasisPrefixTransposeCircuit L es k) (basisPrefixTransposeCircuit R L es k hk)
      (en (BasisEvaluationInput L es)) (en (Block (2 ^ es.sum) L)) := by
  unfold mBasisPrefixTransposeCircuit basisPrefixTransposeCircuit
  exact rep_comp (mBasisPrefixTransposeState_rep R L es k hk)
    (rep_wire_map' _ _ _ (cPar L es + ·) _ (by rfl) (fun o => by rw [en_inr, card_params]))
def mBasisMomentHankelStage (L : ℕ) (es : List ℕ) : List Instr :=
  ppair [.wire (List.range (cPar L es))]
    (pcomp [.wire ((List.range (2 ^ es.sum + 2 ^ es.sum * L)).map fun o =>
        if o < 2 ^ es.sum then o else cPar L es + (o - 2 ^ es.sum))]
      (mTruncatedHankelCircuit (2 ^ es.sum) L))
theorem mBasisMomentHankelStage_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) :
    PRep (mBasisMomentHankelStage L es) (basisMomentHankelStage R L es)
      (en (BasisEvaluationInput L es)) (en (BasisEvaluationInput L es)) := by
  unfold mBasisMomentHankelStage basisMomentHankelStage
  refine rep_pair (rep_wire_range _ _ _ _ (by rw [card_params]) (fun o => rfl))
    (rep_comp (rep_wire_map' _ _ _ (fun o => if o < 2 ^ es.sum then o else cPar L es + (o - 2 ^ es.sum)) _ (by rfl) ?_) (mTruncatedHankelCircuit_rep _ L))
  rintro (i | p)
  · have e1 : (en (Fin (2 ^ es.sum) ⊕ (Fin (2 ^ es.sum) × Fin L)) (.inl i)).val = i.val := rfl
    rw [e1, if_pos i.isLt]
    try rfl
  · have e1 : (en (Fin (2 ^ es.sum) ⊕ (Fin (2 ^ es.sum) × Fin L)) (.inr p)).val =
        2 ^ es.sum + (en (Block (2 ^ es.sum) L) p).val := rfl
    rw [e1, if_neg (by omega), Nat.add_sub_cancel_left]
    (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
    rw [card_params]
def mBasisMomentBlockCircuit (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp (mBasisMomentHankelStage L es) (mBasisPrefixTransposeCircuit L es h)
theorem mBasisMomentBlockCircuit_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h ≤ es.sum) :
    PRep (mBasisMomentBlockCircuit L es h) (basisMomentBlockCircuit R L es h hh)
      (en (BasisEvaluationInput L es)) (en (Block (2 ^ es.sum) L)) :=
  rep_comp (mBasisMomentHankelStage_rep R L es) (mBasisPrefixTransposeCircuit_rep R L es h hh)
theorem sig_lt_iff (L : ℕ) (es : List ℕ) (j h : ℕ) (γ : BasisMomentIndex es j) (l : Fin L) :
    sigOff L es j + (MixedRadix.encode (basisMomentRadices es j) γ.1 * L + l.val) <
      sigOff L es h ↔ j < h := by
  constructor
  · intro hlt
    by_contra hj
    have := sigOff_mono L es (show h ≤ j by omega)
    omega
  · intro hj
    have h1 := sig_code_lt L es j γ l
    have h2 := sigOff_mono L es (show j + 1 ≤ h by omega)
    omega
def mPreviousEvaluationDataCircuit (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  mPartialWire (cOrig es + sigOff L es h) ((List.range (cPar L es)).map fun o =>
    if o < 2 ^ es.sum then o
    else if o - 2 ^ es.sum < sigOff L es h then cOrig es + (o - 2 ^ es.sum)
    else cOrig es + sigOff L es h)
theorem mPreviousEvaluationDataCircuit_rep (L : ℕ) (es : List ℕ) (h : ℕ) :
    PRep (mPreviousEvaluationDataCircuit L es h) (previousEvaluationDataCircuit L es h)
      (en (BasisPreparationInput L es h)) (en (BasisEvaluationParameters L es)) := by
  unfold mPreviousEvaluationDataCircuit previousEvaluationDataCircuit
  rw [← card_prep]
  refine rep_partialWire_map (I := BasisPreparationInput L es h)
    (O := BasisEvaluationParameters L es) _ _ _ (by rw [card_params]) ?_
  rintro (a | ⟨j, γ, l⟩)
  · have e1 : (en (BasisEvaluationParameters L es) (.inl a)).val = a.val := rfl
    rw [e1, if_pos a.isLt]
    try rfl
  · have hiff := sig_lt_iff L es j.val h γ l
    have e1 : (en (BasisEvaluationParameters L es) (.inr ⟨j, (γ, l)⟩)).val = 2 ^ es.sum +
        (sigOff L es j.val + (MixedRadix.encode (basisMomentRadices es j.val) γ.1 * L + l.val)) := by
      rw [en_inr, en_sig]; rfl
    rw [e1, if_neg (by omega), Nat.add_sub_cancel_left]
    by_cases hj : j.val < h
    · rw [if_pos (hiff.mpr hj)]
      simp only [hj, ↓reduceDIte, Option.elim]
      (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
      simp only [en_sig, card_orig]
      try rfl
    · rw [if_neg (fun hc => hj (hiff.mp hc))]
      simp only [hj, ↓reduceDIte, Option.elim]
theorem aps_last (L : ℕ) (es : List ℕ) (h : ℕ) (hlt : h < h + 1)
    (x : BasisMomentIndex es h × Fin L) :
    appendPreparationSelect L es h (.inr ⟨⟨h, hlt⟩, x⟩) = .inr x := by
  unfold appendPreparationSelect
  dsimp only
  rw [dif_neg (lt_irrefl h)]
def mAppendPreparationCircuit (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  [.wire (List.range (cOrig es + sigOff L es (h + 1)))]
theorem mAppendPreparationCircuit_rep (L : ℕ) (es : List ℕ) (h : ℕ) :
    PRep (mAppendPreparationCircuit L es h) (appendPreparationCircuit L es h)
      (en (BasisPreparationInput L es h ⊕ (BasisMomentIndex es h × Fin L)))
      (en (BasisPreparationInput L es (h + 1))) := by
  unfold mAppendPreparationCircuit appendPreparationCircuit
  refine rep_wire_range _ _ _ _ (by rw [card_prep]) ?_
  rintro (a | ⟨⟨j, hj1⟩, γ, l⟩)
  · rfl
  · by_cases hj : j < h
    · have e : appendPreparationSelect L es h (.inr ⟨⟨j, hj1⟩, (γ, l)⟩) =
          .inl (.inr ⟨⟨j, hj⟩, (γ, l)⟩) := by
        unfold appendPreparationSelect; dsimp only; rw [dif_pos hj]
      rw [e]
      (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
      rw [en_sig, en_sig]
    · obtain rfl : j = h := by omega
      rw [aps_last]
      rw [en_inr, en_mil, en_inr, en_sig]
      simp only [card_orig, card_prep]
      omega
def cBI (es : List ℕ) (h : ℕ) : ℕ := MixedRadix.capacity (basisMomentBlockRadices es h)
def mBasisMomentBlockFromMemory (L : ℕ) (es : List ℕ) (h : ℕ) (β : List ℕ) : List Instr :=
  pcomp (ppair (mPreviousEvaluationDataCircuit L es h)
      (pcomp [.wire (List.range (cOrig es))] (mSeed L es h β)))
    (mBasisMomentBlockCircuit L es h)
theorem mBasisMomentBlockFromMemory_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) (β : BasisMomentBlockIndex es h) :
    PRep (mBasisMomentBlockFromMemory L es h β.1) (basisMomentBlockFromMemory R L es h hh β)
      (en (BasisPreparationInput L es h)) (en (Block (2 ^ es.sum) L)) := by
  unfold mBasisMomentBlockFromMemory basisMomentBlockFromMemory
  exact rep_comp (rep_pair (mPreviousEvaluationDataCircuit_rep L es h)
      (rep_comp (rep_wire_range _ _ _ _ (by rfl) (fun o => rfl)) (mSeed_rep R L es h hh β)))
    (mBasisMomentBlockCircuit_rep R L es h hh.le)
def arrT (L : ℕ) (es : List ℕ) (h : ℕ) (o : ℕ) : ℕ :=
  MixedRadix.encode (basisMomentBlockRadices es h)
      (splitMomentDigits (chainRadices es h)
        (MixedRadix.digits (basisMomentRadices es h) (o / L))).2 * (2 ^ es.sum * L) +
    (MixedRadix.encode (chainRadices es h)
      (splitMomentDigits (chainRadices es h)
        (MixedRadix.digits (basisMomentRadices es h) (o / L))).1 * L + o % L)
theorem localColumn_val (es : List ℕ) (h : ℕ) (hh : h < es.sum) (γ : BasisMomentIndex es h) :
    (basisMomentLocalColumn es h hh γ).val =
      MixedRadix.encode (chainRadices es h) (basisMomentLocalDigits es h γ) := rfl
def mBasisMomentArrayCircuit (L : ℕ) (es : List ℕ) (h : ℕ) : List Instr :=
  pcomp (pbundle ((List.range (cBI es h)).map fun k =>
      mBasisMomentBlockFromMemory L es h (MixedRadix.digits (basisMomentBlockRadices es h) k)))
    [.wire ((List.range (cMI es h * L)).map (arrT L es h))]
theorem mBasisMomentArrayCircuit_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) (h : ℕ)
    (hh : h < es.sum) :
    PRep (mBasisMomentArrayCircuit L es h) (basisMomentArrayCircuit R L es h hh)
      (en (BasisPreparationInput L es h)) (en (BasisMomentIndex es h × Fin L)) := by
  unfold mBasisMomentArrayCircuit basisMomentArrayCircuit
  refine rep_comp (rep_bundle' (eO := en (Block (2 ^ es.sum) L)) (en (BasisMomentBlockIndex es h)) _ _ rfl (fun β => ?_))
    (rep_wire_map' _ _ _ (arrT L es h) _ (by rfl) ?_)
  · have hv : MixedRadix.digits (basisMomentBlockRadices es h)
        (en (BasisMomentBlockIndex es h) β).val = β.1 := by
      rw [en_digitBox]
      exact MixedRadix.digits_encode _ _ ((mem_digitBox_iff _ _).mp β.2)
    show PRep (mBasisMomentBlockFromMemory L es h _) _ _ _
    rw [hv]
    exact mBasisMomentBlockFromMemory_rep R L es h hh β
  · rintro ⟨γ, l⟩
    have hl := l.isLt
    have e := divmod_pair (i := MixedRadix.encode (basisMomentRadices es h) γ.1) hl
    have hd : MixedRadix.digits (basisMomentRadices es h)
        (MixedRadix.encode (basisMomentRadices es h) γ.1) = γ.1 :=
      MixedRadix.digits_encode _ _ ((mem_digitBox_iff _ _).mp γ.2)
    rw [en_mil, eProd_val]
    unfold arrT
    rw [e.1, e.2, hd, en_pair]
    rfl
def mPrepareBasisMoments (L : ℕ) (es : List ℕ) : ℕ → List Instr
  | 0 => ppair [.wire (List.range (cOrig es))]
      [.const 0 (HasEnum.card (BasisPastMoments L es 0))]
  | k + 1 => pcomp (mPrepareBasisMoments L es k)
      (pcomp (ppair [.wire (List.range (cOrig es + sigOff L es k))] (mBasisMomentArrayCircuit L es k))
        (mAppendPreparationCircuit L es k))
theorem mPrepareBasisMoments_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) :
    ∀ (k : ℕ) (hk : k ≤ es.sum),
      PRep (mPrepareBasisMoments L es k) (prepareBasisMoments R L es k hk)
        (en (BasisOriginalInput es)) (en (BasisPreparationInput L es k))
  | 0, _ => rep_pair (rep_wire_range _ _ _ _ (by rfl) (fun o => rfl)) (PRep.zero _ _)
  | k + 1, hk => rep_comp (mPrepareBasisMoments_rep R L es k (by omega))
      (rep_comp (rep_pair (rep_wire_range _ _ _ _ (by rw [card_prep]) (fun o => rfl))
        (mBasisMomentArrayCircuit_rep R L es k (by omega)))
        (mAppendPreparationCircuit_rep L es k))
def mTwoPassCircuit (L : ℕ) (es : List ℕ) : List Instr :=
  pcomp (ppair (pcomp [.wire (List.range (cOrig es))] (mPrepareBasisMoments L es es.sum))
      [.wire ((List.range (2 ^ es.sum * L)).map (cOrig es + ·))])
    (pcomp [.wire ((List.range (cPar L es + 2 ^ es.sum * L)).map fun o =>
        if o < 2 ^ es.sum then o else es.length * 2 ^ es.sum + o)]
      (mBasisEvaluationCircuit L es es.sum))
theorem mTwoPassCircuit_rep (R : Type) [CommRing R] (L : ℕ) (es : List ℕ) :
    PRep (mTwoPassCircuit L es) (twoPassCircuit R L es)
      (en (BasisOriginalInput es ⊕ Hensel.Block (2 ^ es.sum) L))
      (en (Hensel.Block (2 ^ es.sum) L)) := by
  unfold mTwoPassCircuit twoPassCircuit
  refine rep_comp (rep_pair (rep_comp (rep_wire_range _ _ _ _ (by rfl) (fun o => rfl))
      (mPrepareBasisMoments_rep R L es es.sum le_rfl))
      (rep_wire_map' _ _ _ (cOrig es + ·) _ (by rfl) (fun o => by rw [en_inr]; rfl)))
    (rep_comp (rep_wire_map' _ _ _ (fun o => if o < 2 ^ es.sum then o else es.length * 2 ^ es.sum + o) _ (by rw [card_sum, card_params]; rfl) ?_)
      (mBasisEvaluationCircuit_rep R L es es.sum le_rfl))
  rintro ((a | M) | p)
  · have e1 : (en (BasisEvaluationInput L es) (.inl (.inl a))).val = a.val := rfl
    rw [e1, if_pos a.isLt]
    try rfl
  · have e1 : (en (BasisEvaluationInput L es) (.inl (.inr M))).val =
        2 ^ es.sum + (en (BasisPastMoments L es es.sum) M).val := rfl
    rw [e1, if_neg (by omega)]
    simp only [twoPassInputAdapter]
    (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
    simp only [card_orig, cOrig]
    omega
  · have e1 : (en (BasisEvaluationInput L es) (.inr p)).val =
        cPar L es + (en (Block (2 ^ es.sum) L) p).val := by rw [en_inr, card_params]
    rw [e1, if_neg (by unfold cPar; omega)]
    simp only [twoPassInputAdapter]
    (simp only [en_inl, en_inr, en_pair, en_fin, en_digitBox,
  Sum.elim_inl, Sum.elim_inr, Option.elim, Fin.lastCases_castSucc, Fin.lastCases_last,
  Sum.map_inl, Sum.map_inr, id_eq, Equiv.apply_symm_apply, eSum_inl_val, eSum_inr_val, eProd_val])
    simp only [card_prep, cPar, cOrig]
    omega
end AlmostLinearModComp.Composition.M
end
section
namespace AlmostLinear
open Polynomial Matrix DivisionFree DivisionFree.PolynomialArithmetic Hensel
universe u
variable {R : Type u} [CommRing R]
abbrev DyadicCompositionInput (n : ℕ) := Fin n ⊕ (Fin n ⊕ Fin n)
noncomputable def dyadicCompositionPrepare (es : List ℕ) :
    Circuit (DyadicCompositionInput (2 ^ es.sum))
      (BasisOriginalInput es ⊕ Block (2 ^ es.sum) (digitPrecision (dyadicRadices es))) :=
  .pair
    (.pair (.wire Sum.inl)
      (.comp (.wire (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))))
        (.comp (digitTargetsCircuit.{u} (2 ^ es.sum) es)
          (.wire fun p => (Fin.cast (dyadicRadices_length es).symm p.1, p.2)))))
    (.comp (.wire (fun i => Sum.inr (Sum.inr i))) (sourceCircuit es))
theorem dyadicCompositionPrepare_eval (es : List ℕ)
    (a b g : Fin (2 ^ es.sum) → R) :
    (dyadicCompositionPrepare.{u} es).eval (Sum.elim a (Sum.elim b g)) =
      Sum.elim
        (Sum.elim a (fun p =>
          (digitTargetsCircuit.{u} (2 ^ es.sum) es).eval (Sum.elim a b)
            (Fin.cast (dyadicRadices_length es).symm p.1, p.2)))
        ((sourceCircuit es).eval g) := by
  simp only [dyadicCompositionPrepare, Circuit.eval_pair_function,
    Circuit.eval_comp_function, Circuit.eval_wire_function]
  rfl
theorem dyadicCompositionPrepare_cost (es : List ℕ) :
    (dyadicCompositionPrepare.{u} es).cost =
      (digitTargetsCircuit.{u} (2 ^ es.sum) es).cost := by
  simp only [dyadicCompositionPrepare, Circuit.pair_cost, Circuit.comp_cost,
    Circuit.wire_cost, sourceCircuit_cost, Nat.zero_add, Nat.add_zero]
theorem dyadicCompositionPrepare_constantBits (es : List ℕ) :
    (dyadicCompositionPrepare.{u} es).constantBits =
      (digitTargetsCircuit.{u} (2 ^ es.sum) es).constantBits := by
  simp only [dyadicCompositionPrepare, Circuit.constantBits,
    sourceCircuit_constantBits, Nat.zero_add, Nat.add_zero]
noncomputable def dyadicCompositionCircuit (R : Type u) [CommRing R] (es : List ℕ) :
    Circuit (DyadicCompositionInput (2 ^ es.sum)) (Fin (2 ^ es.sum)) :=
  .comp (dyadicCompositionPrepare.{u} es)
    (.comp (twoPassCircuit R (digitPrecision (dyadicRadices es)) es)
      (.wire fun i =>
        (i, ⟨digitDegree (dyadicRadices es), digitDegree_lt_precision _⟩)))
theorem dyadicCompositionCircuit_cost (es : List ℕ) :
    (dyadicCompositionCircuit R es).cost =
      (digitTargetsCircuit.{u} (2 ^ es.sum) es).cost +
        (twoPassCircuit R (digitPrecision (dyadicRadices es)) es).cost := by
  simp only [dyadicCompositionCircuit, Circuit.comp_cost,
    dyadicCompositionPrepare_cost, Circuit.wire_cost, Nat.add_zero]
theorem dyadicCompositionCircuit_constantBits (es : List ℕ) :
    (dyadicCompositionCircuit R es).constantBits =
      (digitTargetsCircuit.{u} (2 ^ es.sum) es).constantBits +
        (twoPassCircuit R (digitPrecision (dyadicRadices es)) es).constantBits := by
  simp only [dyadicCompositionCircuit, Circuit.comp_constantBits,
    dyadicCompositionPrepare_constantBits, Circuit.constantBits, Nat.add_zero]
theorem dyadicCompositionCircuit_correct (es : List ℕ)
    (a b g : Fin (2 ^ es.sum) → R) :
    vectorPolynomial (2 ^ es.sum)
      ((dyadicCompositionCircuit R es).eval (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial (2 ^ es.sum) a)
        (vectorPolynomial (2 ^ es.sum) b) (vectorPolynomial (2 ^ es.sum) g) := by
  let targets := (digitTargetsCircuit.{u} (2 ^ es.sum) es).eval (Sum.elim a b)
  let original : BasisOriginalInput es → R :=
    Sum.elim a (fun p => targets (Fin.cast (dyadicRadices_length es).symm p.1, p.2))
  let src := (sourceCircuit es).eval g
  let out := (twoPassCircuit R (digitPrecision (dyadicRadices es)) es).eval
    (Sum.elim original src)
  let bs : Fin (dyadicRadices es).length → R[X] :=
    fun i => vectorPolynomial (2 ^ es.sum) (fun j => targets (i, j))
  have hb : ∀ j, AdjoinRoot.mk (monicPolynomial (2 ^ es.sum) a) (bs j) =
      AdjoinRoot.mk (monicPolynomial (2 ^ es.sum) a)
        (vectorPolynomial (2 ^ es.sum) b) ^ finiteWeight (dyadicRadices es) j :=
    digitTargetsCircuit_correct (2 ^ es.sum) es a b
  have hout : quotientBlock out =
      digitBasisMatrix (2 ^ es.sum) (digitPrecision (dyadicRadices es))
        (dyadicRadices es) a bs *ᵥ quotientBlock src := by
    have hp := twoPassCircuit_correct (digitPrecision (dyadicRadices es))
      (by unfold digitPrecision; omega) es original src
    simpa only [original, bs, out, Sum.elim_inl, Sum.elim_inr, Fin.cast_cast,
      Fin.cast_eq_self] using hp
  have hp := sourceCircuit_basisExtraction es a (vectorPolynomial (2 ^ es.sum) b)
    bs g out hb hout
  simpa only [dyadicCompositionCircuit, Circuit.eval_comp_function,
    Circuit.eval_wire_function, dyadicCompositionPrepare_eval, out, original,
    src, targets] using hp
end AlmostLinear
end
section
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic
universe u
noncomputable def basisMomentSeedCostBound (R : Type u) [CommRing R] (L : ℕ) (es : List ℕ) : ℕ :=
  (es.length + 1) * 2 ^ es.sum +
    (L + (fastMultiplier.{u} L).cost) *
      ((fastSeriesInverse.{u} (2 ^ es.sum)).cost +
        (es.sum + 2 * (es.length + 1)) *
          (3 * (fastFullMultiplier.{u} (2 ^ es.sum)).cost + 2 * 2 ^ es.sum))
noncomputable def basisMomentHankelCostBound (R : Type u) [CommRing R] (L : ℕ) (es : List ℕ) : ℕ :=
  (L + (fastMultiplier.{u} L).cost) *
    ((fastSeriesInverse.{u} (2 ^ es.sum)).cost +
      (fastMultiplier.{u} (2 ^ es.sum)).cost)
def basisMomentPrefixCostBound (L : ℕ) (es : List ℕ) : ℕ :=
  7 * basisStepCostBound L es + 2 ^ es.sum * L
noncomputable def basisMomentArrayCostBound (R : Type u) [CommRing R] (L : ℕ) (es : List ℕ) : ℕ :=
  3 * 2 ^ es.length *
    (basisMomentSeedCostBound R L es + basisMomentHankelCostBound R L es +
      es.sum * basisMomentPrefixCostBound L es)
theorem basisMomentArrayCircuit_cost_le_bound (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (h : ℕ) (hh : h < es.sum) :
    (basisMomentArrayCircuit R L es h hh).cost ≤ basisMomentArrayCostBound R L es := by
  rw [basisMomentArrayCircuit_cost]
  calc
    _ ≤ ∑ β : BasisMomentBlockIndex es h,
        (basisMomentSeedCostBound R L es + basisMomentHankelCostBound R L es +
          es.sum * basisMomentPrefixCostBound L es) := by
      apply Finset.sum_le_sum
      intro β hβ
      have hseed := basisMomentSeedCircuit_cost_le R L es h hh β
      have hblock := basisMomentBlockCircuit_cost_le R L es h hh.le
      calc
        _ = (basisMomentSeedCircuit R L es h hh β).cost +
            (basisMomentBlockCircuit R L es h hh.le).cost := rfl
        _ ≤ basisMomentSeedCostBound R L es + basisMomentHankelCostBound R L es +
            h * basisMomentPrefixCostBound L es := by
          simpa [basisMomentSeedCostBound, basisMomentHankelCostBound,
            basisMomentPrefixCostBound, Nat.add_assoc] using Nat.add_le_add hseed hblock
        _ ≤ basisMomentSeedCostBound R L es + basisMomentHankelCostBound R L es +
            es.sum * basisMomentPrefixCostBound L es := by
          gcongr
    _ = basisMomentArrayCostBound R L es := by
      rw [Finset.sum_const, Finset.card_univ, basisMomentBlockIndex_card es h hh]
      simp [basisMomentArrayCostBound, smul_eq_mul]
theorem prepareBasisMoments_cost_le (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) (k : ℕ) (hk : k ≤ es.sum) :
    (prepareBasisMoments R L es k hk).cost ≤ k * basisMomentArrayCostBound R L es := by
  induction k with
  | zero => simp [prepareBasisMoments]
  | succ k ih =>
      rw [prepareBasisMoments_cost_succ]
      calc
        _ ≤ k * basisMomentArrayCostBound R L es + basisMomentArrayCostBound R L es :=
          Nat.add_le_add (ih (by omega))
            (basisMomentArrayCircuit_cost_le_bound R L es k (by omega))
        _ = (k + 1) * basisMomentArrayCostBound R L es := by ring
theorem twoPassCircuit_cost_le_bound (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) :
    (twoPassCircuit R L es).cost ≤
      es.sum * (basisMomentArrayCostBound R L es + basisStepCostBound L es) := by
  rw [twoPassCircuit_cost]
  calc
    _ ≤ es.sum * basisMomentArrayCostBound R L es +
        es.sum * basisStepCostBound L es :=
      Nat.add_le_add (prepareBasisMoments_cost_le R L es es.sum le_rfl)
        (basisEvaluationCircuit_cost_le R L es es.sum le_rfl)
    _ = es.sum * (basisMomentArrayCostBound R L es + basisStepCostBound L es) := by ring
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic
universe u
variable {R : Type u} [CommRing R]
def castCompositionCircuit {n N : ℕ} (h : n = N)
    (C : Circuit (CompositionInput n) (Fin n)) :
    Circuit (CompositionInput N) (Fin N) := h ▸ C
theorem castCompositionCircuit_cost {n N : ℕ} (h : n = N)
    (C : Circuit (CompositionInput n) (Fin n)) :
    (castCompositionCircuit h C).cost = C.cost := by
  subst N
  rfl
theorem castCompositionCircuit_constantBits {n N : ℕ} (h : n = N)
    (C : Circuit (CompositionInput n) (Fin n)) :
    (castCompositionCircuit h C).constantBits = C.constantBits := by
  subst N
  rfl
theorem castCompositionCircuit_correct {n N : ℕ} (h : n = N)
    (C : Circuit (CompositionInput n) (Fin n))
    (hC : ∀ a b g : Fin n → R,
      vectorPolynomial n (C.eval (Sum.elim a (Sum.elim b g))) =
        modularComposition (monicPolynomial n a) (vectorPolynomial n b) (vectorPolynomial n g))
    (a b g : Fin N → R) :
    vectorPolynomial N ((castCompositionCircuit h C).eval (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial N a) (vectorPolynomial N b) (vectorPolynomial N g) := by
  subst N
  exact hC a b g
def compositionExponents (k : ℕ) : List ℕ :=
  balancedExponents k (balancedParameterCount k)
@[simp] theorem compositionExponents_sum (k : ℕ) : (compositionExponents k).sum = k :=
  balancedExponents_sum k (balancedParameterCount k)
@[simp] theorem compositionExponents_length (k : ℕ) :
    (compositionExponents k).length = balancedParameterCount k :=
  balancedExponents_length k (balancedParameterCount k) (balancedParameterCount_pos k)
noncomputable def balancedCompositionCircuit (R : Type u) [CommRing R] (k : ℕ) :
    Circuit (CompositionInput (2 ^ k)) (Fin (2 ^ k)) :=
  castCompositionCircuit (congrArg (fun j => 2 ^ j) (compositionExponents_sum k))
    (dyadicCompositionCircuit R (compositionExponents k))
theorem balancedCompositionCircuit_cost (k : ℕ) :
    (balancedCompositionCircuit R k).cost =
      (dyadicCompositionCircuit R (compositionExponents k)).cost :=
  castCompositionCircuit_cost _ _
theorem balancedCompositionCircuit_constantBits (k : ℕ) :
    (balancedCompositionCircuit R k).constantBits =
      (dyadicCompositionCircuit R (compositionExponents k)).constantBits :=
  castCompositionCircuit_constantBits _ _
theorem balancedCompositionCircuit_correct (k : ℕ) (a b g : Fin (2 ^ k) → R) :
    vectorPolynomial (2 ^ k)
      ((balancedCompositionCircuit R k).eval (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial (2 ^ k) a)
        (vectorPolynomial (2 ^ k) b) (vectorPolynomial (2 ^ k) g) := by
  apply castCompositionCircuit_correct
  exact dyadicCompositionCircuit_correct (compositionExponents k)
noncomputable def modularCompositionCircuit (R : Type u) [CommRing R] (n : ℕ) :
    Circuit (CompositionInput n) (Fin n) :=
  powerOfTwoCompositionCircuit.{u} n (balancedCompositionCircuit R (Nat.clog 2 n))
theorem modularCompositionCircuit_correct (n : ℕ) (a b g : Fin n → R) :
    vectorPolynomial n
      ((modularCompositionCircuit R n).eval (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial n a) (vectorPolynomial n b) (vectorPolynomial n g) :=
  powerOfTwoCompositionCircuit_correct n _
    (balancedCompositionCircuit_correct (Nat.clog 2 n)) a b g
theorem modularCompositionCircuit_polynomial_correct
    (F inner outer : R[X]) (hF : F.Monic)
    (hinner : inner.degree < (F.natDegree : WithBot ℕ))
    (houter : outer.degree < (F.natDegree : WithBot ℕ)) :
    vectorPolynomial F.natDegree ((modularCompositionCircuit R F.natDegree).eval
      (Sum.elim (fun i => F.coeff i.val)
        (Sum.elim (fun i => inner.coeff i.val) (fun i => outer.coeff i.val)))) =
      modularComposition F inner outer :=
  powerOfTwoCompositionCircuit_polynomial_correct F inner outer hF hinner houter _
    (balancedCompositionCircuit_correct (Nat.clog 2 F.natDegree))
theorem modularCompositionCircuit_cost_le (n : ℕ) :
    (modularCompositionCircuit R n).cost ≤
      (balancedCompositionCircuit R (Nat.clog 2 n)).cost +
        (fastSeriesInverse.{u} n).cost + 2 * (fastMultiplier.{u} n).cost + 2 * n :=
  powerOfTwoCompositionCircuit_cost_le n _
theorem modularCompositionCircuit_constantBits_le (n : ℕ) :
    (modularCompositionCircuit R n).constantBits ≤
      (balancedCompositionCircuit R (Nat.clog 2 n)).constantBits +
        (monicReductionCircuit.{u} n).constantBits :=
  powerOfTwoCompositionCircuit_constantBits_le n _
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic
universe u
variable (R S : Type u) [CommRing R] [CommRing S]
theorem preparedFactorProduct_ring_independent {P : Type} [Fintype P]
    (n : ℕ) (selectData : (Fin n ⊕ Fin n) → P) (fs : List (Fin n → P)) :
    preparedFactorProduct R n selectData fs = preparedFactorProduct S n selectData fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
      simp only [preparedFactorProduct, ih]
      rfl
theorem dyadicProductCircuit_ring_independent (n d : ℕ) (r ε : Fin d → ℕ) :
    dyadicProductCircuit R n d r ε = dyadicProductCircuit S n d r ε := by
  simp only [dyadicProductCircuit, preparedDyadicProduct,
    preparedFactorProduct_ring_independent R S]
theorem basisMomentSeedCircuit_ring_independent (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) (β : BasisMomentBlockIndex es h) :
    basisMomentSeedCircuit R L es h hh β = basisMomentSeedCircuit S L es h hh β := by
  simp only [basisMomentSeedCircuit,
    dyadicProductCircuit_ring_independent (TruncatedRing R L) (TruncatedRing S L)]
theorem basisCoordinateBlockTranspose_ring_independent (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) :
    basisCoordinateBlockTranspose R L es h hh = basisCoordinateBlockTranspose S L es h hh := by
  rfl
theorem basisPrefixTransposeStage_ring_independent (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) :
    basisPrefixTransposeStage R L es h hh = basisPrefixTransposeStage S L es h hh := by
  simp only [basisPrefixTransposeStage, basisCoordinateBlockTranspose_ring_independent R S]
theorem basisPrefixTransposeState_ring_independent (L : ℕ) (es : List ℕ)
    (k : ℕ) (hk : k ≤ es.sum) :
    basisPrefixTransposeState R L es k hk = basisPrefixTransposeState S L es k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [basisPrefixTransposeState, ih,
        basisPrefixTransposeStage_ring_independent R S]
theorem basisPrefixTransposeCircuit_ring_independent (L : ℕ) (es : List ℕ)
    (k : ℕ) (hk : k ≤ es.sum) :
    basisPrefixTransposeCircuit R L es k hk = basisPrefixTransposeCircuit S L es k hk := by
  simp only [basisPrefixTransposeCircuit, basisPrefixTransposeState_ring_independent R S]
theorem basisMomentBlockCircuit_ring_independent (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h ≤ es.sum) :
    basisMomentBlockCircuit R L es h hh = basisMomentBlockCircuit S L es h hh := by
  simp only [basisMomentBlockCircuit, basisPrefixTransposeCircuit_ring_independent R S]
  rfl
theorem basisMomentBlockFromMemory_ring_independent (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) (β : BasisMomentBlockIndex es h) :
    basisMomentBlockFromMemory R L es h hh β = basisMomentBlockFromMemory S L es h hh β := by
  simp only [basisMomentBlockFromMemory, basisMomentSeedCircuit_ring_independent R S,
    basisMomentBlockCircuit_ring_independent R S]
theorem basisMomentArrayCircuit_ring_independent (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) :
    basisMomentArrayCircuit R L es h hh = basisMomentArrayCircuit S L es h hh := by
  have hf : basisMomentBlockFromMemory R L es h hh = basisMomentBlockFromMemory S L es h hh := by
    funext β
    exact basisMomentBlockFromMemory_ring_independent R S L es h hh β
  simp only [basisMomentArrayCircuit, hf]
theorem prepareBasisMoments_ring_independent (L : ℕ) (es : List ℕ)
    (k : ℕ) (hk : k ≤ es.sum) :
    prepareBasisMoments R L es k hk = prepareBasisMoments S L es k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [prepareBasisMoments, ih, basisMomentArrayCircuit_ring_independent R S]
theorem basisEvaluationStage_ring_independent (L : ℕ) (es : List ℕ)
    (h : ℕ) (hh : h < es.sum) :
    basisEvaluationStage R L es h hh = basisEvaluationStage S L es h hh := by
  rfl
theorem basisEvaluationState_ring_independent (L : ℕ) (es : List ℕ)
    (k : ℕ) (hk : k ≤ es.sum) :
    basisEvaluationState R L es k hk = basisEvaluationState S L es k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [basisEvaluationState, ih, basisEvaluationStage_ring_independent R S]
theorem basisEvaluationCircuit_ring_independent (L : ℕ) (es : List ℕ)
    (k : ℕ) (hk : k ≤ es.sum) :
    basisEvaluationCircuit R L es k hk = basisEvaluationCircuit S L es k hk := by
  simp only [basisEvaluationCircuit, basisEvaluationState_ring_independent R S]
theorem twoPassCircuit_ring_independent (L : ℕ) (es : List ℕ) :
    twoPassCircuit R L es = twoPassCircuit S L es := by
  simp only [twoPassCircuit, prepareBasisMoments_ring_independent R S,
    basisEvaluationCircuit_ring_independent R S]
theorem dyadicCompositionCircuit_ring_independent (es : List ℕ) :
    dyadicCompositionCircuit R es = dyadicCompositionCircuit S es := by
  simp only [dyadicCompositionCircuit, twoPassCircuit_ring_independent R S]
theorem balancedCompositionCircuit_ring_independent (k : ℕ) :
    balancedCompositionCircuit R k = balancedCompositionCircuit S k := by
  simp only [balancedCompositionCircuit, dyadicCompositionCircuit_ring_independent R S]
theorem modularCompositionCircuit_ring_independent (n : ℕ) :
    modularCompositionCircuit R n = modularCompositionCircuit S n := by
  simp only [modularCompositionCircuit, balancedCompositionCircuit_ring_independent R S]
noncomputable def universalModularCompositionCircuit (n : ℕ) :
    Circuit (CompositionInput n) (Fin n) :=
  modularCompositionCircuit (ULift.{u} ℤ) n
theorem universalModularCompositionCircuit_eq (n : ℕ) :
    universalModularCompositionCircuit.{u} n = modularCompositionCircuit R n :=
  modularCompositionCircuit_ring_independent (ULift.{u} ℤ) R n
theorem universalModularCompositionCircuit_correct (n : ℕ) (a b g : Fin n → R) :
    vectorPolynomial n
      ((universalModularCompositionCircuit.{u} n).eval (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial n a) (vectorPolynomial n b) (vectorPolynomial n g) := by
  rw [universalModularCompositionCircuit_eq R]
  exact modularCompositionCircuit_correct n a b g
theorem universalModularCompositionCircuit_polynomial_correct
    (F inner outer : R[X]) (hF : F.Monic)
    (hinner : inner.degree < (F.natDegree : WithBot ℕ))
    (houter : outer.degree < (F.natDegree : WithBot ℕ)) :
    vectorPolynomial F.natDegree
      ((universalModularCompositionCircuit.{u} F.natDegree).eval
        (Sum.elim (fun i => F.coeff i.val)
          (Sum.elim (fun i => inner.coeff i.val) (fun i => outer.coeff i.val)))) =
      modularComposition F inner outer := by
  rw [universalModularCompositionCircuit_eq R]
  exact modularCompositionCircuit_polynomial_correct F inner outer hF hinner houter
theorem universalModularCompositionCircuit_cost (n : ℕ) :
    (universalModularCompositionCircuit.{u} n).cost = (modularCompositionCircuit R n).cost := by
  rw [universalModularCompositionCircuit_eq R]
theorem universalModularCompositionCircuit_constantBits (n : ℕ) :
    (universalModularCompositionCircuit.{u} n).constantBits =
      (modularCompositionCircuit R n).constantBits := by
  rw [universalModularCompositionCircuit_eq R]
end AlmostLinear
end
section
namespace AlmostLinear
open Polynomial DivisionFree DivisionFree.PolynomialArithmetic
universe u
variable {R : Type u} [CommRing R]
noncomputable def optimizedDyadicCompositionCircuit (R : Type u) [CommRing R] (k : ℕ) :
    Circuit (CompositionInput (2 ^ k)) (Fin (2 ^ k)) :=
  castCompositionCircuit (congrArg (fun j => 2 ^ j) (optimizedExponents_sum k))
    (dyadicCompositionCircuit R (optimizedExponents k))
theorem optimizedDyadicCompositionCircuit_cost (k : ℕ) :
    (optimizedDyadicCompositionCircuit R k).cost =
      (dyadicCompositionCircuit R (optimizedExponents k)).cost :=
  castCompositionCircuit_cost _ _
theorem optimizedDyadicCompositionCircuit_correct (k : ℕ) (a b g : Fin (2 ^ k) → R) :
    vectorPolynomial (2 ^ k)
      ((optimizedDyadicCompositionCircuit R k).eval (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial (2 ^ k) a)
        (vectorPolynomial (2 ^ k) b) (vectorPolynomial (2 ^ k) g) := by
  apply castCompositionCircuit_correct
  exact dyadicCompositionCircuit_correct (optimizedExponents k)
noncomputable def optimizedModularCompositionCircuit (R : Type u) [CommRing R] (n : ℕ) :
    Circuit (CompositionInput n) (Fin n) :=
  powerOfTwoCompositionCircuit.{u} n (optimizedDyadicCompositionCircuit R (Nat.clog 2 n))
theorem optimizedModularCompositionCircuit_correct (n : ℕ) (a b g : Fin n → R) :
    vectorPolynomial n
      ((optimizedModularCompositionCircuit R n).eval (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial n a) (vectorPolynomial n b) (vectorPolynomial n g) :=
  powerOfTwoCompositionCircuit_correct n _
    (optimizedDyadicCompositionCircuit_correct (Nat.clog 2 n)) a b g
theorem optimizedModularCompositionCircuit_polynomial_correct
    (F inner outer : R[X]) (hF : F.Monic)
    (hinner : inner.degree < (F.natDegree : WithBot ℕ))
    (houter : outer.degree < (F.natDegree : WithBot ℕ)) :
    vectorPolynomial F.natDegree ((optimizedModularCompositionCircuit R F.natDegree).eval
      (Sum.elim (fun i => F.coeff i.val)
        (Sum.elim (fun i => inner.coeff i.val) (fun i => outer.coeff i.val)))) =
      modularComposition F inner outer :=
  powerOfTwoCompositionCircuit_polynomial_correct F inner outer hF hinner houter _
    (optimizedDyadicCompositionCircuit_correct (Nat.clog 2 F.natDegree))
theorem optimizedModularCompositionCircuit_cost_of_pos (n : ℕ) (hn : 0 < n) :
    (optimizedModularCompositionCircuit R n).cost =
      (dyadicCompositionCircuit R (optimizedExponents (Nat.clog 2 n))).cost +
        (fastMonicReduction.{u} n).cost := by
  unfold optimizedModularCompositionCircuit powerOfTwoCompositionCircuit
  rw [if_neg (Nat.ne_of_gt hn)]
  refine (paddedCompositionCircuit_cost.{u} n (paddingSize n)
    (optimizedDyadicCompositionCircuit R (Nat.clog 2 n))).trans ?_
  change (optimizedDyadicCompositionCircuit R (Nat.clog 2 n)).cost +
      (fastMonicReduction.{u} n).cost = _
  rw [optimizedDyadicCompositionCircuit_cost]
@[simp] theorem optimizedModularCompositionCircuit_cost_zero :
    (optimizedModularCompositionCircuit R 0).cost = 0 := by
  simp [optimizedModularCompositionCircuit, powerOfTwoCompositionCircuit]
theorem optimizedModularCompositionCircuit_ring_independent
    (R S : Type u) [CommRing R] [CommRing S] (n : ℕ) :
    optimizedModularCompositionCircuit R n = optimizedModularCompositionCircuit S n := by
  unfold optimizedModularCompositionCircuit optimizedDyadicCompositionCircuit
  rw [dyadicCompositionCircuit_ring_independent R S]
noncomputable def universalOptimizedModularCompositionCircuit (n : ℕ) :
    Circuit (CompositionInput n) (Fin n) :=
  optimizedModularCompositionCircuit (ULift.{u} ℤ) n
theorem universalOptimizedModularCompositionCircuit_eq (R : Type u) [CommRing R] (n : ℕ) :
    universalOptimizedModularCompositionCircuit.{u} n = optimizedModularCompositionCircuit R n :=
  optimizedModularCompositionCircuit_ring_independent _ R n
theorem universalOptimizedModularCompositionCircuit_correct
    (R : Type u) [CommRing R] (n : ℕ) (a b g : Fin n → R) :
    vectorPolynomial n
      ((universalOptimizedModularCompositionCircuit.{u} n).eval (Sum.elim a (Sum.elim b g))) =
      modularComposition (monicPolynomial n a) (vectorPolynomial n b) (vectorPolynomial n g) := by
  rw [universalOptimizedModularCompositionCircuit_eq R]
  exact optimizedModularCompositionCircuit_correct n a b g
theorem universalOptimizedModularCompositionCircuit_polynomial_correct
    (R : Type u) [CommRing R] (F inner outer : R[X]) (hF : F.Monic)
    (hinner : inner.degree < (F.natDegree : WithBot ℕ))
    (houter : outer.degree < (F.natDegree : WithBot ℕ)) :
    vectorPolynomial F.natDegree ((universalOptimizedModularCompositionCircuit.{u} F.natDegree).eval
      (Sum.elim (fun i => F.coeff i.val)
        (Sum.elim (fun i => inner.coeff i.val) (fun i => outer.coeff i.val)))) =
      modularComposition F inner outer := by
  rw [universalOptimizedModularCompositionCircuit_eq R]
  exact optimizedModularCompositionCircuit_polynomial_correct F inner outer hF hinner houter
end AlmostLinear
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF FC AlmostLinear DivisionFree DivisionFree.PolynomialArithmetic
def mDyadicCompositionPrepare (es : List ℕ) : List Instr :=
  ppair
    (ppair [.wire (List.range (2 ^ es.sum))]
      (pcomp [.wire (List.range (2 ^ es.sum + 2 ^ es.sum))]
        (pcomp (mDigitTargetsCircuit (2 ^ es.sum) es)
          [.wire (List.range (es.length * 2 ^ es.sum))])))
    (pcomp [.wire ((List.range (2 ^ es.sum)).map fun i => 2 ^ es.sum + (2 ^ es.sum + i))]
      (mSourceCircuit es))
theorem mDyadicCompositionPrepare_rep (es : List ℕ) :
    PRep (mDyadicCompositionPrepare es) (dyadicCompositionPrepare.{0} es)
      (en (DyadicCompositionInput (2 ^ es.sum)))
      (en (BasisOriginalInput es ⊕ Hensel.Block (2 ^ es.sum) (digitPrecision (dyadicRadices es)))) := by
  unfold mDyadicCompositionPrepare dyadicCompositionPrepare
  refine rep_pair (rep_pair (rep_rangeN _ _ (en (Fin (2 ^ es.sum))) _ rfl (fun o => rfl))
    (rep_comp (eJ := en (Fin (2 ^ es.sum) ⊕ Fin (2 ^ es.sum)))
      (rep_rangeN _ _ _ _ rfl (fun o => ?_))
      (rep_comp (mDigitTargetsCircuit_rep _ es)
        (rep_rangeN _ _ (en (Fin es.length × Fin (2 ^ es.sum))) _ rfl (fun o => ?_)))))
    (rep_comp (rep_mapN _ _ (en (Fin (2 ^ es.sum))) _ _ rfl (fun o => by (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))))
      (mSourceCircuit_rep es))
  · rcases o with x | y <;> (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
  · rcases o with ⟨i, j⟩
    (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
def mDyadicCompositionCircuit (es : List ℕ) : List Instr :=
  pcomp (mDyadicCompositionPrepare es)
    (pcomp (mTwoPassCircuit (digitPrecisionL (dyadicRadicesL es)) es)
      [.wire ((List.range (2 ^ es.sum)).map fun i =>
        i * digitPrecisionL (dyadicRadicesL es) + digitDegreeL (dyadicRadicesL es))])
theorem mDyadicCompositionCircuit_rep (R : Type) [CommRing R] (es : List ℕ) :
    PRep (mDyadicCompositionCircuit es) (dyadicCompositionCircuit R es)
      (en (DyadicCompositionInput (2 ^ es.sum))) (en (Fin (2 ^ es.sum))) := by
  unfold mDyadicCompositionCircuit dyadicCompositionCircuit
  rw [← dyadicRadices_eq, ← digitPrecision_eq, ← digitDegree_eq]
  refine rep_comp (mDyadicCompositionPrepare_rep es)
    (rep_comp (mTwoPassCircuit_rep R _ es) (rep_mapN _ _ _ _ _ rfl (fun o => ?_)))
  (((((try simp only [Option.elim]); (try dsimp only [AlmostLinearModComp.Composition.PF.en, AlmostLinearModComp.Composition.PF.HasEnum.e, AlmostLinearModComp.Composition.PF.instFin, AlmostLinearModComp.Composition.PF.instSum, AlmostLinearModComp.Composition.PF.instProd, AlmostLinearModComp.Composition.PF.instBool, AlmostLinearModComp.Composition.PF.instPUnit, AlmostLinearModComp.Composition.PF.instZMod, AlmostLinearModComp.Composition.PF.instEmpty, AlmostLinearModComp.Composition.FC.eSum, AlmostLinearModComp.Composition.FC.eProd, AlmostLinearModComp.Composition.FC.eBool, AlmostLinearModComp.Composition.FC.eUnit]); (try simp [AlmostLinearModComp.Composition.M.finEquiv_symm_val, ZMod.val_natCast]); try omega)) <;> (try omega) <;> (try ring) <;>
      (try (split_ifs <;> omega))))
theorem rep_castCompositionCircuit {n N : ℕ} (h : n = N) {p : List Instr}
    {C : DivisionFree.Circuit (CompositionInput n) (Fin n)}
    (hC : PRep p C (en (CompositionInput n)) (en (Fin n))) :
    PRep p (castCompositionCircuit h C) (en (CompositionInput N)) (en (Fin N)) := by
  subst h; exact hC
def mOptimizedDyadicCompositionCircuit (k : ℕ) : List Instr :=
  mDyadicCompositionCircuit (optimizedExponents k)
theorem mOptimizedDyadicCompositionCircuit_rep (R : Type) [CommRing R] (k : ℕ) :
    PRep (mOptimizedDyadicCompositionCircuit k) (optimizedDyadicCompositionCircuit R k)
      (en (CompositionInput (2 ^ k))) (en (Fin (2 ^ k))) :=
  rep_castCompositionCircuit _ (mDyadicCompositionCircuit_rep R (optimizedExponents k))
def mOptimizedModularCompositionCircuit (n : ℕ) : List Instr :=
  mPowerOfTwoCompositionCircuit n (mOptimizedDyadicCompositionCircuit (Nat.clog 2 n))
theorem mOptimizedModularCompositionCircuit_rep (R : Type) [CommRing R] (n : ℕ) :
    PRep (mOptimizedModularCompositionCircuit n) (optimizedModularCompositionCircuit R n)
      (en (CompositionInput n)) (en (Fin n)) := by
  unfold mOptimizedModularCompositionCircuit optimizedModularCompositionCircuit
  exact mPowerOfTwoCompositionCircuit_rep n
    (mOptimizedDyadicCompositionCircuit_rep R (Nat.clog 2 n))
def mUniversalOptimizedModularCompositionCircuit (n : ℕ) : List Instr :=
  mOptimizedModularCompositionCircuit n
theorem mUniversalOptimizedModularCompositionCircuit_rep (n : ℕ) :
    PRep (mUniversalOptimizedModularCompositionCircuit n)
      (universalOptimizedModularCompositionCircuit.{0} n)
      (en (CompositionInput n)) (en (Fin n)) :=
  mOptimizedModularCompositionCircuit_rep (ULift.{0} ℤ) n
theorem mUniversal_rep (n : ℕ) :
    PRep (mUniversalOptimizedModularCompositionCircuit n)
      (universalOptimizedModularCompositionCircuit.{0} n)
      (en (CompositionInput n)) (en (Fin n)) :=
  mUniversalOptimizedModularCompositionCircuit_rep n
end AlmostLinearModComp.Composition.M
end
section
set_option maxHeartbeats 0
set_option maxRecDepth 4000
namespace AlmostLinear
open DivisionFree DivisionFree.PolynomialArithmetic
universe u
def tightMulFactor (n : ℕ) : ℕ :=
  893 * basisLogOne n * basisLogTwo n
def tightInverseFactor (n : ℕ) : ℕ :=
  7148 * (Nat.log 2 (n + 1) + 3) *
    (Nat.log 2 (Nat.log 2 (n + 1) + 3) + 2)
theorem tightMultiplier_cost_le (n : ℕ) :
    (fastMultiplier.{u} n).cost ≤ n * tightMulFactor n := by
  have h := fastMultiplier_cantor_cost_le.{u} n
  unfold tightMulFactor basisLogOne basisLogTwo at *
  nlinarith
theorem tightFullMultiplier_cost_le (n : ℕ) :
    (fastFullMultiplier.{u} n).cost ≤ n * tightMulFactor n := by
  have h := fastFullMultiplier_cantor_log_cost_le.{u} n
  unfold tightMulFactor basisLogOne basisLogTwo at *
  nlinarith
theorem tightInverse_cost_le (n : ℕ) :
    (fastSeriesInverse.{u} n).cost ≤ n * tightInverseFactor n := by
  have h := fastSeriesInverse_cantor_cost_le.{u} n
  unfold tightInverseFactor at *
  nlinarith
theorem tightLift_cost_le (L : ℕ) :
    L + (fastMultiplier.{u} L).cost ≤ L + L * tightMulFactor L := by
  have hm := tightMultiplier_cost_le.{u} L
  exact Nat.add_le_add_left hm _
noncomputable def optimizedRawCostFactor (k : ℕ) : ℕ :=
  let m := optimizedParameterCount k
  let L := optimizedPrecision k
  let N := 2 ^ k
  let a := 2 ^ m
  let mf := tightMulFactor N
  let iv := tightInverseFactor N
  let lift := L + L * tightMulFactor L
  let step := 2_400_387 * L * a *
    basisCoordinateLogFactor L (3 * a * N) * (Nat.clog 2 L + 1)
  let seed := (m + 1) + lift * (iv + (k + 2 * (m + 1)) * (3 * mf + 2))
  let hankel := lift * (iv + mf)
  let prefixF := 7 * step + L
  let array := 3 * a * (seed + hankel + k * prefixF)
  iv + k * (3 * mf + 2) + k * (array + step)
theorem optimizedPrecision_eq (k : ℕ) :
    optimizedPrecision k =
      ((optimizedExponents k).map (fun e => 2 ^ e - 1)).sum + 1 := by
  unfold optimizedPrecision digitPrecision
  rw [digitDegree_dyadicRadices_eq_sum]
private theorem basisMomentSeedCostBound_tight (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) :
    basisMomentSeedCostBound R L es ≤
      2 ^ es.sum * ((es.length + 1) +
        (L + L * tightMulFactor L) *
          (tightInverseFactor (2 ^ es.sum) +
            (es.sum + 2 * (es.length + 1)) *
              (3 * tightMulFactor (2 ^ es.sum) + 2))) := by
  let N := 2 ^ es.sum
  let d := es.length + 1
  have hI := tightInverse_cost_le.{u} N
  have hM := tightFullMultiplier_cost_le.{u} N
  have hinner : (fastSeriesInverse.{u} N).cost +
      (es.sum + 2 * d) * (3 * (fastFullMultiplier.{u} N).cost + 2 * N) ≤
        N * (tightInverseFactor N +
          (es.sum + 2 * d) * (3 * tightMulFactor N + 2)) := by
    have hmul : 3 * (fastFullMultiplier.{u} N).cost + 2 * N ≤
        N * (3 * tightMulFactor N + 2) := by
      calc
        _ ≤ 3 * (N * tightMulFactor N) + 2 * N :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 3 hM) _
        _ = _ := by ring
    calc
      _ ≤ N * tightInverseFactor N +
          (es.sum + 2 * d) * (N * (3 * tightMulFactor N + 2)) :=
        Nat.add_le_add hI (Nat.mul_le_mul_left _ hmul)
      _ = _ := by ring
  have hL := tightLift_cost_le.{u} L
  unfold basisMomentSeedCostBound
  calc
    _ ≤ d * N +
        (L + (fastMultiplier.{u} L).cost) *
          (N * (tightInverseFactor N +
            (es.sum + 2 * d) * (3 * tightMulFactor N + 2))) :=
      by
        have h := Nat.mul_le_mul_left (L + (fastMultiplier.{u} L).cost) hinner
        simpa [N, d] using Nat.add_le_add_left h (d * N)
    _ ≤ N * (d + (L + L * tightMulFactor L) *
          (tightInverseFactor N + (es.sum + 2 * d) * (3 * tightMulFactor N + 2))) := by
      calc
        _ ≤ d * N + (L + L * tightMulFactor L) *
            (N * (tightInverseFactor N +
              (es.sum + 2 * d) * (3 * tightMulFactor N + 2))) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hL) _
        _ ≤ d * N + N * ((L + L * tightMulFactor L) *
            (tightInverseFactor N +
              (es.sum + 2 * d) * (3 * tightMulFactor N + 2))) :=
          Nat.add_le_add_left (Nat.le_of_eq (by ring)) _
        _ = _ := by ring
private theorem basisMomentHankelCostBound_tight (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) :
    basisMomentHankelCostBound R L es ≤
      2 ^ es.sum * ((L + L * tightMulFactor L) *
        (tightInverseFactor (2 ^ es.sum) + tightMulFactor (2 ^ es.sum))) := by
  let N := 2 ^ es.sum
  have hL := tightLift_cost_le.{u} L
  have hI := tightInverse_cost_le.{u} N
  have hM := tightMultiplier_cost_le.{u} N
  have hinner : (fastSeriesInverse.{u} N).cost + (fastMultiplier.{u} N).cost ≤
      N * (tightInverseFactor N + tightMulFactor N) := by
    calc
      _ ≤ N * tightInverseFactor N + N * tightMulFactor N := Nat.add_le_add hI hM
      _ = _ := by ring
  unfold basisMomentHankelCostBound
  calc
    _ ≤ (L + (fastMultiplier.{u} L).cost) *
        (N * (tightInverseFactor N + tightMulFactor N)) := by
      exact Nat.mul_le_mul_left _ hinner
    _ ≤ N * ((L + L * tightMulFactor L) *
        (tightInverseFactor N + tightMulFactor N)) := by
      calc
        _ ≤ (L + L * tightMulFactor L) *
            (N * (tightInverseFactor N + tightMulFactor N)) :=
          Nat.mul_le_mul_right _ hL
        _ ≤ N * ((L + L * tightMulFactor L) *
            (tightInverseFactor N + tightMulFactor N)) :=
          Nat.le_of_eq (by ring)
private theorem basisMomentArrayCostBound_tight (R : Type u) [CommRing R]
    (L : ℕ) (es : List ℕ) :
    basisMomentArrayCostBound R L es ≤
      2 ^ es.sum * (3 * 2 ^ es.length *
        ((es.length + 1) +
            (L + L * tightMulFactor L) *
              (tightInverseFactor (2 ^ es.sum) +
                (es.sum + 2 * (es.length + 1)) *
                  (3 * tightMulFactor (2 ^ es.sum) + 2)) +
          (L + L * tightMulFactor L) *
            (tightInverseFactor (2 ^ es.sum) + tightMulFactor (2 ^ es.sum)) +
          es.sum * (7 * 2_400_387 * L * 2 ^ es.length *
              basisCoordinateLogFactor L (3 * 2 ^ es.length * 2 ^ es.sum) *
                (Nat.clog 2 L + 1) + L))) := by
  let N := 2 ^ es.sum
  let m := es.length
  let a := 2 ^ m
  let step := 2_400_387 * L * a *
    basisCoordinateLogFactor L (3 * a * N) * (Nat.clog 2 L + 1)
  have hs := basisMomentSeedCostBound_tight R L es
  have hh := basisMomentHankelCostBound_tight R L es
  have hstep : basisStepCostBound L es = N * step := by
    change 2_400_387 * L * 2 ^ es.sum * 2 ^ es.length *
        basisCoordinateLogFactor L (3 * 2 ^ es.length * 2 ^ es.sum) *
          (Nat.clog 2 L + 1) =
      N * (2_400_387 * L * a *
        basisCoordinateLogFactor L (3 * a * N) * (Nat.clog 2 L + 1))
    dsimp [step, N, a]
    ring
  have hpref : basisMomentPrefixCostBound L es = N * (7 * step + L) := by
    rw [basisMomentPrefixCostBound, hstep]
    dsimp [N]
    ring
  unfold basisMomentArrayCostBound
  calc
    _ ≤ 3 * a * (N * ((m + 1) +
          (L + L * tightMulFactor L) *
            (tightInverseFactor N + (es.sum + 2 * (m + 1)) *
              (3 * tightMulFactor N + 2))) +
        N * ((L + L * tightMulFactor L) *
          (tightInverseFactor N + tightMulFactor N)) +
        es.sum * (N * (7 * step + L))) := by
      rw [← hpref]
      exact Nat.mul_le_mul_left (3 * a) (add_le_add
        (add_le_add hs hh) le_rfl)
    _ = _ := by
      dsimp [N, m, a, step]
      ring_nf
theorem optimizedDyadicCompositionCircuit_cost_le (R : Type u) [CommRing R]
    (k : ℕ) :
    (dyadicCompositionCircuit R (optimizedExponents k)).cost ≤
      2 ^ k * optimizedRawCostFactor k := by
  let es := optimizedExponents k
  let m := optimizedParameterCount k
  let L := optimizedPrecision k
  let N := 2 ^ k
  let a := 2 ^ m
  let mf := tightMulFactor N
  let iv := tightInverseFactor N
  let lift := L + L * tightMulFactor L
  let step := 2_400_387 * L * a *
    basisCoordinateLogFactor L (3 * a * N) * (Nat.clog 2 L + 1)
  let seed := (m + 1) + lift * (iv + (k + 2 * (m + 1)) * (3 * mf + 2))
  let hankel := lift * (iv + mf)
  let prefixF := 7 * step + L
  let array := 3 * a * (seed + hankel + k * prefixF)
  have hsum : es.sum = k := by simp [es]
  have hlen : es.length = m := by simp [es, m]
  have hL : digitPrecision (dyadicRadices es) = L := by rfl
  have hstep : basisStepCostBound L es = N * step := by
    unfold basisStepCostBound
    rw [hsum, hlen]
    dsimp [N, a, step]
    ring
  have hpref : basisMomentPrefixCostBound L es = N * prefixF := by
    rw [basisMomentPrefixCostBound, hstep]
    rw [hsum]
    dsimp [N, prefixF]
    ring
  have harray : basisMomentArrayCostBound R L es ≤ N * array := by
    have hraw := basisMomentArrayCostBound_tight R L es
    rw [hsum, hlen] at hraw
    calc
      _ ≤ 2 ^ k * (3 * 2 ^ m *
          ((m + 1) + lift *
              (iv + (k + 2 * (m + 1)) * (3 * mf + 2)) +
            lift * (iv + mf) +
            k * (7 * 2_400_387 * L * 2 ^ m *
                basisCoordinateLogFactor L (3 * 2 ^ m * 2 ^ k) *
                  (Nat.clog 2 L + 1) + L))) := hraw
      _ = N * array := by
        dsimp [N, array, seed, hankel, lift, iv, mf, prefixF, step, a]
        ring
  have htwo := twoPassCircuit_cost_le_bound R L es
  have htargets := digitTargetsCircuit_cost.{u} N es
  have htarget_le' :
      (digitTargetsCircuit.{u} (2 ^ es.sum) es).cost ≤
        N * (iv + k * (3 * mf + 2)) := by
    rw [digitTargetsCircuit_cost, hsum]
    have hi := tightInverse_cost_le.{u} N
    have hm := tightFullMultiplier_cost_le.{u} N
    have hmul : 3 * (fastFullMultiplier.{u} N).cost + 2 * N ≤
        N * (3 * mf + 2) := by
      calc
        _ ≤ 3 * (N * mf) + 2 * N :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 3 hm) _
        _ = _ := by ring
    calc
      _ ≤ N * iv + k * (N * (3 * mf + 2)) :=
        Nat.add_le_add hi (Nat.mul_le_mul_left k hmul)
      _ = _ := by ring
  rw [dyadicCompositionCircuit_cost]
  change (digitTargetsCircuit.{u} (2 ^ es.sum) es).cost +
      (twoPassCircuit R L es).cost ≤ 2 ^ k * optimizedRawCostFactor k
  calc
    _ ≤ N * (iv + k * (3 * mf + 2)) +
        k * (N * array + N * step) := by
      have htwo' : (twoPassCircuit R L es).cost ≤ k * (N * array + N * step) := by
        calc
          _ ≤ es.sum * (basisMomentArrayCostBound R L es + basisStepCostBound L es) := htwo
          _ = k * (basisMomentArrayCostBound R L es + basisStepCostBound L es) := by rw [hsum]
          _ ≤ k * (N * array + N * step) :=
            Nat.mul_le_mul_left k (Nat.add_le_add harray (by rw [hstep]))
      exact Nat.add_le_add htarget_le' htwo'
    _ = N * optimizedRawCostFactor k := by
      calc
        _ = N * (iv + k * (3 * mf + 2) + k * (array + step)) := by ring
        _ = N * optimizedRawCostFactor k := by
          congr 1
theorem optimizedRawCostFactor_small_bound (k : ℕ) (hk : k < 128) :
    2 * optimizedRawCostFactor k + 268050 * (k + 1) ^ 2 ≤
      21_383_129 * optimizedParameterCount k * (k + 2) ^ 5 *
        (Nat.log 2 (k + 2) + 3) ^ 2 *
          2 ^ (2 * optimizedParameterCount k +
            balancedExponentCeiling k (optimizedParameterCount k)) := by
  interval_cases k <;>
    norm_num [optimizedRawCostFactor, optimizedParameterCount, optimizedPrecision_eq,
      optimizedExponents, balancedExponents, digitPrecision, digitDegree, dyadicRadices,
      balancedParameterCount, balancedExponentCeiling, basisCoordinateLogFactor,
      basisLogOne, basisLogTwo, tightMulFactor, tightInverseFactor]
end AlmostLinear
end


