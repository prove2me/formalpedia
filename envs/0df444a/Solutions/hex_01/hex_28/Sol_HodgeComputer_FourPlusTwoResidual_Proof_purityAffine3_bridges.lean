-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_bridges
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:36:07.482152+00:00
-- url     : https://prove2.me/submissions/ba7d1c82-cce2-4b20-8791-368ed3f36805

import Definitions.hex_ae.hex_43.Def_HodgeComputerFPT_PurityAffine3_EngineAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section BridgesProof

variable {K : Type u} [Field K]

/-! ### Permutable Regularity & Smooth-CI Bridge Lemmas for `EtalePoly3Data` -/

lemma permReg_poly3_y0_y1 {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic) :
    IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] := by
  have h1 : IsPermRegular (Poly1 K) ![a₀] := IsPermRegular.of_ne_zero ha₀
  have h2 : IsPermRegular (Poly2 K) (Fin.snoc (fun i => Polynomial.C (![a₀] i)) b₀) :=
    IsPermRegular.snoc_monic h1 hb₀
  have h2' : IsPermRegular (Poly2 K) ![Polynomial.C a₀, b₀] := by
    have heq : Fin.snoc (fun i => Polynomial.C (![a₀] i)) b₀ = ![Polynomial.C a₀, b₀] := by
      funext i; fin_cases i <;> rfl
    rwa [heq] at h2
  have h3 := IsPermRegular.map_C h2'
  have heq3 : (Polynomial.C ∘ ![Polynomial.C a₀, b₀]) =
      ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀] := by
    funext i; fin_cases i <;> rfl
  rwa [heq3] at h3

lemma permReg_poly3_y0_y1_y2 {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic)
    {H₃ : Poly3 K} (hH₃ : H₃.Monic) :
    IsPermRegular (Poly3 K) ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, H₃] := by
  have h1 : IsPermRegular (Poly1 K) ![a₀] := IsPermRegular.of_ne_zero ha₀
  have h2 : IsPermRegular (Poly2 K) (Fin.snoc (fun i => Polynomial.C (![a₀] i)) b₀) :=
    IsPermRegular.snoc_monic h1 hb₀
  have h2' : IsPermRegular (Poly2 K) ![Polynomial.C a₀, b₀] := by
    have heq : Fin.snoc (fun i => Polynomial.C (![a₀] i)) b₀ = ![Polynomial.C a₀, b₀] := by
      funext i; fin_cases i <;> rfl
    rwa [heq] at h2
  have h3 := IsPermRegular.snoc_monic h2' hH₃
  have heq3 : Fin.snoc (fun i => Polynomial.C (![Polynomial.C a₀, b₀] i)) H₃ =
      ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, H₃] := by
    funext i; fin_cases i <;> rfl
  rwa [heq3] at h3

lemma permReg_poly3_poly2_poly3 {p : Poly2 K} (hp : p ≠ 0) {Q : Poly3 K} {B : Poly2 K}
    (hB : B ≠ 0) (hQlc : Q.leadingCoeff = B) :
    IsPermRegular (Localization.Away (Polynomial.C B))
      (fun i => awayMap (Polynomial.C B) (![Polynomial.C p, Q] i)) := by
  let L := Localization.Away B
  let f : Poly2 K →+* L := algebraMap (Poly2 K) L
  have hf_inj : Function.Injective f := by
    refine IsLocalization.injective (M := Submonoid.powers B) L ?_
    rintro _ ⟨k, rfl⟩
    exact pow_mem (mem_nonZeroDivisors_of_ne_zero hB) k
  have hpL : IsPermRegular L ![f p] := by
    have h1 := IsPermRegular.localization (Submonoid.powers B) L (IsPermRegular.of_ne_zero hp)
    have heq : (f ∘ ![p]) = ![f p] := by funext i; fin_cases i; rfl
    rwa [heq] at h1
  let uB : Lˣ := (IsLocalization.Away.algebraMap_isUnit B).unit
  have huB : (uB : L) = f B := (IsLocalization.Away.algebraMap_isUnit B).unit_spec
  let qL : L[X] := Polynomial.C (↑uB⁻¹ : L) * Q.map f
  have hqL_mon : qL.Monic := by
    have : Nontrivial L := hf_inj.nontrivial
    have hdeg_map : (Q.map f).natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hf_inj Q
    have hdeg_q : qL.natDegree = Q.natDegree := by
      dsimp only [qL]
      rw [Polynomial.natDegree_C_mul_of_mul_ne_zero]
      · exact hdeg_map
      · rw [Polynomial.leadingCoeff, hdeg_map, Polynomial.coeff_map]
        change (↑uB⁻¹ : L) * f Q.leadingCoeff ≠ 0
        rw [hQlc, ← huB, Units.inv_mul]
        exact one_ne_zero
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_q]
    dsimp only [qL]
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    change (↑uB⁻¹ : L) * f Q.leadingCoeff = 1
    rw [hQlc, ← huB, Units.inv_mul]
  have hsnoc := IsPermRegular.snoc_monic hpL hqL_mon
  have hsnoc' : IsPermRegular L[X] ![Polynomial.C (f p), qL] := by
    have heq : Fin.snoc (fun i => Polynomial.C (![f p] i)) qL = ![Polynomial.C (f p), qL] := by
      funext i; fin_cases i <;> rfl
    rwa [heq] at hsnoc
  let uPoly : L[X]ˣ := (Polynomial.isUnit_C.mpr uB.isUnit).unit
  have huPoly : (uPoly : L[X]) = Polynomial.C (uB : L) := (Polynomial.isUnit_C.mpr uB.isUnit).unit_spec
  have hmul := IsPermRegular.mul_units hsnoc' ![1, uPoly]
  have hmul' : IsPermRegular L[X] ![Polynomial.C (f p), Q.map f] := by
    have heq : (fun i : Fin 2 => ((![1, uPoly] i : L[X]ˣ) : L[X]) * ![Polynomial.C (f p), qL] i) =
        ![Polynomial.C (f p), Q.map f] := by
      funext i
      fin_cases i
      · simp
      · change (uPoly : L[X]) * qL = Q.map f
        rw [huPoly]
        dsimp only [qL]
        rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    rwa [heq] at hmul
  let _ : Algebra (Poly3 K) L[X] := (Polynomial.mapRingHom f).toAlgebra
  have _ : IsLocalization.Away (Polynomial.C B) L[X] := isLocalization_polynomial_away (Poly2 K) B
  let e : L[X] ≃ₐ[Poly3 K] Localization.Away (Polynomial.C B) :=
    IsLocalization.algEquiv (Submonoid.powers (Polynomial.C B)) L[X]
      (Localization.Away (Polynomial.C B))
  have hreg := IsPermRegular.ringEquiv e.toRingEquiv hmul'
  have hcomp : (⇑e.toRingEquiv ∘ ![Polynomial.C (f p), Q.map f]) =
      fun i => awayMap (Polynomial.C B) (![Polynomial.C p, Q] i) := by
    funext i
    fin_cases i
    · change e (Polynomial.C (f p)) = awayMap (Polynomial.C B) (Polynomial.C p)
      have h1 : Polynomial.C (f p) = (Polynomial.mapRingHom f) (Polynomial.C p) := by
        rw [Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [h1]
      exact e.commutes (Polynomial.C p)
    · change e (Q.map f) = awayMap (Polynomial.C B) Q
      exact e.commutes Q
  rwa [hcomp] at hreg

variable [CharZero K]

/-- Smooth-CI bridge 1: `![C (C a₀), C b₀]` (`y₂` free). -/
theorem EtalePoly3Data.vanish_y0_y1 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic)
    (ha' : IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hb' : IsUnit (E.φ (Polynomial.C b₀.derivative))) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀)] 4 := by
  let t : Fin 2 → Poly3 K := ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀]
  have hreg : IsPermRegular R (E.φ ∘ t) :=
    E.perm_reg_one t (permReg_poly3_y0_y1 ha₀ hb₀)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![E.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       E.φ (Polynomial.C (poly2Deriv0 b₀)), E.φ (Polynomial.C b₀.derivative), 0;
       0, 0, 1]
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀))),
      KaehlerDifferential.D K R (E.φ (Polynomial.C b₀)),
      KaehlerDifferential.D K R (E.φ (poly3Y2 K))]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := by
    intro i; fin_cases i
    · exact ha'
    · exact hb'
    · exact isUnit_one
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • E.omegaBasis j := by
    intro i; fin_cases i
    · change v 0 = ∑ j : Fin 3, mat 0 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly1 E.φ a₀
    · change v 1 = ∑ j : Fin 3, mat 1 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly2 E.φ b₀
    · change v 2 = ∑ j : Fin 3, mat 2 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, zero_add, one_smul, E.omegaBasis_apply]
  let b3 : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    basis_of_lowerTriangular E.omegaBasis v mat htri hdiag hv
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) :=
    b3.reindex (finSumFinEquiv (m := 2) (n := 1)).symm
  have hb : ∀ j : Fin 2, b (Sum.inl j) = KaehlerDifferential.D K R ((E.φ ∘ t) j) := by
    intro j
    fin_cases j
    · change b (Sum.inl 0) = KaehlerDifferential.D K R ((E.φ ∘ t) 0)
      rw [Module.Basis.reindex_apply]
      change b3 0 = KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀)))
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 0
    · change b (Sum.inl 1) = KaehlerDifferential.D K R ((E.φ ∘ t) 1)
      rw [Module.Basis.reindex_apply]
      change b3 1 = KaehlerDifferential.D K R (E.φ (Polynomial.C b₀))
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 1
  have hspec := SpecSupportVanishes.of_permRegular (E.φ ∘ t) hreg b hb
  have hfun : (E.φ ∘ t) = ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀)] := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hspec
  exact hspec

/-- Smooth-CI bridge 2: `![C (C a₀), P]` (`y₁` free). -/
theorem EtalePoly3Data.vanish_y0_y2 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {P : Poly3 K} {B : Poly2 K}
    (hB : B ≠ 0) (hPlc : P.leadingCoeff = B)
    (hBu : IsUnit (E.φ (Polynomial.C B)))
    (ha' : IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hP' : IsUnit (E.φ P.derivative)) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ P] 4 := by
  let t : Fin 2 → Poly3 K := ![Polynomial.C (Polynomial.C a₀), P]
  have hCa₀_ne : Polynomial.C a₀ ≠ (0 : Poly2 K) := by
    intro h0; exact ha₀ (Polynomial.C_eq_zero.mp h0)
  have hreg : IsPermRegular R (E.φ ∘ t) :=
    E.perm_reg_of_isUnit hBu t (permReg_poly3_poly2_poly3 hCa₀_ne hB hPlc)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![E.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       0, 1, 0;
       E.φ (poly3Deriv0 P), E.φ (poly3Deriv1 P), E.φ P.derivative]
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀))),
      KaehlerDifferential.D K R (E.φ (poly3Y1 K)),
      KaehlerDifferential.D K R (E.φ P)]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := by
    intro i; fin_cases i
    · exact ha'
    · exact isUnit_one
    · exact hP'
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • E.omegaBasis j := by
    intro i; fin_cases i
    · change v 0 = ∑ j : Fin 3, mat 0 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly1 E.φ a₀
    · change v 1 = ∑ j : Fin 3, mat 1 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, zero_add, add_zero, one_smul, E.omegaBasis_apply]
    · change v 2 = ∑ j : Fin 3, mat 2 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        E.omegaBasis_apply]
      exact kaehlerD_poly3 E.φ P
  let b3 : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    basis_of_lowerTriangular E.omegaBasis v mat htri hdiag hv
  let eIdx : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
    { toFun := fun i => match i with | ⟨0, _⟩ => Sum.inl 0 | ⟨1, _⟩ => Sum.inr 0 | ⟨2, _⟩ => Sum.inl 1
      invFun := fun s => match s with | Sum.inl ⟨0, _⟩ => 0 | Sum.inl ⟨1, _⟩ => 2 | Sum.inr ⟨0, _⟩ => 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) := b3.reindex eIdx
  have hb : ∀ j : Fin 2, b (Sum.inl j) = KaehlerDifferential.D K R ((E.φ ∘ t) j) := by
    intro j
    fin_cases j
    · change b (Sum.inl 0) = KaehlerDifferential.D K R ((E.φ ∘ t) 0)
      rw [Module.Basis.reindex_apply]
      change b3 0 = KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀)))
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 0
    · change b (Sum.inl 1) = KaehlerDifferential.D K R ((E.φ ∘ t) 1)
      rw [Module.Basis.reindex_apply]
      change b3 2 = KaehlerDifferential.D K R (E.φ P)
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 2
  have hspec := SpecSupportVanishes.of_permRegular (E.φ ∘ t) hreg b hb
  have hfun : (E.φ ∘ t) = ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ P] := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hspec
  exact hspec

/-- Smooth-CI bridge 3: `![C P₁, Q₁]` (`y₀` free). -/
theorem EtalePoly3Data.vanish_y1_y2 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {P₁ : Poly2 K} (hP₁ : P₁ ≠ 0) {Q₁ : Poly3 K} {B : Poly2 K}
    (hB : B ≠ 0) (hQlc : Q₁.leadingCoeff = B)
    (hBu : IsUnit (E.φ (Polynomial.C B)))
    (hP₁' : IsUnit (E.φ (Polynomial.C P₁.derivative)))
    (hQ₁' : IsUnit (E.φ Q₁.derivative)) :
    SpecSupportVanishes K R ![E.φ (Polynomial.C P₁), E.φ Q₁] 4 := by
  let t : Fin 2 → Poly3 K := ![Polynomial.C P₁, Q₁]
  have hreg : IsPermRegular R (E.φ ∘ t) :=
    E.perm_reg_of_isUnit hBu t (permReg_poly3_poly2_poly3 hP₁ hB hQlc)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![1, 0, 0;
       E.φ (Polynomial.C (poly2Deriv0 P₁)), E.φ (Polynomial.C P₁.derivative), 0;
       E.φ (poly3Deriv0 Q₁), E.φ (poly3Deriv1 Q₁), E.φ Q₁.derivative]
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (E.φ (poly3Y0 K)),
      KaehlerDifferential.D K R (E.φ (Polynomial.C P₁)),
      KaehlerDifferential.D K R (E.φ Q₁)]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := by
    intro i; fin_cases i
    · exact isUnit_one
    · exact hP₁'
    · exact hQ₁'
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • E.omegaBasis j := by
    intro i; fin_cases i
    · change v 0 = ∑ j : Fin 3, mat 0 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, one_smul, E.omegaBasis_apply]
    · change v 1 = ∑ j : Fin 3, mat 1 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly2 E.φ P₁
    · change v 2 = ∑ j : Fin 3, mat 2 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        E.omegaBasis_apply]
      exact kaehlerD_poly3 E.φ Q₁
  let b3 : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    basis_of_lowerTriangular E.omegaBasis v mat htri hdiag hv
  let eIdx : Fin 3 ≃ Fin 2 ⊕ Fin 1 :=
    { toFun := fun i => match i with | ⟨0, _⟩ => Sum.inr 0 | ⟨1, _⟩ => Sum.inl 0 | ⟨2, _⟩ => Sum.inl 1
      invFun := fun s => match s with | Sum.inl ⟨0, _⟩ => 1 | Sum.inl ⟨1, _⟩ => 2 | Sum.inr ⟨0, _⟩ => 0
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun s => by rcases s with i | i <;> fin_cases i <;> rfl }
  let b : Module.Basis (Fin 2 ⊕ Fin 1) R (KaehlerDifferential K R) := b3.reindex eIdx
  have hb : ∀ j : Fin 2, b (Sum.inl j) = KaehlerDifferential.D K R ((E.φ ∘ t) j) := by
    intro j
    fin_cases j
    · change b (Sum.inl 0) = KaehlerDifferential.D K R ((E.φ ∘ t) 0)
      rw [Module.Basis.reindex_apply]
      change b3 1 = KaehlerDifferential.D K R (E.φ (Polynomial.C P₁))
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 1
    · change b (Sum.inl 1) = KaehlerDifferential.D K R ((E.φ ∘ t) 1)
      rw [Module.Basis.reindex_apply]
      change b3 2 = KaehlerDifferential.D K R (E.φ Q₁)
      exact basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv 2
  have hspec := SpecSupportVanishes.of_permRegular (E.φ ∘ t) hreg b hb
  have hfun : (E.φ ∘ t) = ![E.φ (Polynomial.C P₁), E.φ Q₁] := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hspec
  exact hspec

/-- Smooth-CI bridge 4 (codimension 3): `![C (C a₀), C b₀, H₃]`. -/
theorem EtalePoly3Data.vanish_y0_y1_y2 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀ : a₀ ≠ 0) {b₀ : Poly2 K} (hb₀ : b₀.Monic)
    {H₃ : Poly3 K} (hH₃ : H₃.Monic)
    (ha' : IsUnit (E.φ (Polynomial.C (Polynomial.C a₀.derivative))))
    (hb' : IsUnit (E.φ (Polynomial.C b₀.derivative)))
    (hH' : IsUnit (E.φ H₃.derivative)) :
    SpecSupportVanishes K R
      ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀), E.φ H₃] 4 := by
  let t : Fin 3 → Poly3 K := ![Polynomial.C (Polynomial.C a₀), Polynomial.C b₀, H₃]
  have hreg : IsPermRegular R (E.φ ∘ t) :=
    E.perm_reg_one t (permReg_poly3_y0_y1_y2 ha₀ hb₀ hH₃)
  let mat : Matrix (Fin 3) (Fin 3) R :=
    !![E.φ (Polynomial.C (Polynomial.C a₀.derivative)), 0, 0;
       E.φ (Polynomial.C (poly2Deriv0 b₀)), E.φ (Polynomial.C b₀.derivative), 0;
       E.φ (poly3Deriv0 H₃), E.φ (poly3Deriv1 H₃), E.φ H₃.derivative]
  let v : Fin 3 → KaehlerDifferential K R :=
    ![KaehlerDifferential.D K R (E.φ (Polynomial.C (Polynomial.C a₀))),
      KaehlerDifferential.D K R (E.φ (Polynomial.C b₀)),
      KaehlerDifferential.D K R (E.φ H₃)]
  have htri : ∀ i j : Fin 3, i < j → mat i j = 0 := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [mat]
  have hdiag : ∀ i : Fin 3, IsUnit (mat i i) := by
    intro i; fin_cases i
    · exact ha'
    · exact hb'
    · exact hH'
  have hv : ∀ i : Fin 3, v i = ∑ j : Fin 3, mat i j • E.omegaBasis j := by
    intro i; fin_cases i
    · change v 0 = ∑ j : Fin 3, mat 0 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly1 E.φ a₀
    · change v 1 = ∑ j : Fin 3, mat 1 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_smul, add_zero, E.omegaBasis_apply]
      exact kaehlerD_poly2 E.φ b₀
    · change v 2 = ∑ j : Fin 3, mat 2 j • E.omegaBasis j
      simp only [v, mat, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        E.omegaBasis_apply]
      exact kaehlerD_poly3 E.φ H₃
  let b3 : Module.Basis (Fin 3) R (KaehlerDifferential K R) :=
    basis_of_lowerTriangular E.omegaBasis v mat htri hdiag hv
  let b : Module.Basis (Fin 3 ⊕ Fin 0) R (KaehlerDifferential K R) :=
    b3.reindex (Equiv.sumEmpty (Fin 3) (Fin 0)).symm
  have hb : ∀ j : Fin 3, b (Sum.inl j) = KaehlerDifferential.D K R ((E.φ ∘ t) j) := by
    intro j
    rw [Module.Basis.reindex_apply]
    change b3 j = KaehlerDifferential.D K R ((E.φ ∘ t) j)
    rw [basis_of_lowerTriangular_apply E.omegaBasis v mat htri hdiag hv j]
    fin_cases j <;> rfl
  have hspec := (SpecSupportVanishes.of_permRegular (E.φ ∘ t) hreg b hb).mono (by norm_num : (4 : ℤ) ≤ 6)
  have hfun : (E.φ ∘ t) = ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b₀), E.φ H₃] := by
    funext i; fin_cases i <;> rfl
  rw [hfun] at hspec
  exact hspec

lemma one_mem_sup_span_mul {R : Type u} [CommRing R] (I : Ideal R) {x y : R}
    (hx : (1 : R) ∈ I ⊔ Ideal.span {x}) (hy : (1 : R) ∈ I ⊔ Ideal.span {y}) :
    (1 : R) ∈ I ⊔ Ideal.span {x * y} := by
  obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := Submodule.mem_sup.mp hy
  rw [Ideal.mem_span_singleton] at hb₁ hb₂
  obtain ⟨r₁, rfl⟩ := hb₁
  obtain ⟨r₂, rfl⟩ := hb₂
  have hprod1 : (a₁ + x * r₁) * (a₂ + y * r₂) = 1 := by rw [h1, h2, mul_one]
  rw [← hprod1]
  have hexp : (a₁ + x * r₁) * (a₂ + y * r₂) =
      (a₁ * (a₂ + y * r₂) + x * r₁ * a₂) + (r₁ * r₂) * (x * y) := by ring
  rw [hexp]
  exact Submodule.add_mem_sup
    (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha₁) (Ideal.mul_mem_left _ _ ha₂))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

end BridgesProof

end FptCech

end

universe u

theorem solution : FptCech.PurityAffine3BridgesBundle.{u} where
  permReg_poly3_y0_y1 := FptCech.permReg_poly3_y0_y1
  permReg_poly3_y0_y1_y2 := FptCech.permReg_poly3_y0_y1_y2
  permReg_poly3_poly2_poly3 := FptCech.permReg_poly3_poly2_poly3
  EtalePoly3Data_vanish_y0_y1 := FptCech.EtalePoly3Data.vanish_y0_y1
  EtalePoly3Data_vanish_y0_y2 := FptCech.EtalePoly3Data.vanish_y0_y2
  EtalePoly3Data_vanish_y1_y2 := FptCech.EtalePoly3Data.vanish_y1_y2
  EtalePoly3Data_vanish_y0_y1_y2 := FptCech.EtalePoly3Data.vanish_y0_y1_y2
  one_mem_sup_span_mul := FptCech.one_mem_sup_span_mul
