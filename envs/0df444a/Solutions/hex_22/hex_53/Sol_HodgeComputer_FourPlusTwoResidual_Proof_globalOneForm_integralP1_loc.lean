-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_loc
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:26:01.394784+00:00
-- url     : https://prove2.me/submissions/131040fc-1493-4fc2-8626-ff18333405ee

import Definitions.hex_90.hex_c7.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1Loc

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

section BuildIntegralP1LocProof

private lemma isLoc_icPoly_icLaurent {K D M : Type} [CommRing K] [CommRing D] [CommRing M]
    [Algebra K D] [Algebra K M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower D[X] D[T;T⁻¹] M] :
    let inc : ↥(integralClosure D[X] M) →ₐ[K] ↥(integralClosure D[T;T⁻¹] M) :=
      { toFun := fun x => ⟨x.1, x.2.tower_top (R := D[X])⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun c => Subtype.ext (by
          simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[X] M]) }
    @IsLocalization.Away ↥(integralClosure D[X] M) _
      ⟨algebraMap D[X] M Polynomial.X, isIntegral_algebraMap⟩
      ↥(integralClosure D[T;T⁻¹] M) _ inc.toRingHom.toAlgebra := by
  have hunit : IsUnit (algebraMap D[X] D[T;T⁻¹] Polynomial.X) := by
    change IsUnit (Polynomial.toLaurent (Polynomial.X : D[X]))
    rw [Polynomial.toLaurent_X]
    exact isUnit_iff_exists_inv.mpr ⟨LaurentPolynomial.T (-1), by rw [← LaurentPolynomial.T_add]; simp⟩
  exact isLocalization_away_integralClosure_of_clear (A := D[X]) (B := D[T;T⁻¹]) (M := M)
    Polynomial.X hunit (fun b => by
      obtain ⟨N, a, h⟩ := laurent_clear_T b
      exact ⟨N, a, by
        change (Polynomial.toLaurent Polynomial.X) ^ N * b = Polynomial.toLaurent a
        rw [Polynomial.toLaurent_X]; exact h⟩)

/-- Helper: `P1InfSubalg K D M → integralClosure D[T;T⁻¹] M` is `Away T(-1)`. -/
private lemma isLoc_icInf_icLaurent {K D M : Type} [CommRing K] [CommRing D] [CommRing M]
    [Algebra K D] [Algebra K M] [Algebra D[T;T⁻¹] M] [IsScalarTower K D[T;T⁻¹] M] :
    let inc : ↥(P1InfSubalg K D M) →ₐ[K] ↥(integralClosure D[T;T⁻¹] M) :=
      { toFun := fun x => ⟨x.1, by
          let _ : Algebra D[X] D[T;T⁻¹] := (FptCech.toLaurentInvAlgHom K D).toRingHom.toAlgebra
          let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
          have _ : IsScalarTower D[X] D[T;T⁻¹] M :=
            IsScalarTower.of_algebraMap_eq fun _ => rfl
          exact x.2.tower_top (R := D[X])⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun c => Subtype.ext (by
          simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[T;T⁻¹] M]) }
    @IsLocalization.Away ↥(P1InfSubalg K D M) _
      ⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)), by
        let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
        have h : algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)) = algebraMap D[X] M Polynomial.X := by
          change _ = algebraMap D[T;T⁻¹] M (FptCech.toLaurentInvAlgHom K D Polynomial.X)
          rw [FptCech.toLaurentInvAlgHom_X]
        rw [h]; exact isIntegral_algebraMap⟩
      ↥(integralClosure D[T;T⁻¹] M) _ inc.toRingHom.toAlgebra := by
  intro inc
  let _ : Algebra D[X] D[T;T⁻¹] := (FptCech.toLaurentInvAlgHom K D).toRingHom.toAlgebra
  let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
  have _ : IsScalarTower D[X] D[T;T⁻¹] M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hunit : IsUnit (algebraMap D[X] D[T;T⁻¹] Polynomial.X) := by
    change IsUnit (FptCech.toLaurentInvAlgHom K D Polynomial.X)
    rw [FptCech.toLaurentInvAlgHom_X]
    exact isUnit_iff_exists_inv.mpr ⟨LaurentPolynomial.T 1, by rw [← LaurentPolynomial.T_add]; simp⟩
  have h := isLocalization_away_integralClosure_of_clear (A := D[X]) (B := D[T;T⁻¹]) (M := M)
    Polynomial.X hunit (fun b => by
      obtain ⟨N, a, h⟩ := laurent_clear_Tinv (K := K) b
      exact ⟨N, a, by
        change (FptCech.toLaurentInvAlgHom K D Polynomial.X) ^ N * b = FptCech.toLaurentInvAlgHom K D a
        rw [FptCech.toLaurentInvAlgHom_X]; exact h⟩)
  have hmemT : algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)) ∈ P1InfSubalg K D M := by
    change IsIntegral D[X] (algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)))
    have hEq : algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)) = algebraMap D[X] M Polynomial.X := by
      change _ = algebraMap D[T;T⁻¹] M (FptCech.toLaurentInvAlgHom K D Polynomial.X)
      rw [FptCech.toLaurentInvAlgHom_X]
    rw [hEq]; exact isIntegral_algebraMap
  have hT : (⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)), hmemT⟩ : ↥(P1InfSubalg K D M)) =
      ⟨algebraMap D[X] M Polynomial.X, isIntegral_algebraMap⟩ := Subtype.ext (by
    change algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)) =
      algebraMap D[T;T⁻¹] M (FptCech.toLaurentInvAlgHom K D Polynomial.X)
    rw [FptCech.toLaurentInvAlgHom_X])
  dsimp only at h
  rw [show (⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)), _⟩ : ↥(P1InfSubalg K D M)) =
      ⟨algebraMap D[X] M Polynomial.X, isIntegral_algebraMap⟩ from hT]
  exact h

/-- Helper: `integralClosure D[X] M → integralClosure L[X] M` is `Away ϖ`. -/
private lemma isLoc_icPoly_away {K D L M : Type} [CommRing K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Field L] [CommRing M]
    [Algebra K D] [Algebra K L] [Algebra K M] [Algebra D L]
    [Algebra D[X] M] [Algebra L[X] M]
    [IsScalarTower K D L] [IsScalarTower K D[X] M] [IsScalarTower K L[X] M]
    [IsFractionRing D L]
    (hDL : ∀ p : D[X], algebraMap L[X] M (Polynomial.map (algebraMap D L) p) = algebraMap D[X] M p)
    {ϖ : D} (hϖ : Irreducible ϖ) :
    let inc : ↥(integralClosure D[X] M) →ₐ[K] ↥(integralClosure L[X] M) :=
      { toFun := fun x => ⟨x.1, by
          let _ : Algebra D[X] L[X] := (Polynomial.mapRingHom (algebraMap D L)).toAlgebra
          have _ : IsScalarTower D[X] L[X] M := IsScalarTower.of_algebraMap_eq fun p => (hDL p).symm
          exact x.2.tower_top (R := D[X])⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun c => Subtype.ext (by
          simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[X] M]) }
    @IsLocalization.Away ↥(integralClosure D[X] M) _
      ⟨algebraMap D[X] M (Polynomial.C ϖ), isIntegral_algebraMap⟩
      ↥(integralClosure L[X] M) _ inc.toRingHom.toAlgebra := by
  have _ : IsLocalization.Away ϖ L := isLocalization_away_of_dvr_irreducible hϖ
  let _ : Algebra D[X] L[X] := (Polynomial.mapRingHom (algebraMap D L)).toAlgebra
  have _ : IsScalarTower D[X] L[X] M := IsScalarTower.of_algebraMap_eq fun p => (hDL p).symm
  have hϖL_ne : algebraMap D L ϖ ≠ 0 := fun h0 =>
    hϖ.ne_zero (IsFractionRing.injective D L (h0.trans (map_zero _).symm))
  have hunit : IsUnit (algebraMap D[X] L[X] (Polynomial.C ϖ)) := by
    change IsUnit (Polynomial.map (algebraMap D L) (Polynomial.C ϖ))
    rw [Polynomial.map_C]
    exact isUnit_iff_exists_inv.mpr ⟨Polynomial.C (algebraMap D L ϖ)⁻¹, by
      rw [← Polynomial.C_mul, mul_inv_cancel₀ hϖL_ne, Polynomial.C_1]⟩
  exact isLocalization_away_integralClosure_of_clear (A := D[X]) (B := L[X]) (M := M)
    (Polynomial.C ϖ) hunit (fun p => by
      obtain ⟨N, a, h⟩ := poly_clear_away (D := D) (L := L) (ϖ := ϖ) p
      exact ⟨N, a, by
        change (Polynomial.map (algebraMap D L) (Polynomial.C ϖ)) ^ N * p = Polynomial.map (algebraMap D L) a
        rw [Polynomial.map_C]; exact h⟩)

/-- Helper: `P1InfSubalg K D M → P1InfSubalg K L M` is `Away ϖ`. -/
private lemma isLoc_icInf_away {K D L M : Type} [CommRing K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Field L] [CommRing M]
    [Algebra K D] [Algebra K L] [Algebra K M] [Algebra D L]
    [Algebra D[T;T⁻¹] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLM : ∀ b : D[T;T⁻¹], algebraMap L[T;T⁻¹] M (FptCech.laurentBaseChangeAlgHom K D L b) =
      algebraMap D[T;T⁻¹] M b)
    {ϖ : D} (hϖ : Irreducible ϖ) :
    let hDL : ∀ p : D[X], invPolyToM K L M (Polynomial.map (algebraMap D L) p) = invPolyToM K D M p := fun p => by
      induction p using Polynomial.induction_on' with
      | add u v hu hv => simp only [Polynomial.map_add, map_add, hu, hv]
      | monomial k d =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, invPolyToM, AlgHom.comp_apply,
          IsScalarTower.coe_toAlgHom', map_mul, map_pow,
          FptCech.toLaurentInvAlgHom_C, FptCech.toLaurentInvAlgHom_X]
        rw [← hLM (LaurentPolynomial.C d), ← hLM (LaurentPolynomial.T (-1)),
          FptCech.laurentBaseChangeAlgHom_C, FptCech.laurentBaseChangeAlgHom_T]
    let inc : ↥(P1InfSubalg K D M) →ₐ[K] ↥(P1InfSubalg K L M) :=
      { toFun := fun x => ⟨x.1, by
          let _ : Algebra D[X] L[X] := (Polynomial.mapRingHom (algebraMap D L)).toAlgebra
          let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
          let _ : Algebra L[X] M := (invPolyToM K L M).toRingHom.toAlgebra
          have _ : IsScalarTower D[X] L[X] M := IsScalarTower.of_algebraMap_eq fun p => (hDL p).symm
          exact x.2.tower_top (R := D[X])⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    @IsLocalization.Away ↥(P1InfSubalg K D M) _
      ⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ), by
        let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
        have h : algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ) = algebraMap D[X] M (Polynomial.C ϖ) := by
          change _ = algebraMap D[T;T⁻¹] M (FptCech.toLaurentInvAlgHom K D (Polynomial.C ϖ))
          rw [FptCech.toLaurentInvAlgHom_C]
        rw [h]; exact isIntegral_algebraMap⟩
      ↥(P1InfSubalg K L M) _ inc.toRingHom.toAlgebra := by
  intro hDL inc
  let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
  let _ : Algebra L[X] M := (invPolyToM K L M).toRingHom.toAlgebra
  have _ : IsScalarTower K D[X] M :=
    IsScalarTower.of_algebraMap_eq fun c => ((invPolyToM K D M).commutes c).symm
  have _ : IsScalarTower K L[X] M :=
    IsScalarTower.of_algebraMap_eq fun c => ((invPolyToM K L M).commutes c).symm
  have h := isLoc_icPoly_away (K := K) (D := D) (L := L) (M := M) hDL hϖ
  have hmemC : algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ) ∈ P1InfSubalg K D M := by
    change IsIntegral D[X] (algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ))
    have hEq : algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ) = algebraMap D[X] M (Polynomial.C ϖ) := by
      change _ = algebraMap D[T;T⁻¹] M (FptCech.toLaurentInvAlgHom K D (Polynomial.C ϖ))
      rw [FptCech.toLaurentInvAlgHom_C]
    rw [hEq]; exact isIntegral_algebraMap
  have hC : (⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ), hmemC⟩ : ↥(P1InfSubalg K D M)) =
      ⟨algebraMap D[X] M (Polynomial.C ϖ), isIntegral_algebraMap⟩ := Subtype.ext (by
    change algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ) =
      algebraMap D[T;T⁻¹] M (FptCech.toLaurentInvAlgHom K D (Polynomial.C ϖ))
    rw [FptCech.toLaurentInvAlgHom_C])
  dsimp only at h
  rw [show (⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ), _⟩ : ↥(P1InfSubalg K D M)) =
      ⟨algebraMap D[X] M (Polynomial.C ϖ), isIntegral_algebraMap⟩ from hC]
  exact h

/-- Helper: `integralClosure D[T;T⁻¹] M → integralClosure L[T;T⁻¹] M` is `Away ϖ`. -/
private lemma isLoc_icLaurent_away {K D L M : Type} [CommRing K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Field L] [CommRing M]
    [Algebra K D] [Algebra K L] [Algebra K M] [Algebra D L]
    [Algebra D[T;T⁻¹] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLM : ∀ b : D[T;T⁻¹], algebraMap L[T;T⁻¹] M (FptCech.laurentBaseChangeAlgHom K D L b) =
      algebraMap D[T;T⁻¹] M b)
    {ϖ : D} (hϖ : Irreducible ϖ) :
    let inc : ↥(integralClosure D[T;T⁻¹] M) →ₐ[K] ↥(integralClosure L[T;T⁻¹] M) :=
      { toFun := fun x => ⟨x.1, by
          let _ : Algebra D[T;T⁻¹] L[T;T⁻¹] := (FptCech.laurentBaseChangeAlgHom K D L).toRingHom.toAlgebra
          have _ : IsScalarTower D[T;T⁻¹] L[T;T⁻¹] M := IsScalarTower.of_algebraMap_eq fun b => (hLM b).symm
          exact x.2.tower_top (R := D[T;T⁻¹])⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        commutes' := fun c => Subtype.ext (by
          simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[T;T⁻¹] M]) }
    @IsLocalization.Away ↥(integralClosure D[T;T⁻¹] M) _
      ⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ), isIntegral_algebraMap⟩
      ↥(integralClosure L[T;T⁻¹] M) _ inc.toRingHom.toAlgebra := by
  have _ : IsLocalization.Away ϖ L := isLocalization_away_of_dvr_irreducible hϖ
  let _ : Algebra D[T;T⁻¹] L[T;T⁻¹] := (FptCech.laurentBaseChangeAlgHom K D L).toRingHom.toAlgebra
  have _ : IsScalarTower D[T;T⁻¹] L[T;T⁻¹] M := IsScalarTower.of_algebraMap_eq fun b => (hLM b).symm
  have hϖL_ne : algebraMap D L ϖ ≠ 0 := fun h0 =>
    hϖ.ne_zero (IsFractionRing.injective D L (h0.trans (map_zero _).symm))
  have hunit : IsUnit (algebraMap D[T;T⁻¹] L[T;T⁻¹] (LaurentPolynomial.C ϖ)) := by
    change IsUnit (FptCech.laurentBaseChangeAlgHom K D L (LaurentPolynomial.C ϖ))
    rw [FptCech.laurentBaseChangeAlgHom_C]
    exact isUnit_iff_exists_inv.mpr ⟨LaurentPolynomial.C (algebraMap D L ϖ)⁻¹, by
      rw [← map_mul, mul_inv_cancel₀ hϖL_ne, map_one]⟩
  exact isLocalization_away_integralClosure_of_clear (A := D[T;T⁻¹]) (B := L[T;T⁻¹]) (M := M)
    (LaurentPolynomial.C ϖ) hunit (fun b => by
      obtain ⟨N, a, h⟩ := laurent_clear_away (K := K) (D := D) (L := L) (ϖ := ϖ) b
      exact ⟨N, a, by
        change (FptCech.laurentBaseChangeAlgHom K D L (LaurentPolynomial.C ϖ)) ^ N * b =
          FptCech.laurentBaseChangeAlgHom K D L a
        rw [FptCech.laurentBaseChangeAlgHom_C]; exact h⟩)

private theorem integralP1LocBundle_proof : IntegralP1LocBundle where
  isLoc_icPoly_icLaurent := @isLoc_icPoly_icLaurent
  isLoc_icInf_icLaurent := @isLoc_icInf_icLaurent
  isLoc_icPoly_away := @isLoc_icPoly_away
  isLoc_icInf_away := @isLoc_icInf_away
  isLoc_icLaurent_away := @isLoc_icLaurent_away

end BuildIntegralP1LocProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.IntegralP1LocBundle :=
  FptGlobalOneForm.integralP1LocBundle_proof
