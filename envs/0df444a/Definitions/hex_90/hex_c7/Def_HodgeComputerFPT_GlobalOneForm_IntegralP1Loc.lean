-- Prove2me | Definitions.hex_90.hex_c7.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1Loc
-- name    : HodgeComputerFPT_GlobalOneForm_IntegralP1Loc
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:23:53.307476+00:00
-- url     : https://prove2.me/theorems/90c7a7bb-6c18-5853-a14c-5706d5ffbabb
-- title:
--   HodgeComputer definitions: GlobalOneForm IntegralP1Loc
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_IntegralP1Loc` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_cf.hex_f0.Def_HodgeComputerFPT_GlobalOneForm_GlueTwoAffineAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

section BuildIntegralP1LocDefs

noncomputable def invPolyToM (K D M : Type) [CommRing K] [CommRing D] [CommRing M]
    [Algebra K D] [Algebra K M] [Algebra D[T;T⁻¹] M] [IsScalarTower K D[T;T⁻¹] M] :
    D[X] →ₐ[K] M :=
  (IsScalarTower.toAlgHom K D[T;T⁻¹] M).comp (FptCech.toLaurentInvAlgHom K D)

/-- Wrapper around `integralClosure D[X] M` for `X ↦ T(-1)` to avoid `Algebra D[X] M` diamonds. -/
abbrev P1InfSubalg (K D M : Type) [CommRing K] [CommRing D] [CommRing M]
    [Algebra K D] [Algebra K M] [Algebra D[T;T⁻¹] M] [IsScalarTower K D[T;T⁻¹] M] :
    Subalgebra K M :=
  letI : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
  haveI : IsScalarTower K D[X] M :=
    IsScalarTower.of_algebraMap_eq fun c => ((invPolyToM K D M).commutes c).symm
  (integralClosure D[X] M).restrictScalars K

/-- Bundled integral-closure localization lemmas (`Part 3C-2a`). -/
structure IntegralP1LocBundle : Prop where
  isLoc_icPoly_icLaurent : ∀ {K D M : Type} [CommRing K] [CommRing D] [CommRing M]
    [Algebra K D] [Algebra K M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower D[X] D[T;T⁻¹] M],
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
      ↥(integralClosure D[T;T⁻¹] M) _ inc.toRingHom.toAlgebra
  isLoc_icInf_icLaurent : ∀ {K D M : Type} [CommRing K] [CommRing D] [CommRing M]
    [Algebra K D] [Algebra K M] [Algebra D[T;T⁻¹] M] [IsScalarTower K D[T;T⁻¹] M],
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
      ↥(integralClosure D[T;T⁻¹] M) _ inc.toRingHom.toAlgebra
  isLoc_icPoly_away : ∀ {K D L M : Type} [CommRing K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Field L] [CommRing M]
    [Algebra K D] [Algebra K L] [Algebra K M] [Algebra D L]
    [Algebra D[X] M] [Algebra L[X] M]
    [IsScalarTower K D L] [IsScalarTower K D[X] M] [IsScalarTower K L[X] M]
    [IsFractionRing D L]
    (hDL : ∀ p : D[X], algebraMap L[X] M (Polynomial.map (algebraMap D L) p) = algebraMap D[X] M p)
    {ϖ : D} (_hϖ : Irreducible ϖ),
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
      ↥(integralClosure L[X] M) _ inc.toRingHom.toAlgebra
  isLoc_icInf_away : ∀ {K D L M : Type} [CommRing K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Field L] [CommRing M]
    [Algebra K D] [Algebra K L] [Algebra K M] [Algebra D L]
    [Algebra D[T;T⁻¹] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLM : ∀ b : D[T;T⁻¹], algebraMap L[T;T⁻¹] M (FptCech.laurentBaseChangeAlgHom K D L b) =
      algebraMap D[T;T⁻¹] M b)
    {ϖ : D} (_hϖ : Irreducible ϖ),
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
      ↥(P1InfSubalg K L M) _ inc.toRingHom.toAlgebra
  isLoc_icLaurent_away : ∀ {K D L M : Type} [CommRing K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [Field L] [CommRing M]
    [Algebra K D] [Algebra K L] [Algebra K M] [Algebra D L]
    [Algebra D[T;T⁻¹] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLM : ∀ b : D[T;T⁻¹], algebraMap L[T;T⁻¹] M (FptCech.laurentBaseChangeAlgHom K D L b) =
      algebraMap D[T;T⁻¹] M b)
    {ϖ : D} (_hϖ : Irreducible ϖ),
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
      ↥(integralClosure L[T;T⁻¹] M) _ inc.toRingHom.toAlgebra

end BuildIntegralP1LocDefs

end FptGlobalOneForm


