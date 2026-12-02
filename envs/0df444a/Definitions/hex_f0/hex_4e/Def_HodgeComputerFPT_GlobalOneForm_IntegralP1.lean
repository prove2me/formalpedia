-- Prove2me | Definitions.hex_f0.hex_4e.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1
-- name    : HodgeComputerFPT_GlobalOneForm_IntegralP1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T18:26:11.0672+00:00
-- url     : https://prove2.me/theorems/f04ef6e5-9126-569e-8a91-e91205c13476
-- title:
--   HodgeComputer definitions: GlobalOneForm IntegralP1
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFPT_GlobalOneForm_IntegralP1` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptGlobalOneForm.lean

import Definitions.hex_90.hex_c7.Def_HodgeComputerFPT_GlobalOneForm_IntegralP1Loc
import Theorems.hex_22.hex_53.Thm_HodgeComputer_FourPlusTwoResidual_Proof_globalOneForm_integralP1_loc

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped Polynomial LaurentPolynomial TensorProduct

namespace FptGlobalOneForm

section BuildIntegralP1Defs

lemma isLoc_icPoly_icLaurent {K D M : Type} [CommRing K] [CommRing D] [CommRing M]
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
      ↥(integralClosure D[T;T⁻¹] M) _ inc.toRingHom.toAlgebra :=
  IntegralP1LocBundle.isLoc_icPoly_icLaurent HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_loc

lemma isLoc_icInf_icLaurent {K D M : Type} [CommRing K] [CommRing D] [CommRing M]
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
      ↥(integralClosure D[T;T⁻¹] M) _ inc.toRingHom.toAlgebra :=
  IntegralP1LocBundle.isLoc_icInf_icLaurent HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_loc

lemma isLoc_icPoly_away {K D L M : Type} [CommRing K]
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
      ↥(integralClosure L[X] M) _ inc.toRingHom.toAlgebra :=
  IntegralP1LocBundle.isLoc_icPoly_away HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_loc hDL hϖ

lemma isLoc_icInf_away {K D L M : Type} [CommRing K]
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
      ↥(P1InfSubalg K L M) _ inc.toRingHom.toAlgebra :=
  IntegralP1LocBundle.isLoc_icInf_away HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_loc hLM hϖ

lemma isLoc_icLaurent_away {K D L M : Type} [CommRing K]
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
      ↥(integralClosure L[T;T⁻¹] M) _ inc.toRingHom.toAlgebra :=
  IntegralP1LocBundle.isLoc_icLaurent_away HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_integralP1_loc hLM hϖ

noncomputable abbrev integralP1GlueData
    (K D M : Type) [Field K] [CommRing D] [Field M]
    [Algebra K D] [Algebra K M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower D[X] D[T;T⁻¹] M] :
    GlueTwoAffineData K where
  B₀ := ↥(integralClosure D[X] M)
  B₁ := ↥(P1InfSubalg K D M)
  B₀₁ := ↥(integralClosure D[T;T⁻¹] M)
  inc₀ :=
    { toFun := fun x => ⟨x.1, x.2.tower_top (R := D[X])⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[X] M]) }
  inc₁ :=
    { toFun := fun x => ⟨x.1, by
        let _ : Algebra D[X] D[T;T⁻¹] := (FptCech.toLaurentInvAlgHom K D).toRingHom.toAlgebra
        let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
        have _ : IsScalarTower D[X] D[T;T⁻¹] M := IsScalarTower.of_algebraMap_eq fun _ => rfl
        exact x.2.tower_top (R := D[X])⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[T;T⁻¹] M]) }
  s₀ := ⟨algebraMap D[X] M Polynomial.X, isIntegral_algebraMap⟩
  s₁ := ⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)), by
    let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
    have h : algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)) = algebraMap D[X] M Polynomial.X := by
      change _ = algebraMap D[T;T⁻¹] M (FptCech.toLaurentInvAlgHom K D Polynomial.X)
      rw [FptCech.toLaurentInvAlgHom_X]
    rw [h]; exact isIntegral_algebraMap⟩
  hloc₀ := isLoc_icPoly_icLaurent (K := K) (D := D) (M := M)
  hloc₁ := isLoc_icInf_icLaurent (K := K) (D := D) (M := M)
  hinv := Subtype.ext (by
    change algebraMap D[X] M Polynomial.X * algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)) = 1
    rw [IsScalarTower.algebraMap_apply D[X] D[T;T⁻¹] M]
    change algebraMap D[T;T⁻¹] M (Polynomial.toLaurent Polynomial.X) *
      algebraMap D[T;T⁻¹] M (LaurentPolynomial.T (-1)) = 1
    rw [Polynomial.toLaurent_X, ← map_mul, ← LaurentPolynomial.T_add]
    simp)

/-- Global section `ϖ_X ∈ Γ(X, ⊤)` on `X = (integralP1GlueData K D M).scheme` cutting out `XL`. -/
noncomputable def integralP1VarpiX
    (K D M : Type) [Field K] [CommRing D] [Field M]
    [Algebra K D] [Algebra K M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower D[X] D[T;T⁻¹] M]
    (ϖ : D) : Γ((integralP1GlueData K D M).scheme, ⊤) :=
  (integralP1GlueData K D M).globalSecOfPair
    ⟨algebraMap D[X] M (Polynomial.C ϖ), isIntegral_algebraMap⟩
    ⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ), by
      let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
      have h : algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ) = algebraMap D[X] M (Polynomial.C ϖ) := by
        change _ = algebraMap D[T;T⁻¹] M (FptCech.toLaurentInvAlgHom K D (Polynomial.C ϖ))
        rw [FptCech.toLaurentInvAlgHom_C]
      rw [h]; exact isIntegral_algebraMap⟩
    (Subtype.ext (by
      change algebraMap D[X] M (Polynomial.C ϖ) = algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ)
      rw [IsScalarTower.algebraMap_apply D[X] D[T;T⁻¹] M]
      exact congrArg (algebraMap D[T;T⁻¹] M) (Polynomial.toLaurent_C ϖ)))

/-- Helper: `secEquiv0` evaluation of `integralP1VarpiX`. -/
lemma integralP1VarpiX_secEquiv0
    (K D M : Type) [Field K] [CommRing D] [Field M]
    [Algebra K D] [Algebra K M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower D[X] D[T;T⁻¹] M]
    (ϖ : D) :
    (integralP1GlueData K D M).secEquiv0
        (HodgeComputer.CechDeRham.secRes (integralP1GlueData K D M).sX le_top (integralP1VarpiX K D M ϖ)) =
      (⟨algebraMap D[X] M (Polynomial.C ϖ), isIntegral_algebraMap⟩ : ↥(integralClosure D[X] M)) :=
  (integralP1GlueData K D M).secEquiv0_globalSecOfPair _ _ _

/-- Helper: `secEquiv1` evaluation of `integralP1VarpiX`. -/
lemma integralP1VarpiX_secEquiv1
    (K D M : Type) [Field K] [CommRing D] [Field M]
    [Algebra K D] [Algebra K M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower D[X] D[T;T⁻¹] M]
    (ϖ : D) :
    (integralP1GlueData K D M).secEquiv1
        (HodgeComputer.CechDeRham.secRes (integralP1GlueData K D M).sX le_top (integralP1VarpiX K D M ϖ)) =
      (⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ), by
        let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
        have h : algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ) = algebraMap D[X] M (Polynomial.C ϖ) := by
          change _ = algebraMap D[T;T⁻¹] M (FptCech.toLaurentInvAlgHom K D (Polynomial.C ϖ))
          rw [FptCech.toLaurentInvAlgHom_C]
        rw [h]; exact isIntegral_algebraMap⟩ : ↥(P1InfSubalg K D M)) :=
  (integralP1GlueData K D M).secEquiv1_globalSecOfPair _ _ _

/-- Helper: `secEquiv01` evaluation of `integralP1VarpiX`. -/
lemma integralP1VarpiX_secEquiv01
    (K D M : Type) [Field K] [CommRing D] [Field M]
    [Algebra K D] [Algebra K M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower D[X] D[T;T⁻¹] M]
    (ϖ : D) :
    (integralP1GlueData K D M).secEquiv01
        (HodgeComputer.CechDeRham.secRes (integralP1GlueData K D M).sX le_top (integralP1VarpiX K D M ϖ)) =
      (⟨algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ), isIntegral_algebraMap⟩ :
        ↥(integralClosure D[T;T⁻¹] M)) := by
  exact ((integralP1GlueData K D M).secEquiv01_globalSecOfPair _ _ _).trans (Subtype.ext (by
    change algebraMap D[X] M (Polynomial.C ϖ) = algebraMap D[T;T⁻¹] M (LaurentPolynomial.C ϖ)
    rw [IsScalarTower.algebraMap_apply D[X] D[T;T⁻¹] M]
    exact congrArg (algebraMap D[T;T⁻¹] M) (Polynomial.toLaurent_C ϖ)))

/-- Generic-fiber open immersion `j : X_L ⟶ X` cutting out `D(ϖ_X)`. -/
noncomputable def integralP1J
    (K D M : Type) [Field K] [CommRing D] [Field M]
    [Algebra K D] [Algebra K M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower D[X] D[T;T⁻¹] M]
    (ϖ : D) :
    (((integralP1GlueData K D M).scheme.basicOpen (integralP1VarpiX K D M ϖ)).toScheme) ⟶
      (integralP1GlueData K D M).scheme :=
  ((integralP1GlueData K D M).scheme.basicOpen (integralP1VarpiX K D M ϖ)).ι

/-- Canonical `K`-algebra equivalence `Sec (j ≫ sX) (j ⁻¹ᵁ (U₀ ⊓ U₁)) ≃ₐ[K] integralClosure L[T;T⁻¹] M`. -/
noncomputable def integralP1OverlapEquivL
    {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ) :
    let G := integralP1GlueData K D M
    let j := integralP1J K D M ϖ
    HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ (G.U₀ ⊓ G.U₁)) ≃ₐ[K] ↥(integralClosure L[T;T⁻¹] M) := by
  intro G j
  have hLM : ∀ b : D[T;T⁻¹], algebraMap L[T;T⁻¹] M (FptCech.laurentBaseChangeAlgHom K D L b) =
      algebraMap D[T;T⁻¹] M b := fun b => by
    rw [IsScalarTower.algebraMap_apply L[T;T⁻¹] F M, IsScalarTower.algebraMap_apply D[T;T⁻¹] F M]
    exact congrArg (algebraMap F M) (AlgHom.congr_fun hLF b)
  let inc01L : G.B₀₁ →ₐ[K] ↥(integralClosure L[T;T⁻¹] M) :=
    { toFun := fun x => ⟨x.1, by
        let _ : Algebra D[T;T⁻¹] L[T;T⁻¹] := (FptCech.laurentBaseChangeAlgHom K D L).toRingHom.toAlgebra
        have _ : IsScalarTower D[T;T⁻¹] L[T;T⁻¹] M := IsScalarTower.of_algebraMap_eq fun b => (hLM b).symm
        exact x.2.tower_top (R := D[T;T⁻¹])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        change (algebraMap K ↥(integralClosure D[T;T⁻¹] M) c).1 =
          (algebraMap K ↥(integralClosure L[T;T⁻¹] M) c).1
        simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[T;T⁻¹] M]) }
  exact GlueTwoAffineData.secEquivBasicOpenAway G.sX (integralP1VarpiX K D M ϖ)
    G.isAffineOpen_U₀_inf_U₁ G.secEquiv01 inc01L (by
      rw [integralP1VarpiX_secEquiv01 K D M ϖ]
      exact isLoc_icLaurent_away (K := K) (D := D) (L := L) (M := M) hLM hϖ)

lemma integralP1OverlapEquivL_pullback
    {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ)
    (x : HodgeComputer.CechDeRham.Sec (integralP1GlueData K D M).sX
      ((integralP1GlueData K D M).U₀ ⊓ (integralP1GlueData K D M).U₁)) :
    (integralP1OverlapEquivL hLF ϖ hϖ
      (HodgeComputer.CechDeRham.secPullback (f := integralP1J K D M ϖ)
        (sX := integralP1J K D M ϖ ≫ (integralP1GlueData K D M).sX)
        (sY := (integralP1GlueData K D M).sX) rfl
        (U := (integralP1GlueData K D M).U₀ ⊓ (integralP1GlueData K D M).U₁)
        (V := integralP1J K D M ϖ ⁻¹ᵁ ((integralP1GlueData K D M).U₀ ⊓ (integralP1GlueData K D M).U₁))
        (le_refl _) x)).1 =
      ((integralP1GlueData K D M).secEquiv01 x).1 := by
  unfold integralP1OverlapEquivL
  exact congrArg Subtype.val
    (GlueTwoAffineData.secEquivBasicOpenAway_pullback _ _ _ _ _ _ x)

lemma integralP1_hLM {K D L F M : Type} [Field K] [CommRing D] [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D[T;T⁻¹] F] [Algebra L[T;T⁻¹] F] [Algebra F M]
    [Algebra D[T;T⁻¹] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L] [IsScalarTower K D[T;T⁻¹] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower D[T;T⁻¹] F M] [IsScalarTower L[T;T⁻¹] F M]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F) (b : D[T;T⁻¹]) :
    algebraMap L[T;T⁻¹] M (FptCech.laurentBaseChangeAlgHom K D L b) = algebraMap D[T;T⁻¹] M b := by
  rw [IsScalarTower.algebraMap_apply L[T;T⁻¹] F M, IsScalarTower.algebraMap_apply D[T;T⁻¹] F M]
  exact congrArg (algebraMap F M) (AlgHom.congr_fun hLF b)

lemma integralP1_hDL {K D L M : Type} [Field K] [CommRing D] [Field L] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K M] [Algebra D L]
    [Algebra D[X] M] [Algebra D[T;T⁻¹] M] [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L] [IsScalarTower D[X] D[T;T⁻¹] M] [IsScalarTower L[X] L[T;T⁻¹] M]
    (hLM : ∀ b : D[T;T⁻¹], algebraMap L[T;T⁻¹] M (FptCech.laurentBaseChangeAlgHom K D L b) =
      algebraMap D[T;T⁻¹] M b) (p : D[X]) :
    algebraMap L[X] M (Polynomial.map (algebraMap D L) p) = algebraMap D[X] M p := by
  rw [IsScalarTower.algebraMap_apply L[X] L[T;T⁻¹] M, IsScalarTower.algebraMap_apply D[X] D[T;T⁻¹] M, ← hLM]
  congr 1
  change Polynomial.toLaurent (Polynomial.map (algebraMap D L) p) =
    FptCech.laurentBaseChangeAlgHom K D L (Polynomial.toLaurent p)
  induction p using Polynomial.induction_on' with
  | add u v hu hv => simp only [Polynomial.map_add, map_add, hu, hv]
  | monomial k d =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow,
      Polynomial.toLaurent_C, Polynomial.toLaurent_X,
      FptCech.laurentBaseChangeAlgHom_C, FptCech.laurentBaseChangeAlgHom_T]

lemma integralP1_hDL_inf {K D L M : Type} [Field K] [CommRing D] [Field L] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K M] [Algebra D L]
    [Algebra D[T;T⁻¹] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L] [IsScalarTower K D[T;T⁻¹] M] [IsScalarTower K L[T;T⁻¹] M]
    (hLM : ∀ b : D[T;T⁻¹], algebraMap L[T;T⁻¹] M (FptCech.laurentBaseChangeAlgHom K D L b) =
      algebraMap D[T;T⁻¹] M b) (p : D[X]) :
    invPolyToM K L M (Polynomial.map (algebraMap D L) p) = invPolyToM K D M p := by
  induction p using Polynomial.induction_on' with
  | add u v hu hv => simp only [Polynomial.map_add, map_add, hu, hv]
  | monomial k d =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, invPolyToM, AlgHom.comp_apply,
      IsScalarTower.coe_toAlgHom', map_mul, map_pow,
      FptCech.toLaurentInvAlgHom_C, FptCech.toLaurentInvAlgHom_X]
    rw [← hLM (LaurentPolynomial.C d), ← hLM (LaurentPolynomial.T (-1)),
      FptCech.laurentBaseChangeAlgHom_C, FptCech.laurentBaseChangeAlgHom_T]

def integralP1Equiv0L
    {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ) :
    let G := integralP1GlueData K D M
    let j := integralP1J K D M ϖ
    HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₀) ≃ₐ[K] ↥(integralClosure L[X] M) := by
  intro G j
  have hDL := integralP1_hDL (K := K) (D := D) (L := L) (M := M)
    (integralP1_hLM (K := K) (D := D) (L := L) (F := F) (M := M) hLF)
  let inc0L : G.B₀ →ₐ[K] ↥(integralClosure L[X] M) :=
    { toFun := fun x => ⟨x.1, by
        let _ : Algebra D[X] L[X] := (Polynomial.mapRingHom (algebraMap D L)).toAlgebra
        have _ : IsScalarTower D[X] L[X] M := IsScalarTower.of_algebraMap_eq fun p => (hDL p).symm
        exact x.2.tower_top (R := D[X])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun c => Subtype.ext (by
        change (algebraMap K ↥(integralClosure D[X] M) c).1 =
          (algebraMap K ↥(integralClosure L[X] M) c).1
        simp only [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply K D[X] M]) }
  exact GlueTwoAffineData.secEquivBasicOpenAway G.sX (integralP1VarpiX K D M ϖ)
    G.isAffineOpen_U₀ G.secEquiv0 inc0L (by
      rw [integralP1VarpiX_secEquiv0 K D M ϖ]
      exact isLoc_icPoly_away (K := K) (D := D) (L := L) (M := M) hDL hϖ)

def integralP1Equiv1L
    {K D L F M : Type} [Field K] [CharZero K]
    [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Field L] [Field F] [Field M]
    [Algebra K D] [Algebra K L] [Algebra K F] [Algebra K M]
    [Algebra D L] [Algebra D F] [Algebra L F]
    [Algebra D[X] F] [Algebra D[T;T⁻¹] F]
    [Algebra L[X] F] [Algebra L[T;T⁻¹] F]
    [Algebra F M] [Algebra D[X] M] [Algebra D[T;T⁻¹] M]
    [Algebra L[X] M] [Algebra L[T;T⁻¹] M]
    [IsScalarTower K D L]
    [IsScalarTower K D[X] F] [IsScalarTower K D[T;T⁻¹] F]
    [IsScalarTower K L[X] F] [IsScalarTower K L[T;T⁻¹] F]
    [IsScalarTower K F M] [IsScalarTower K D[X] M] [IsScalarTower K D[T;T⁻¹] M]
    [IsScalarTower K L[X] M] [IsScalarTower K L[T;T⁻¹] M]
    [IsScalarTower D[X] D[T;T⁻¹] F] [IsScalarTower D[X] F M] [IsScalarTower D[T;T⁻¹] F M]
    [IsScalarTower D[X] D[T;T⁻¹] M]
    [IsScalarTower L[X] L[T;T⁻¹] F] [IsScalarTower L[X] F M] [IsScalarTower L[T;T⁻¹] F M]
    [IsScalarTower L[X] L[T;T⁻¹] M]
    [IsFractionRing D L]
    (hLF : (IsScalarTower.toAlgHom K L[T;T⁻¹] F).comp (FptCech.laurentBaseChangeAlgHom K D L) =
      IsScalarTower.toAlgHom K D[T;T⁻¹] F)
    (ϖ : D) (hϖ : Irreducible ϖ) :
    let G := integralP1GlueData K D M
    let j := integralP1J K D M ϖ
    HodgeComputer.CechDeRham.Sec (j ≫ G.sX) (j ⁻¹ᵁ G.U₁) ≃ₐ[K] ↥(P1InfSubalg K L M) := by
  intro G j
  have hLM := integralP1_hLM (K := K) (D := D) (L := L) (F := F) (M := M) hLF
  have hDL_inf := integralP1_hDL_inf (K := K) (D := D) (L := L) (M := M) hLM
  let inc1L : G.B₁ →ₐ[K] ↥(P1InfSubalg K L M) :=
    { toFun := fun x => ⟨x.1, by
        let _ : Algebra D[X] L[X] := (Polynomial.mapRingHom (algebraMap D L)).toAlgebra
        let _ : Algebra D[X] M := (invPolyToM K D M).toRingHom.toAlgebra
        let _ : Algebra L[X] M := (invPolyToM K L M).toRingHom.toAlgebra
        have _ : IsScalarTower D[X] L[X] M := IsScalarTower.of_algebraMap_eq fun p => (hDL_inf p).symm
        exact x.2.tower_top (R := D[X])⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact GlueTwoAffineData.secEquivBasicOpenAway G.sX (integralP1VarpiX K D M ϖ)
    G.isAffineOpen_U₁ G.secEquiv1 inc1L (by
      rw [integralP1VarpiX_secEquiv1 K D M ϖ]
      exact isLoc_icInf_away (K := K) (D := D) (L := L) (M := M) hLM hϖ)

end BuildIntegralP1Defs

end FptGlobalOneForm


