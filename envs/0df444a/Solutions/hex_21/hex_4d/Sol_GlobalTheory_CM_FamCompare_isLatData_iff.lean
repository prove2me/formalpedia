-- Prove2me | solution 1 for GlobalTheory.CM.FamCompare.isLatData_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:35:04.099161+00:00
-- url     : https://prove2.me/submissions/e09827dd-c59a-483f-8f21-81371f2d0577

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsEtaMeanOfIsKroneckerChar
import Definitions.hex_3a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsConjAction
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniformisationOfPoint
import Definitions.hex_24.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_T2SpacePtsOverOfIsSeparated
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsDerivAt0NotIsDerivAlong
import Definitions.hex_78.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalRootReZeroImSq
import Theorems.hex_c1.hex_61.Thm_GlobalTheory_CM_FamCompare_exists_isPointOf
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.FamCompare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
open scoped TensorProduct
variable {D₁ D₂ D : Datum H} {p q : ℕ} {lp : Fin p → (D₁.La →ₗ[𝓞 E] D.La)} {lm : Fin q → (D₂.La →ₗ[𝓞 E] D.La)}
  {hp : Fin p → 𝓞 E} {hm : Fin q → 𝓞 E} {Λ : ℝ}
namespace GlobalTheory.CM.FamCompare
theorem _root_.solution (X : Blocks D p q) (Λ : ℝ) {g : ℕ} {ty : Fin g → (E →+* ℂ)} (hty : IsTypeFn H D.p D.q ty) :
    EllipticFibrePrincipalData.IsLatData X.1 X.2.1 D X.2.2.1 X.2.2.2.1 X.2.2.2.2.1 X.2.2.2.2.2 Λ ↔
      ∃ (Pe : D.La →+ (Fin g → ℂ)) (hP : IsPeriod D ty Pe) (Z : CMLat hP p q),
        blocks Z = X ∧ (D.p = p ∧ D.q = q) ∧ ∀ j (τ : E →+* ℂ), √‖τ (Z.hh j : E)‖ ≤ Λ := by
  constructor
  · intro h
    obtain ⟨Pe, k⟩ := exists_isPointOf h hty
    obtain ⟨Z, hZ⟩ := (latEquiv k.2.1 p q Λ).surjective ⟨X, h, k⟩
    exact ⟨Pe, k.2.1, Z.1, congrArg Subtype.val hZ, Z.2⟩
  · rintro ⟨Pe, hP, Z, rfl, a, b⟩
    exact isLatData_of_cmLat Z a b
end GlobalTheory.CM.FamCompare
