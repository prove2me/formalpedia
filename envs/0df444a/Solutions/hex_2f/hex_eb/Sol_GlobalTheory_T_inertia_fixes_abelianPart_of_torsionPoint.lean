-- Prove2me | solution 1 for GlobalTheory.T.inertia_fixes_abelianPart_of_torsionPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:48.277487+00:00
-- url     : https://prove2.me/submissions/f58af2c3-24b9-47ab-b08f-07a649d3f6b0

import Mathlib
import Definitions.hex_91.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaFixesAbelianPartOfTorsionPoint
import Mathlib
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneratorValues
import Definitions.hex_90.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertiaFixesAbelianPartOfTorsionPointStatement
import Theorems.hex_0c.hex_f9.Thm_GlobalTheory_InertiaFix_sigma_fixes_abelianPart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D : DegPre R), D.TauBimult →
    ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (O : ValuationSubring F) (φ : R →+* O),
    (∀ r, (φ r : F) = algebraMap (FractionRing R) F (algebraMap R (FractionRing R) r)) →
    ∀ (k : ℕ), IsUnit (k : O) → ∀ (σ : F →ₐ[FractionRing R] F), (∀ x ∈ O, O.valuation (σ x - x) < 1) →
    ∀ p : QkPt D F k, spMap σ.toRingHom ≫ p.g.b.left = p.g.b.left := by
  first | exact @GlobalTheory.InertiaFix.sigma_fixes_abelianPart | exact GlobalTheory.InertiaFix.sigma_fixes_abelianPart | (intros; apply GlobalTheory.InertiaFix.sigma_fixes_abelianPart <;> assumption)
end _root_.GlobalTheory.T
