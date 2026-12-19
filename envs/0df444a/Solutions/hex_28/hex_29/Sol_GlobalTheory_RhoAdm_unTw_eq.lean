-- Prove2me | solution 1 for GlobalTheory.RhoAdm.unTw_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T17:26:28.343993+00:00
-- url     : https://prove2.me/submissions/bf3aa93d-9c22-4927-902a-680789af8f73

import Mathlib
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_1a.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThNSpec
import Definitions.hex_5b.hex_ba.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ZetaUr
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixingMulFrobAt
import Definitions.hex_3f.hex_91.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_KatoTwCont
import Definitions.hex_ac.hex_6b.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_LocalFieldAutomorphisms_ValuationIntCastLtOneIff
import Definitions.hex_90.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UntwistedRepresentationOrdinaryTriangularShape
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.CyclotomicQExpansion
open Polynomial
open scoped Matrix MatrixGroups Pointwise
open GlobalTheory GlobalTheory.RhoAdm
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.RhoAdm
theorem _root_.solution (e : ℕ) (W : R2 Ω l) (χ : G ℚ Ω →* (Qbar l)ˣ) :
    unTw W e χ = tw W (cycBar ℚ Ω l ^ (e : ℤ) * χ⁻¹) := by
  rw [zpow_natCast]; rfl
end GlobalTheory.RhoAdm
