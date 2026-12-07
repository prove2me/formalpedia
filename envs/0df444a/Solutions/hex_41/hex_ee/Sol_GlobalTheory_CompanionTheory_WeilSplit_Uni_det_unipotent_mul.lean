-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSplit.Uni.det_unipotent_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:56.508427+00:00
-- url     : https://prove2.me/submissions/0f0ef1df-921a-4667-8911-bef2a60f3463

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormUnitPair
import Definitions.hex_5e.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilWhittakerLeftUnipotent
import Theorems.hex_2b.hex_2f.Thm_GlobalTheory_CompanionTheory_WeilSplit_Uni_unipotent_mul_val_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open Ad3 Ad3.K GlobalTheory.CompanionTheory.WeilSplit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSplit GlobalTheory.CompanionTheory.WeilSplit.Uni
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.WeilSplit.Uni
theorem _root_.solution (x : F) (g : GL (Fin 2) F) : (uni2 x * g).val.det = g.val.det := by
  obtain ⟨h1, h2, h3, h4⟩ := unipotent_mul_val_real x g
  rw [Matrix.det_fin_two, Matrix.det_fin_two, h1, h2, h3, h4]
  ring
end GlobalTheory.CompanionTheory.WeilSplit.Uni
