-- Prove2me | Definitions.hex_07.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitSubOfIsSplitting
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsUnitSubOfIsSplitting
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:44:25.283996+00:00
-- url     : https://prove2.me/theorems/07ddfacd-e8b0-51b2-b1f9-672492dc8550
-- title:
--   Exists Is Unit Sub Of Is Splitting
-- statement:
--   Definitions and structural lemmas for Exists Is Unit Sub Of Is Splitting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsUnitSubOfIsSplitting.lean

import Mathlib
import Definitions.hex_c7.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTangentEquiv
import Definitions.hex_3d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSecOfActionStatement
import Definitions.hex_c5.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenDecompositionVectorBundle
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi
  ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.LieMet GlobalTheory.Points GlobalTheory.GradedPieces
  GlobalTheory.LieVB GlobalTheory.VB
open GlobalTheory.Twist (resM resM_resM resM_self app_resM)
namespace GlobalTheory.LocM.LieEig
end GlobalTheory.LocM.LieEig
namespace GlobalTheory.LocM.LieEig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.LocM.LieEig


