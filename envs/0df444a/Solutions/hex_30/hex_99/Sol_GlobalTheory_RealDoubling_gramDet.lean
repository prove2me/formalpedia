-- Prove2me | solution 1 for GlobalTheory.RealDoubling.gramDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T19:07:13.397976+00:00
-- url     : https://prove2.me/submissions/74f4276e-2538-4911-9a4c-96460a68e34a

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
import Definitions.hex_e0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCartanDecompositionStatement
import Definitions.hex_c3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoshProductDetStatement
import Definitions.hex_96.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameInUnitaryStatement
import Definitions.hex_7c.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelStabilizerArchStatement
import Definitions.hex_84.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RealDoublingNorm
import Theorems.hex_6c.hex_a3.Thm_GlobalTheory_RealDoubling_det_cartan
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4b.hex_99.Thm_GlobalTheory_T_cosh_product_det
import Theorems.hex_a4.hex_09.Thm_GlobalTheory_T_exists_cartan_decomposition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RealDoubling
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
namespace GlobalTheory.RealDoubling
theorem _root_.solution : GramDet := fun n ε g hg =>
  ⟨GlobalTheory.T.exists_cartan_decomposition n ε g hg, fun X hX => (det_cartan hX).trans (GlobalTheory.T.cosh_product_det n ε X hX.1)⟩
end GlobalTheory.RealDoubling
