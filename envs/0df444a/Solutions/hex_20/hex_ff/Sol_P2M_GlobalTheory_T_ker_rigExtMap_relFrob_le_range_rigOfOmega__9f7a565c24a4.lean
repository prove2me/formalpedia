-- Prove2me | solution 1 for P2M_GlobalTheory_T_ker_rigExtMap_relFrob_le_range_rigOfOmega__9f7a565c24a4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:38:41.322621+00:00
-- url     : https://prove2.me/submissions/9d798f01-4e26-4721-9a14-0f441954fac4

import Mathlib
import Definitions.hex_32.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerRigExtMapRelFrobLeRangeRigOfOmega
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_d0.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerRigExtMapRelFrobLeRangeRigOfOmegaStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_bf.hex_ff.Thm_GlobalTheory_PDivGroup_ker_rigExtMap_relFrob_le_range_rigOfOmega


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G : PDivGroup p K), LinearMap.ker (rigExtMap (relFrob h G)) ≤ LinearMap.range (frobTwist h G).rigOfOmega := by
  first | exact @GlobalTheory.PDivGroup.ker_rigExtMap_relFrob_le_range_rigOfOmega | exact GlobalTheory.PDivGroup.ker_rigExtMap_relFrob_le_range_rigOfOmega | (intros; apply GlobalTheory.PDivGroup.ker_rigExtMap_relFrob_le_range_rigOfOmega <;> assumption)
end _root_.GlobalTheory.T
