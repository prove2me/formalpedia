-- Prove2me | solution 2 for GlobalTheory.T.orthonormalBasis_blockVacuumLatticeBasisFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:01:34.586548+00:00
-- url     : https://prove2.me/submissions/65fcce94-ec83-40af-80f8-6b7d462cd758

import Mathlib
import Definitions.hex_e6.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalBasisBlockVacuumLatticeBasisFamily
import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_99.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthonormalBasisBlockVacuumLatticeBasisFamilyStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_73.hex_1b.Thm_GlobalTheory_BaseVacuum_onB_bas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.BaseVacuum
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (n n' : ℕ), StandardLatticesGL3.OnB D (bas B n n') := by
  first | exact @GlobalTheory.BaseVacuum.onB_bas | exact GlobalTheory.BaseVacuum.onB_bas | (intros; apply GlobalTheory.BaseVacuum.onB_bas <;> assumption)
end _root_.GlobalTheory.T
