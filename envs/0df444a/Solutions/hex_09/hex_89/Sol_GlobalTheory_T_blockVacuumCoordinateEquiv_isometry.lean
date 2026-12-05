-- Prove2me | solution 1 for GlobalTheory.T.blockVacuumCoordinateEquiv_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:35:22.399944+00:00
-- url     : https://prove2.me/submissions/c7a76680-908a-445a-b143-948ec9be0e62

import Mathlib
import Definitions.hex_53.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumCoordinateEquivIsometry
import Mathlib
import Definitions.hex_42.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlkLat
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockVacuumCoordinateEquivIsometryStatement
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_BaseVacuum_phi_isom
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
theorem solution : ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (n n' : ℕ) (z z' : TaylorLogMetric.VC D (n * 2) (n' * 2)), TaylorLogMetric.Hf D (TaylorLogMetric.tor0 D cc δ) z z' = stdH B.L (Ix D n n') (phi B n n' z) (phi B n n' z') := by
  first | exact @GlobalTheory.BaseVacuum.phi_isom | exact GlobalTheory.BaseVacuum.phi_isom | (intros; apply GlobalTheory.BaseVacuum.phi_isom <;> assumption)
