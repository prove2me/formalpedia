-- Prove2me | solution 1 for GlobalTheory.T.twist_product_distributes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:59:50.60917+00:00
-- url     : https://prove2.me/submissions/040c74cb-8471-48de-8ef5-3ae934f0ab0c

import Mathlib
import Definitions.hex_32.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistProductDistributes
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_27.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistProductDistributesStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_CompanionTheory_LeibOrd_Chain_tw
import Theorems.hex_1b.hex_44.Thm_GlobalTheory_CompanionTheory_LeibOrd_giso_tw_prod
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r t : ℕ) (A : GRep k r) (B : GRep k t) (s : ℝ), GIso ((A.prod B).tw s) ((A.tw s).prod (B.tw s)) := by
  first | exact @GlobalTheory.CompanionTheory.LeibOrd.giso_tw_prod | exact GlobalTheory.CompanionTheory.LeibOrd.giso_tw_prod | (intros; apply GlobalTheory.CompanionTheory.LeibOrd.giso_tw_prod <;> assumption)
end _root_.GlobalTheory.T
