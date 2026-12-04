-- Prove2me | solution 1 for GlobalTheory.HWL.FixedBasis.pow_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:26:39.235507+00:00
-- url     : https://prove2.me/submissions/d4a6b71a-8137-4a8e-b691-160aabaaee4f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
import Theorems.hex_80.hex_5b.Thm_P2M_Formalism_BasicNotions_LocAinf___ne_one_c5617a838e7d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
namespace GlobalTheory.HWL.FixedBasis
theorem _root_.solution : Function.Injective fun n : ℕ => (AI.ε - 1) ^ n := by
  refine pow_injective_of_not_isUnit (fun h => ?_) (sub_ne_zero.2 AI.ε_ne_one)
  have h1 := h.map (PreTilt.coeff (O := OC l) (p := l) 0)
  rw [map_sub, AI.ε_coeff, AI.ζ_zero, map_one, map_one, sub_self] at h1
  exact not_isUnit_zero h1
end GlobalTheory.HWL.FixedBasis
