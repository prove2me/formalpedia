-- Prove2me | solution 1 for GlobalTheory.FockHol.det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:32:31.802507+00:00
-- url     : https://prove2.me/submissions/9f112092-93ee-4192-b032-8b517c39ba25

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockHol
open Matrix
open GlobalTheory.Dec GlobalTheory.JointHarm Formalism.REAL
variable {m : ℕ} {ε : Fin m → Bool}
namespace GlobalTheory.FockHol
theorem _root_.solution {k : Matrix (Fin m) (Fin m) ℂ} (hk : IsUnit k) : k.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 hk).ne_zero
end GlobalTheory.FockHol
