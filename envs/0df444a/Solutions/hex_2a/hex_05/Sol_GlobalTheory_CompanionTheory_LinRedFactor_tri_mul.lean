-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinRedFactor.tri_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:16.421917+00:00
-- url     : https://prove2.me/submissions/8ffe1e12-6596-49f6-b5be-6b373ea92c68

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_97.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CartanLocalToGlobal
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_CompanionTheory_LinRedFactor_conj_mul_conj
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRedFactor
open GlobalTheory.LinRed
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LinRedFactor
theorem _root_.solution {U s t : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hs : (Uᴴ * s * U).BlockTriangular id) (ht : (Uᴴ * t * U).BlockTriangular id) :
    (Uᴴ * (s * t) * U).BlockTriangular id := by
  rw [← conj_mul_conj hU]
  exact hs.mul ht
end GlobalTheory.CompanionTheory.LinRedFactor
