-- Prove2me | solution 1 for GlobalTheory.CongOpen.rsmul_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T18:47:20.479967+00:00
-- url     : https://prove2.me/submissions/46fddde2-9edb-4ff3-9071-8e53cb797d14

import Mathlib
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Definitions.hex_b2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CongruenceUnitsBasisOfNbhds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.UG Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongOpen
variable (L : Type) [Field L] [NumberField L]
local notation "A" => FiniteAdeleRing (𝓞 ℚ) ℚ
namespace GlobalTheory.CongOpen
theorem _root_.solution (a y : A) (x : L) :
    letI : Algebra A (AfE ℚ L) := Algebra.TensorProduct.rightAlgebra
    a • (x ⊗ₜ[ℚ] y : AfE ℚ L) = x ⊗ₜ (a * y) := by
  letI : Algebra A (AfE ℚ L) := Algebra.TensorProduct.rightAlgebra
  rw [Algebra.smul_def]
  show (Algebra.TensorProduct.includeRight a : AfE ℚ L) * _ = _
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
end GlobalTheory.CongOpen
