-- Prove2me | solution 1 for Formalism.L2.Ker.Test.exp_pi_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:14.673174+00:00
-- url     : https://prove2.me/submissions/ca8b38c2-e63a-459f-9cb7-c98218d41403

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Ker.Test
namespace Formalism.L2.Ker.Test
theorem _root_.solution (k : ℤ) : Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 ∨
    Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = -1 := by
  have h : Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = (-1 : ℂ) ^ k := by
    rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [h]
  rcases Int.even_or_odd k with hk | hk
  · left; exact hk.neg_one_zpow
  · right; exact hk.neg_one_zpow
end Formalism.L2.Ker.Test
