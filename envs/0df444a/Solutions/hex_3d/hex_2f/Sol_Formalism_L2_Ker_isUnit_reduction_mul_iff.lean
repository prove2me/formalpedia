-- Prove2me | solution 1 for Formalism.L2.Ker.isUnit_reduction_mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:20.568074+00:00
-- url     : https://prove2.me/submissions/f7dd51cf-40bd-4712-80a1-f00c23668139

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_7a.hex_a4.Thm_Formalism_L2_Ker_isUnit_reduction_of_integralAt_inv
import Theorems.hex_39.hex_0c.Thm_Formalism_L2_Ker_intAt_of_isUnit
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Ker
theorem _root_.solution {u : E} (hu : IntAt P u) (hu' : IntAt P u⁻¹) (h0 : u ≠ 0) (y : E) :
    IsUnit (redP P (y * u)) ↔ IsUnit (redP P y) := by
  constructor
  · intro h
    have hy : IntAt P y := by
      have := (intAt_of_isUnit h).mul hu'
      rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one] at this
    rw [reduction_mul hy hu] at h
    exact isUnit_of_mul_isUnit_left h
  · intro h
    rw [reduction_mul (intAt_of_isUnit h) hu]
    exact h.mul (isUnit_reduction_of_integralAt_inv hu hu' h0)
end Formalism.L2.Ker
