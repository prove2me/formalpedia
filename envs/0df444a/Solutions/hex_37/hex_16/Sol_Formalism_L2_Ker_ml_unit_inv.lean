-- Prove2me | solution 1 for Formalism.L2.Ker.ml_unit_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:37:46.555565+00:00
-- url     : https://prove2.me/submissions/b8ab1ba8-bbcd-46ab-977c-254a44704e2f

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_ab.hex_cb.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MlZFacSupport
import Theorems.hex_20.hex_1e.Thm_Formalism_L2_Ker_ml_ne_zero
import Theorems.hex_c5.hex_b0.Thm_Formalism_L2_Ker_ml_int_inv
import Theorems.hex_39.hex_0c.Thm_Formalism_L2_Ker_intAt_of_isUnit
import Theorems.hex_7a.hex_a4.Thm_Formalism_L2_Ker_isUnit_reduction_of_integralAt_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Ker
theorem _root_.solution {u : E} (h : IsUnit (redP P u)) : IsUnit (redP P u⁻¹) :=
  isUnit_reduction_of_integralAt_inv (ml_int_inv h) (by rw [inv_inv]; exact intAt_of_isUnit h) (inv_ne_zero (ml_ne_zero h))
end Formalism.L2.Ker
