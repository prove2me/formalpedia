-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cst_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:58:51.486214+00:00
-- url     : https://prove2.me/submissions/d1afef68-1ab4-4ebb-b3a1-1c31baedb0e1

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_aa.hex_d8.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_amb_ext
import Theorems.hex_bd.hex_92.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_add
import Theorems.hex_21.hex_98.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (d d' : D) : cstD Ks (d + d') = cstD (LL := LL) Ks d + cstD Ks d' := by
  apply amb_ext
  intro i
  rw [cf_add]
  simp only [cf_cst]
  split_ifs
  · exact TensorProduct.tmul_add _ _ _
  · simp
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
