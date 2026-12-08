-- Prove2me | solution 3 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_gam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:56:58.950278+00:00
-- url     : https://prove2.me/submissions/9aadec91-a22c-400e-87b9-ed01de1efa95

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
theorem solution (Lev : Level LL Ks Δ) (f : Amb LL Ks D) (i : ℤ) :
    cf (Lev.γ f) i = Ti Lev D i (cf f i) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Lev; first | rfl | omega | ring | norm_num | simp_all | grind)
