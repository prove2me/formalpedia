-- Prove2me | solution 1 for GlobalTheory.Formalism.L2.Col.HostOk.conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:23:51.606648+00:00
-- url     : https://prove2.me/submissions/486c8deb-7f5c-48b9-b885-a08bf07b0a81

import Mathlib
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_eb.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OverOnePrimeOfCardLeOne
import Definitions.hex_b8.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivOfMem
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_d5.hex_4e.Thm_Formalism_FrobeniusOrbits_conjE_apply
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.Formalism.L2.Col
open _root_.Formalism.BasicNotions _root_.Formalism.L2.Host _root_.Formalism.FrobeniusOrbits
open _root_.Formalism.L2.DIV
open GlobalTheory GlobalTheory.Formalism GlobalTheory.Formalism.L2 GlobalTheory.Formalism.L2.Col
open GlobalTheory.Formalism.L2.Col.HostOk
variable {R : Ranks} {H : _root_.Formalism.BasicNotions.Host R} (T : Frame H)
namespace GlobalTheory.Formalism.L2.Col.HostOk
theorem _root_.solution (x : H.E) : H.conj (H.conj x) = x := by
  apply H.φ₀.injective
  have h1 := H.conjE_apply H.φ₀ (H.conj x)
  have h2 := H.conjE_apply H.φ₀ x
  refine h1.trans ?_
  show starRingEnd ℂ (H.φ₀ (H.conj x)) = _
  rw [h2, Complex.conj_conj]
end GlobalTheory.Formalism.L2.Col.HostOk
