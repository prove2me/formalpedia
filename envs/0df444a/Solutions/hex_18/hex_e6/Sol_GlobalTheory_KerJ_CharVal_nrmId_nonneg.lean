-- Prove2me | solution 1 for GlobalTheory.KerJ.CharVal.nrmId_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:01:18.457211+00:00
-- url     : https://prove2.me/submissions/07d1f626-c87d-43f7-9f0d-b586524b461b

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_5b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NrmIdNonneg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.CharVal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta NumberField
namespace GlobalTheory.KerJ.CharVal
theorem _root_.solution (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (τ : D.what₂.Tau) (𝔞 : IdE D) :
    0 ≤ nrmId D lam τ 𝔞 :=
  Real.sSup_nonneg (by rintro _ ⟨x, -, rfl⟩; exact norm_nonneg _)
end GlobalTheory.KerJ.CharVal
