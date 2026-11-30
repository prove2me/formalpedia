-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.e_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:10:15.806722+00:00
-- url     : https://prove2.me/submissions/3dde84f3-d925-4d7b-855a-e641795369eb

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_aa.hex_4f.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Mo_mono
import Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo
import Theorems.hex_d1.hex_9b.Thm_Formalism_L2_SG_Pf_unitaryCongruence_pres1
import Theorems.hex_2f.hex_78.Thm_Formalism_L2_SG_Pf_unitaryCongruence_lt_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 f0 : Fin r → VA I) (z0 : VA I) (bw bwd : Fin k → VA I)
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset) (hcx : K2cong I g e0 z0 bw x) (a : Fin r) :
    ∀ v ∈ Mo I g (e0 '' {b | b.1 < a.1 + 1}),
      (I.fmat x - 1) *ᵥ v ∈ Mo I g (e0 '' {b | b.1 < a.1}) := by
  unfold K2cong at hcx
  refine pres1 I hx g _ _ ?_ (mL_Mo I)
  rintro _ ⟨b, hb, rfl⟩
  exact Mo_mono I (Set.image_mono (lt_sub (Nat.lt_succ_iff.1 hb))) (hcx.1 b)
end Formalism.L2.SG.Pf.unitaryCongruence
