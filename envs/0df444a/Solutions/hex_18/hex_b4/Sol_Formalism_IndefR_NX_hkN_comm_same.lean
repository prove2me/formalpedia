-- Prove2me | solution 1 for Formalism.IndefR.NX.hkN_comm_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T14:05:57.093446+00:00
-- url     : https://prove2.me/submissions/e286f737-ee06-453b-b3ee-43c3e78a9d8a

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_94.hex_c3.Thm_Formalism_IndefR_NX_opAt_comm_same
import Theorems.hex_7e.hex_6e.Thm_Formalism_IndefR_NX_conv_twist_comm
import Theorems.hex_f3.hex_9b.Thm_Formalism_IndefR_NX_Kv_comm
import Theorems.hex_aa.hex_af.Thm_Formalism_UG_Final_HeckeActMem
import Theorems.hex_0a.hex_2e.Thm_Formalism_UG_Final_HeckeCommGL
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_ad.hex_1b.Thm_Formalism_UG_Final_TjMem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
variable {v n} {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]
namespace Formalism.IndefR.NX
theorem _root_.solution (ι : GL (Fin n) (v.adicCompletion F) →* G) {χ : GL (Fin n) (v.adicCompletion F) →* ℂ}
    (hχ : ∀ κ ∈ Kv v n, χ κ = 1) {ϖ : v.adicCompletion F} (hϖ : ϖ ≠ 0) (k k' : ℕ) {φ : G → W}
    (hφ : RightInv (ι '' (Kv v n : Set (GL (Fin n) (v.adicCompletion F)))) φ) :
    hkN ι χ ϖ k (hkN ι χ ϖ k' φ) = hkN ι χ ϖ k' (hkN ι χ ϖ k φ) := by
  have h1 := Formalism.UG.Final.TjMem _ (Ov F v) ϖ ℂ n k hϖ
  have h2 := Formalism.UG.Final.TjMem _ (Ov F v) ϖ ℂ n k' hϖ
  exact opAt_comm_same (Kv_comm v n) (twist_mem hχ h1) (twist_mem hχ h2)
    (conv_twist_comm (Kv_comm v n) χ h1 h2 (Formalism.UG.Final.HeckeCommGL F v n ℂ _ h1 _ h2)) hφ
end Formalism.IndefR.NX
