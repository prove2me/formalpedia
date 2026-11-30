-- Prove2me | solution 1 for Formalism.IndefR.NX.hkN_comm_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:37:37.544137+00:00
-- url     : https://prove2.me/submissions/29587619-861a-470d-a51c-8a3729bceddf

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_59.hex_01.Thm_Formalism_IndefR_NX_opAt_comm_diff
import Theorems.hex_f3.hex_9b.Thm_Formalism_IndefR_NX_Kv_comm
import Theorems.hex_aa.hex_af.Thm_Formalism_UG_Final_HeckeActMem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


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
theorem _root_.solution {v' : HeightOneSpectrum (𝓞 F)} (ι : GL (Fin n) (v.adicCompletion F) →* G)
    (ι' : GL (Fin n) (v'.adicCompletion F) →* G) (hc : ∀ a b, ι a * ι' b = ι' b * ι a)
    {χ : GL (Fin n) (v.adicCompletion F) →* ℂ} {χ' : GL (Fin n) (v'.adicCompletion F) →* ℂ}
    (hχ : ∀ κ ∈ Kv v n, χ κ = 1) (hχ' : ∀ κ ∈ Kv v' n, χ' κ = 1)
    {ϖ : v.adicCompletion F} {ϖ' : v'.adicCompletion F} (hϖ : ϖ ≠ 0) (hϖ' : ϖ' ≠ 0) (k k' : ℕ) (φ : G → W) :
    hkN ι χ ϖ k (hkN ι' χ' ϖ' k' φ) = hkN ι' χ' ϖ' k' (hkN ι χ ϖ k φ) :=
  opAt_comm_diff (Kv_comm v n) (Kv_comm v' n) (hkN_fun_mem hχ hϖ k) (hkN_fun_mem hχ' hϖ' k') hc φ
end Formalism.IndefR.NX
