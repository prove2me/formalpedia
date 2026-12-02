-- Prove2me | solution 1 for Formalism.IndefR.NX.opAt_comm_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T14:05:49.841389+00:00
-- url     : https://prove2.me/submissions/7f2f0e8e-c955-4356-bbce-00fb2ae1c18f

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_94.hex_c3.Thm_Formalism_IndefR_NX_opAt_comm_same
import Theorems.hex_f3.hex_9b.Thm_Formalism_IndefR_NX_Kv_comm
import Theorems.hex_aa.hex_af.Thm_Formalism_UG_Final_HeckeActMem
import Theorems.hex_0a.hex_2e.Thm_Formalism_UG_Final_HeckeCommGL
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
theorem _root_.solution (ι : GL (Fin n) (v.adicCompletion F) →* G) {f₁ f₂ : GL (Fin n) (v.adicCompletion F) → ℂ}
    (hf₁ : f₁ ∈ Hecke ℂ (Kv v n)) (hf₂ : f₂ ∈ Hecke ℂ (Kv v n)) {φ : G → W}
    (hφ : RightInv (ι '' (Kv v n : Set (GL (Fin n) (v.adicCompletion F)))) φ) :
    opAt ι (Kv v n) f₁ (opAt ι (Kv v n) f₂ φ) = opAt ι (Kv v n) f₂ (opAt ι (Kv v n) f₁ φ) :=
  opAt_comm_same (Kv_comm v n) hf₁ hf₂ (Formalism.UG.Final.HeckeCommGL F v n ℂ f₁ hf₁ f₂ hf₂) hφ
end Formalism.IndefR.NX
