-- Prove2me | solution 2 for Formalism.IndefR.NX.opAt_twist_dosetInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:59:11.215157+00:00
-- url     : https://prove2.me/submissions/cac5c2b9-8e6c-4c98-b658-c73c31cbbe15

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_c8.hex_9e.Thm_Formalism_IndefR_NX_twist_dosetInd
import Theorems.hex_bf.hex_04.Thm_Formalism_IndefR_NX_dosetInd_supp
import Theorems.hex_26.hex_55.Thm_Formalism_IndefR_NX_opAt_dosetInd
import Theorems.hex_0f.hex_22.Thm_Formalism_IndefR_NX_opAt_smul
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
variable {G H : Type} [Group G] [Group H] {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
namespace Formalism.IndefR.NX
theorem _root_.solution {ι : H →* G} {KH : Subgroup H} {χ : H →* k} (hχ : ∀ κ ∈ KH, χ κ = 1) {α : H}
    {R : Finset H} (hR : IsDCSys KH α R) {φ : G → W} (hφ : RightInv (ι '' (KH : Set H)) φ) (g : G) :
    opAt ι KH (twist χ (dosetInd k KH α)) φ g = χ α • ∑ γ ∈ R, φ (g * ι γ) := by
  classical
  rw [twist_dosetInd hχ, opAt_smul ι KH _ _ φ g _ (dosetInd_supp hR), opAt_dosetInd hR hφ]
end Formalism.IndefR.NX
