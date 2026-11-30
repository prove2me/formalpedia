-- Prove2me | solution 1 for Formalism.IndefR.NX.opAt_dosetInd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:11:52.600215+00:00
-- url     : https://prove2.me/submissions/c0437559-780d-4e5e-8f34-0ce2ccc444a8

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Theorems.hex_26.hex_55.Thm_Formalism_IndefR_NX_opAt_dosetInd
import Theorems.hex_ac.hex_57.Thm_Formalism_IndefR_NX_isDCSys_map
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
theorem _root_.solution [DecidableEq G] {ι : H →* G} (hι : Function.Injective ι) {KH : Subgroup H}
    {K Kc : Subgroup G} (hKH : ∀ a ∈ KH, ι a ∈ K) (hKc : Kc ≤ K) (hdec : ∀ κ ∈ K, ∃ a ∈ KH, ∃ c ∈ Kc, κ = ι a * c)
    (hcomm : ∀ c ∈ Kc, ∀ y, c * ι y = ι y * c) (hback : ∀ y, ι y ∈ K → y ∈ KH)
    {α : H} {R : Finset H} (hR : IsDCSys KH α R) {φ : G → W} (hφ : RightInv (K : Set G) φ) (g : G) :
    IsDCSys K (ι α) (R.image ι) ∧ opAt ι KH (dosetInd k KH α) φ g = ∑ δ ∈ R.image ι, φ (g * δ) := by
  refine ⟨isDCSys_map hKH hKc hdec hcomm hback hR, ?_⟩
  rw [opAt_dosetInd hR (fun g s ⟨a, ha, e⟩ => e ▸ hφ g _ (hKH a ha)) g, Finset.sum_image fun x _ y _ h => hι h]
end Formalism.IndefR.NX
