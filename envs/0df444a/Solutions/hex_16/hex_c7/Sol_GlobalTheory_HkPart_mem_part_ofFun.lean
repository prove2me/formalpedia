-- Prove2me | solution 1 for GlobalTheory.HkPart.mem_part_ofFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:37:58.988141+00:00
-- url     : https://prove2.me/submissions/39817cee-704d-4c31-8d79-5b599fcab828

import Mathlib
import Definitions.hex_22.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocallyCompactSpaceOfIsClosed
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FinrankPartTrivialMulRel
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Mt.Adelic
open GlobalTheory GlobalTheory.HkPart
variable {E G V M M' M'' : Type} [Field E] [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup M] [Module E M] [AddCommGroup M'] [Module E M'] [AddCommGroup M''] [Module E M'']
variable {π : Representation E G V} {K : Subgroup G} {R : HeckeRel E K M}
namespace GlobalTheory.HkPart
theorem _root_.solution {t : ∀ {n : ℕ} (z : Fin n → G), IsHeckeFam K z → Module.End E M} {φ : fix π K →ₗ[E] M} :
    φ ∈ part π K (HeckeRel.ofFun t) ↔ ∀ ⦃n : ℕ⦄ (z : Fin n → G) (hz : IsHeckeFam K z), φ ∘ₗ op π hz = t z hz ∘ₗ φ :=
  ⟨fun h _ z hz => h z hz _ rfl, fun h _ z hz _ hT => hT ▸ h z hz⟩
end GlobalTheory.HkPart
