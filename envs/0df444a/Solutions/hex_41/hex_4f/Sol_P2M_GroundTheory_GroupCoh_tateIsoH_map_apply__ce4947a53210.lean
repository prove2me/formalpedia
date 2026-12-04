-- Prove2me | solution 1 for P2M_GroundTheory_GroupCoh_tateIsoH_map_apply__ce4947a53210
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:56.211387+00:00
-- url     : https://prove2.me/submissions/0f22963a-9026-4b21-8560-9ac4a178982c

import Mathlib
import Definitions.hex_d9.hex_0b.Def_GroundTheory_TateCohomology_TateCup
import Definitions.hex_66.hex_3e.Def_GroundTheory_TateCohomology_CupTateShift
import Definitions.hex_26.hex_07.Def_GroundTheory_TateCohomology_CupTateNatural
import Definitions.hex_7e.hex_4e.Def_GroundTheory_TateCohomology_CupFunctorial
import Definitions.hex_41.hex_97.Def_GroundTheory_TateCohomology_Annihilation
import Definitions.hex_e5.hex_25.Def_GroundTheory_ProfiniteCohomology_ClassFormations_HighFinite
import Theorems.hex_d5.hex_d4.Thm_GroundTheory_GroupCoh_tateIsoH_map_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.GroupCoh
open CategoryTheory MonoidalCategory groupCohomology Rep
variable {Γ : Type} [Group Γ] [Fintype Γ] (M : Rep ℤ Γ) (u : groupCohomology M 2)
  (h1 : ∀ S : Subgroup Γ, Limits.IsZero (groupCohomology (res S.subtype M) 1))
  (h2 : ∀ S : Subgroup Γ,
    addOrderOf (groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u) = Nat.card S)
  (h3 : ∀ (S : Subgroup Γ) (y : groupCohomology (res S.subtype M) 2),
    ∃ m : ℤ, y = m • groupCohomology.map S.subtype (𝟙 (res S.subtype M)) 2 u)
omit [Fintype Γ]
namespace GroundTheory.GroupCoh
theorem _root_.solution {X Y : Rep ℤ Γ} [Fintype Γ] (φ : X ⟶ Y) {p : ℤ} (n : ℕ) [NeZero n]
    (hp : p = n) (x : tateCohomology X p) :
    (tateIsoH Y p n hp).hom.hom (((tateCohomologyFunctor p).map φ).hom x) =
      groupCohomology.map (MonoidHom.id Γ) φ n ((tateIsoH X p n hp).hom.hom x) := by
  subst hp
  exact tateIsoH_map_apply φ n x
end GroundTheory.GroupCoh
