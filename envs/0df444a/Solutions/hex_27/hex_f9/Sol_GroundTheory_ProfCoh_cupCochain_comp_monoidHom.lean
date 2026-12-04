-- Prove2me | solution 1 for GroundTheory.ProfCoh.cupCochain_comp_monoidHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:40.15388+00:00
-- url     : https://prove2.me/submissions/20a84eed-b22c-4807-b498-33d5505e75a2

import Mathlib
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_dd.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConjHomotopyFunCupCochainZeroRight
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Theorems.hex_1e.hex_0c.Thm_GroundTheory_ProfCoh_partialProd_comp_monoidHom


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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
namespace GroundTheory.ProfCoh
theorem _root_.solution (ι : H →* G) {A B : Rep.{u} k G} {r s n : ℕ} (h : r + s = n)
    (F : (Fin r → G) → A) (E : (Fin s → G) → B) (τ : Fin n → H) :
    cupCochain h F E (⇑ι ∘ τ) =
      cupCochain (G := H) (A := Rep.res ι A) (B := Rep.res ι B) h (fun σ => F (⇑ι ∘ σ))
        (fun σ => E (⇑ι ∘ σ)) τ := by
  rw [cupCochain_apply, cupCochain_apply, partialProd_comp_monoidHom]
  rfl
end GroundTheory.ProfCoh
