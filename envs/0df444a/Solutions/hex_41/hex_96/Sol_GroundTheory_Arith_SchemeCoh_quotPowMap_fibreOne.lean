-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.quotPowMap_fibreOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:55:32.232756+00:00
-- url     : https://prove2.me/submissions/e4039cd3-191c-43d9-a8e1-72c0c616ac78

import Mathlib
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
import Theorems.hex_02.hex_2f.Thm_P2M_GroundTheory_Arith_SchemeCoh_quotPow__map_63bc1548a8c0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
variable {W₁ W₂ : X.Opens} (hcov : W₁ ⊔ W₂ = ⊤)
  (hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) (closedFibre (A := A) X))
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (n : ℕ) :
    (quotPowMap (maximalIdeal A) (𝟙_ X.Modules) n).app ⊤ (fibreOne A X (n + 1)) =
      fibreOne A X n := by
  change ((quotPowπ (maximalIdeal A) (𝟙_ X.Modules) (n + 1)).app ⊤ ≫
    (quotPowMap (maximalIdeal A) (𝟙_ X.Modules) n).app ⊤) _ = _
  rw [← Scheme.Modules.Hom.comp_app, quotPowπ_map]
end GroundTheory.Arith.SchemeCoh
