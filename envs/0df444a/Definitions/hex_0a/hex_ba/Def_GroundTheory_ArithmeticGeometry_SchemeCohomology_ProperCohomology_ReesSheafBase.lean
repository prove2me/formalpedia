-- Prove2me | Definitions.hex_0a.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesSheafBase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:04:03.13477+00:00
-- url     : https://prove2.me/theorems/0abab901-f1de-5603-8237-a72b419b1311
-- title:
--   Rees Sheaf Base
-- statement:
--   Definitions and structural lemmas for Rees Sheaf Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ReesSheafBase.lean

import Mathlib
import Definitions.hex_62.hex_f0.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ReesRing
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward
import Theorems.hex_15.hex_73.Thm_GroundTheory_Arith_SchemeCoh_coimCokSC_shortExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Limits Opposite
universe u
noncomputable section
variable {A : Type u} [CommRing A] (I : Ideal A) {X : Scheme.{u}} [X.Over (Spec (.of A))]
  (F : X.Modules)
abbrev reesTarget : (reesScheme I X).Modules :=
  (Scheme.Modules.pushforward (reesPolyMap I X)).obj
    ((Scheme.Modules.pullback (reesPolyMap I X)).obj
      ((Scheme.Modules.pullback (reesPr I X)).obj F))
abbrev reesUnit : (Scheme.Modules.pullback (reesPr I X)).obj F ⟶ reesTarget I F :=
  (Scheme.Modules.pullbackPushforwardAdjunction (reesPolyMap I X)).unit.app _
def reesSheaf : (reesScheme I X).Modules := Abelian.coimage (reesUnit I F)
def reesSheafπ : (Scheme.Modules.pullback (reesPr I X)).obj F ⟶ reesSheaf I F :=
  Abelian.coimage.π (reesUnit I F)
def reesSheafι : reesSheaf I F ⟶ reesTarget I F := Abelian.factorThruCoimage (reesUnit I F)
instance : Mono (reesSheafι I F) := (coimCokSC_shortExact (reesUnit I F)).mono_f
variable {I F}
end
end GroundTheory.Arith.SchemeCoh


