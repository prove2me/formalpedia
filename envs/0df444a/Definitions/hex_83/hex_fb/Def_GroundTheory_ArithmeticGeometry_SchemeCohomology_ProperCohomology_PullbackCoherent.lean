-- Prove2me | Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:52:38.583641+00:00
-- url     : https://prove2.me/theorems/83fb75ef-c154-5326-9b8d-faaadf625229
-- title:
--   Pullback Coherent
-- statement:
--   Definitions and structural lemmas for Pullback Coherent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
section Affine
variable {T U : Scheme.{u}}
end Affine
section Pullback
variable {X Y : Scheme.{u}}
def restrictPullbackIso (ψ : Y ⟶ X) (F : X.Modules) (U : X.Opens) (V : Y.Opens)
    (h : V ≤ ψ ⁻¹ᵁ U) :
    ((Scheme.Modules.pullback ψ).obj F).restrict V.ι ≅
      (Scheme.Modules.pullback (ψ.resLE U V h)).obj (F.restrict U.ι) :=
  (Scheme.Modules.restrictFunctorIsoPullback V.ι).app _ ≪≫
    (Scheme.Modules.pullbackComp V.ι ψ).app F ≪≫
    (Scheme.Modules.pullbackCongr (Scheme.Hom.resLE_comp_ι ψ h).symm).app F ≪≫
    ((Scheme.Modules.pullbackComp (ψ.resLE U V h) U.ι).app F).symm ≪≫
    (Scheme.Modules.pullback (ψ.resLE U V h)).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app F).symm
end Pullback
section Support
variable {X : Scheme.{u}}
end Support
end
end GroundTheory.Arith.SchemeCoh


