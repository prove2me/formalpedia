-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.exists_pushforward_iso_of_supportedIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:37:54.992819+00:00
-- url     : https://prove2.me/submissions/25d897c9-ea3d-4661-971a-04fdcb57a58e

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_2a.hex_50.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_pullback
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward
import Theorems.hex_29.hex_b6.Thm_GroundTheory_Arith_SchemeCoh_bijective_unit_app_of_le
import Theorems.hex_9a.hex_e4.Thm_GroundTheory_Arith_SchemeCoh_isIso_of_bijective_app
import Theorems.hex_76.hex_3e.Thm_GroundTheory_Arith_SchemeCoh_support_annihilatorIdealSheaf_subset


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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (F : X.Modules) (hF : IsCoherent F) {T : Set X}
    (hT : IsClosed T) (hFT : Scheme.Modules.SupportedIn F T) :
    ∃ I : X.IdealSheafData, (I.support : Set X) ⊆ T ∧ ∃ G : I.subscheme.Modules, IsCoherent G ∧
      Nonempty ((Scheme.Modules.pushforward I.subschemeι).obj G ≅ F) := by
  have := hF.1
  let I := annihilatorIdealSheaf F hF
  refine ⟨I, support_annihilatorIdealSheaf_subset F hF hT hFT,
    (Scheme.Modules.pullback I.subschemeι).obj F, isCoherent_pullback _ hF, ?_⟩
  let adj := Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι
  have : IsClosedImmersion (I.subschemeι ∣_ ⊤) := inferInstance
  have : IsIso (adj.unit.app F) := by
    refine isIso_of_bijective_app _ fun V => ?_
    refine bijective_unit_app_of_le I.subschemeι F ⊤ (fun V hV _ a ha m => ?_) V le_top
    have hker : a ∈ RingHom.ker (I.subschemeι.app V).hom := ha
    rw [I.ker_subschemeι_app ⟨V, hV⟩] at hker
    exact mem_annihilatorIdeal.1 hker m
  exact ⟨(asIso (adj.unit.app F)).symm⟩
end GroundTheory.Arith.SchemeCoh
