-- Prove2me | solution 1 for PositivityTheory.HtPt.Weilfun.weilUnit_eq_of_weilIs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:43:43.950412+00:00
-- url     : https://prove2.me/submissions/5163f721-d87d-4ded-a0f2-c597175c3d5d

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Theorems.hex_cf.hex_1e.Thm_P2M_PositivityTheory_HtPt_Weilfun_weilUnit_comp__0af2fe1df059
import Theorems.hex_9f.hex_db.Thm_PositivityTheory_HtPt_Weilfun_eq_weilUnit_of_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilfun
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
namespace PositivityTheory.HtPt.Weilfun
theorem _root_.solution (c : CubicalStr G L) (N : ℕ) {T : Over S} [Subsingleton T.left] {x y : T ⟶ G}
    (hx : x ^ N = 1) (hy : y ^ N = 1) (a : Γ(T.left, ⊤)ˣ) (h : WeilIs G L.L N x y a) :
    weilUnit c N T x y hx hy = a := by
  refine unit_ext fun p _ => ?_
  obtain ⟨V, hp, -, hV⟩ := h p
  have hp' : ∀ {w : T ⟶ G}, w ^ N = 1 → (overResι V ≫ w) ^ N = 1 := fun {w} hw =>
    (map_pow (preHom (overResι V)) w N).symm.trans ((congrArg (preHom (overResι V)) hw).trans (map_one _))
  have : Subsingleton (overRes V).left := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have e := eq_weilUnit_of_comm c N (hp' hx) (hp' hy) (unitRes V a) hV
  rw [weilUnit_comp' c N (overResι V) hx hy] at e
  have e₂ : gm V.ι ⟨p, hp⟩ ⊤ (weilUnit c N T x y hx hy) = gm V.ι ⟨p, hp⟩ ⊤ a := by
    have := congrArg (gm (𝟙 V.toScheme) ⟨p, hp⟩ ⊤) e
    have g := fun b => (gm_pull (𝟙 V.toScheme) V.ι ⟨p, hp⟩ ⊤ trivial b).trans (by rw [Category.id_comp])
    exact (g _).symm.trans (this.trans (g _))
  apply Units.ext
  have hi : IsIso (V.ι.stalkMap (show V.toScheme from ⟨p, hp⟩)) := inferInstance
  apply (ConcreteCategory.bijective_of_isIso (V.ι.stalkMap (show V.toScheme from ⟨p, hp⟩))).1
  have s : ∀ b : Γ(T.left, ⊤)ˣ, (V.ι.stalkMap ⟨p, hp⟩).hom (gm (𝟙 T.left) p ⊤ b).val = (gm V.ι ⟨p, hp⟩ ⊤ b).val := fun b => by
    rw [gm_val _ p ⊤ trivial, gm_val V.ι ⟨p, hp⟩ ⊤ trivial]
    exact Scheme.Hom.germ_stalkMap_apply V.ι ⊤ ⟨p, hp⟩ trivial b.val
  exact (s _).trans ((congrArg Units.val e₂).trans (s _).symm)
end PositivityTheory.HtPt.Weilfun
