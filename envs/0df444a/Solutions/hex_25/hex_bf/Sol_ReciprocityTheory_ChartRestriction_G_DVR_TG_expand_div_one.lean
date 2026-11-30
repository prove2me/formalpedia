-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.TG.expand_div_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:51:47.787741+00:00
-- url     : https://prove2.me/submissions/b2c3ffbe-6341-475c-b82e-f2cff7730e63

import Definitions.hex_1d.hex_2d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenLevel
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_89.hex_97.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenDiv
import Theorems.hex_57.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_expandsAt_of_div
import Theorems.hex_c5.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_flat_G
import Theorems.hex_5c.hex_7b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_flat_B
import Theorems.hex_a5.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_injective_of_flat_surj
import Theorems.hex_4f.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_app_toW_of_mem
import Theorems.hex_19.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_sec_div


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TG
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
namespace ReciprocityTheory.ChartRestriction.G.DVR.TG
theorem _root_.solution (U : UnifPre I D A G) (hWI : WeightIndepSt) {ϖ : R} (hϖ : ϖ ≠ 0)
    (hI : I = Ideal.span {ϖ}) (σ τ : H0 U.LG.L 1) (hστ : ∀ j, σ.f j = toW G.hom _ ϖ * τ.f j)
    (f : ∀ α, D.toPre.SecB 1 α) (hf : ∀ e, U.ExpandsAt e 1 σ f) :
    ∃ g : ∀ α, D.toPre.SecB 1 α, (∀ α j, (f α).f j = toW D.toPre.P.A.hom _ ϖ * (g α).f j) ∧
      ∀ e, U.ExpandsAt e 1 τ g := by
  have := flat_G U
  have := flat_B (D := D)
  have hϖI : ϖ ∈ I ^ (0 + 1) := by rw [hI, zero_add, pow_one]; exact Ideal.mem_span_singleton_self ϖ
  have hσ0 : ∀ j, ((fstG I 0 G).left.app _).hom (σ.f j) = 0 := by
    intro j
    rw [hστ, map_mul]
    erw [app_toW_of_mem G.hom (I ^ (0 + 1)) _ hϖI, zero_mul]
  have hpG := hWI R I D A G U 0 1 σ f hσ0 (hf 0)
  have hB : ∀ α j, (pullback.fst D.toPre.P.A.hom (thick R I 0)).app _ ((f α).f j) = 0 := by
    intro α j
    have := (U.gt 0).q_flat
    have := (U.gt 0).q_surj
    apply app_injective_of_flat_surj (U.gt 0).q.left
    rw [map_zero]
    have h := hpG α j
    have e : (U.gt 0).pG.left = (U.gt 0).q.left ≫ pullback.fst D.toPre.P.A.hom (thick R I 0) := rfl
    rw [e, Scheme.Hom.comp_app] at h
    exact h
  choose g hg using fun α => sec_div D.toPre.P.A.hom (f α) hϖ (J := I ^ (0 + 1))
    (by rw [hI, zero_add, pow_one]) (hB α)
  exact ⟨g, hg, fun e => expandsAt_of_div U hϖ hI σ τ hστ f g hg e (hf (e + 1))⟩
end ReciprocityTheory.ChartRestriction.G.DVR.TG
