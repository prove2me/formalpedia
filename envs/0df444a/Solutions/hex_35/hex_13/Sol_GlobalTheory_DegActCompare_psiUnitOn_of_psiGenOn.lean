-- Prove2me | solution 1 for GlobalTheory.DegActCompare.psiUnitOn_of_psiGenOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:17.398313+00:00
-- url     : https://prove2.me/submissions/414033b4-0948-4f45-a15e-9316b4c1f258

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_fe.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullFEPf
import Definitions.hex_95.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_TorusGraphMaps
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PsiUnitOnIffInterior
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_e8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PsiGenOnInteriorOfPsiUnitOn
import Theorems.hex_81.hex_b1.Thm_GlobalTheory_DegActCompare_jK_app_injective
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DegActCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke
variable {R : Type} [CommRing R] [IsDomain R]
variable (D : DegPre R) (χ : D.X)
namespace GlobalTheory.DegActCompare
theorem _root_.solution {U : Set (Spec (CommRingCat.of R))} (h : TorusGraphMaps.PsiGenOn D χ U) :
    PsiUnitOn D χ U := by
  intro j V _ hU hj hh
  have loc : ∀ x : V, ∃ (W : (Spec (CommRingCat.of R)).Opens) (_ : W ≤ V) (_ : x.1 ∈ W)
      (u : Γ(Spec (CommRingCat.of R), W)ˣ), ∀ y, jK R y ∈ W →
        gm (jK R) y W u = gm (𝟙 (TK R).left) y (LB.wchart D.P.L (fun _ : PUnit => D.xK χ) j) ((D.psi χ).s j) := by
    intro x
    obtain ⟨j', V', hx, hj', h', r, e⟩ := h x.1 (hU x.2)
    have l : V ⊓ V' ≤ (D.c χ).left ⁻¹ᵁ (D.P.L.U (j PUnit.unit) ⊓ D.P.L.U (j' PUnit.unit)) :=
      fun y hy => ⟨hj hy.1, hj' hy.2⟩
    refine ⟨V ⊓ V', inf_le_left, ⟨x.2, hx⟩,
      (res l (pullU (D.c χ).left _ (D.P.L.g (j PUnit.unit) (j' PUnit.unit)))) ^ (-1 : ℤ) * res inf_le_right r,
      fun y hy => ?_⟩
    have t := gen_trans (D.psi_gen χ) (𝟙 (TK R).left) y (j := j) (j' := j') (hh hy.1) (h' hy.2)
    refine Eq.trans ?_ t.symm
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
    · refine (map_zpow _ _ _).trans (Eq.trans ?_ (Fintype.prod_unique _).symm)
      refine congrArg (· ^ (-1 : ℤ)) ((gm_res (jK R) y l hy _).trans ?_)
      refine (gm_pull (jK R) (D.c χ).left y _ (l hy) _).trans ?_
      rw [Category.id_comp]; rfl
    · refine (gm_res (jK R) y inf_le_right hy _).trans ?_
      have a := gm_pull (𝟙 (TK R).left) (jK R) y V' hy.2 r
      rw [Category.id_comp] at a
      exact a.symm.trans ((congrArg _ e).trans (gm_res (𝟙 (TK R).left) y h' hy.2 _))
  choose W hW hx u hu using loc
  obtain ⟨s, hs⟩ := glue_unit V W hW (fun y hy => TopologicalSpace.Opens.mem_iSup.2 ⟨⟨y, hy⟩, hx _⟩) u
    (fun a b y hy => by
      have e : res (inf_le_left : W a ⊓ W b ≤ W a) (u a) = res inf_le_right (u b) := by
        refine Units.ext (jK_app_injective _ (congrArg Units.val (?_ : pullU (jK R) _ _ = pullU (jK R) _ _)))
        refine unit_ext fun z hz => ?_
        have hz' : jK R z ∈ W a ⊓ W b := hz
        refine (gm_pull (𝟙 _) (jK R) z _ hz' _).trans (Eq.trans ?_ (gm_pull (𝟙 _) (jK R) z _ hz' _).symm)
        rw [Category.id_comp, gm_res _ z _ hz', gm_res _ z _ hz', hu a z hz'.1, hu b z hz'.2]
      exact (gm_res _ y _ hy _).symm.trans ((congrArg _ e).trans (gm_res _ y _ hy _)))
  refine ⟨s.val, s.isUnit, congrArg Units.val (?_ : pullU (jK R) V s = res hh ((D.psi χ).s j))⟩
  refine unit_ext fun z hz => ?_
  have hz' : jK R z ∈ V := hz
  refine (gm_pull (𝟙 _) (jK R) z _ hz' _).trans (Eq.trans ?_ (gm_res _ z hh hz _).symm)
  rw [Category.id_comp, ← gm_res _ z (hW ⟨_, hz'⟩) (hx ⟨_, hz'⟩), hs]
  exact hu _ z (hx ⟨_, hz'⟩)
end GlobalTheory.DegActCompare
