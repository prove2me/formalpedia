-- Prove2me | solution 1 for GlobalTheory.ZH.TorsionSection.agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:44:15.937127+00:00
-- url     : https://prove2.me/submissions/1e6f66ff-3e4e-4e4e-8d12-7089e90ad246

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionValuesCoordsOperatorPermuteStatement
import Definitions.hex_65.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFactorClosedImmersionDensePointsStatement
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_b2.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionExtendingTorsionPointsSupport
import Theorems.hex_6b.hex_0c.Thm_GlobalTheory_ZH_TorsionSection_torsSec_over
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsionSection
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.TorsionSection
theorem _root_.solution (Q : Clos ρ M U₀ EE) (a : S.Gam) {W : M.Z.Opens} (h : W.toScheme ⟶ Q.P.left)
    (hh : h ≫ Q.P.hom = W.ι) (e : Sp Ω ⟶ W.toScheme) (he : e ≫ W.ι = M.pt) (e₀ : Sp Ω ⟶ U₀.toScheme)
    (he₀ : e₀ ≫ U₀.ι = M.pt) (hg : e ≫ h = e₀ ≫ torsSec Q a ≫ Q.a₀) {K : Type} [Field K]
    (x : Sp K ⟶ W.toScheme) (x' : Sp K ⟶ pullback ρ.P.A.hom Q.u₀)
    (h1 : x ≫ W.ι = x' ≫ pullback.snd _ _ ≫ U₀.ι)
    (h2 : x' ≫ pullback.fst _ _ = x' ≫ pullback.snd _ _ ≫ Q.u₀ ≫ (ρ.pt a).left) : x ≫ h = x' ≫ Q.a₀ := by
  have lift : ∀ {F : Type} [Field F] (y : Sp F ⟶ W.toScheme) (y₀ : Sp F ⟶ U₀.toScheme), y ≫ W.ι = y₀ ≫ U₀.ι →
      ∃ v : Sp F ⟶ (W ⊓ U₀).toScheme, v ≫ M.Z.homOfLE inf_le_left = y ∧ v ≫ M.Z.homOfLE inf_le_right = y₀ := by
    intro F _ y y₀ hy
    have hr : Set.range (y ≫ W.ι) ⊆ Set.range (W ⊓ U₀).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      exact ⟨(y w).2, hy ▸ (y₀ w).2⟩
    refine ⟨IsOpenImmersion.lift (W ⊓ U₀).ι _ hr, ?_, ?_⟩
    · rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
    · rw [← cancel_mono U₀.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, hy]
  obtain ⟨v, hv, hv₀⟩ := lift e e₀ (he.trans he₀.symm)
  have hvι : v ≫ (W ⊓ U₀).ι = M.pt := by
    rw [← Scheme.homOfLE_ι M.Z (inf_le_left : W ⊓ U₀ ≤ W), ← Category.assoc, hv, he]
  have : IsDominant (v ≫ (W ⊓ U₀).ι) := hvι ▸ M.isDominant_pt
  have : IsDominant v := IsDominant.of_comp_of_isOpenImmersion v (W ⊓ U₀).ι
  have := Q.proper
  have E : M.Z.homOfLE (inf_le_left : W ⊓ U₀ ≤ W) ≫ h =
      M.Z.homOfLE (inf_le_right : W ⊓ U₀ ≤ U₀) ≫ torsSec Q a ≫ Q.a₀ := by
    refine ext_of_isDominant_of_isSeparated Q.P.hom ?_ v ?_
    · simp only [Category.assoc, hh, torsSec_over, Scheme.homOfLE_ι]
    · rw [← Category.assoc, hv, ← Category.assoc, hv₀, hg]
  obtain ⟨y, hy, hy₀⟩ := lift x (x' ≫ pullback.snd _ _) (by rw [h1, Category.assoc])
  have hx' : (x' ≫ pullback.snd _ _) ≫ torsSec Q a = x' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, torsSec, pullback.lift_fst, h2, Category.assoc]
    · rw [Category.assoc, torsSec, pullback.lift_snd, Category.comp_id]
  rw [← hy, Category.assoc, E, ← Category.assoc, hy₀, ← Category.assoc, hx']
end GlobalTheory.ZH.TorsionSection
