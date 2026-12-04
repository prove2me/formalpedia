-- Prove2me | solution 1 for GlobalTheory.PowGerm.FrameN.clause_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:00.576239+00:00
-- url     : https://prove2.me/submissions/aaddec5c-2d62-46d9-a376-21de7be9bd68

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_37.hex_88.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFramesEL
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_9d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameNStHolds
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.BoxTuple Formalism.MainNotions.ModuliIntegralCharts.H1.BidegreeTwoJet GlobalTheory GlobalTheory.PowGerm
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PowGerm.FrameN
open GlobalTheory.BoxFamily
variable {X X' Y Y₀ Y₁ Y₂ Z : Scheme.{0}} {M : LB X} {M' : LB X'} {n : ℕ} {pr : Fin n → (X' ⟶ X)}
namespace GlobalTheory.PowGerm.FrameN
theorem _root_.solution (hM' : M'.IsLB) (g : Y₁ ⟶ X') (z : Y ⟶ Y₁) (q : ℤ)
    (σ : LB.Sec (LB.LinComb M' (K := Fin 1) (fun _ => g) (fun _ => q))) (a : Γ(Y, ⊤))
    (τ : LB.Gen (LB.LinComb M' (K := PUnit.{1}) (fun _ => z ≫ g) (fun _ => q))) :
    (∀ j : Fin 1 → M'.ι, (Y.presheaf.map (homOfLE (ExpBijectiveUniformisation.wchart_comp_le M' g z j)).op).hom ((z.app _).hom (σ.f j)) =
      (Y.presheaf.map (homOfLE le_top).op).hom a * (τ.s (fun _ => j 0)).val) ↔
    ∀ y J, Good M' y J → sval σ z y J = gs (𝟙 Y) y ⊤ a * (val τ (𝟙 Y) y J).val := by
  have key : ∀ (j : Fin 1 → M'.ι) (y : Y) (hy : y ∈ LB.wchart M' (fun _ : PUnit.{1} => z ≫ g) (fun _ => j 0)),
      gs (𝟙 Y) y _ ((Y.presheaf.map (homOfLE (ExpBijectiveUniformisation.wchart_comp_le M' g z j)).op).hom ((z.app _).hom (σ.f j))) =
        gs z y (LB.wchart M' (fun _ : Fin 1 => g) j) (σ.f j) ∧
      gs (𝟙 Y) y (LB.wchart M' (fun _ : PUnit.{1} => z ≫ g) (fun _ => j 0))
        ((Y.presheaf.map (homOfLE le_top).op).hom a * (τ.s (fun _ => j 0)).val) =
        gs (𝟙 Y) y ⊤ a * (gm (𝟙 Y) y (LB.wchart M' (fun _ : PUnit.{1} => z ≫ g) (fun _ => j 0)) (τ.s (fun _ => j 0))).val :=
    fun j y hy => ⟨(gs_res _ y _ hy _).trans ((gs_pull (𝟙 Y) z y _ (ExpBijectiveUniformisation.wchart_comp_le M' g z j hy) _).trans
      (by rw [Category.id_comp])),
      (gs_mul _ y _ hy _ _).trans (congrArg₂ (· * ·) (gs_res _ y le_top hy _) (gs_unit _ y _ hy _))⟩
  constructor
  · intro H y J hJ
    obtain ⟨k₁, k₂⟩ := key (fun _ => J (z ≫ g)) y (Set.mem_iInter.2 fun _ => hJ (z ≫ g))
    rw [val_of τ _ y J (fun _ => J (z ≫ g)) (fun _ => by rw [Category.id_comp])]
    have e := congrArg (gs (𝟙 Y) y _) (H (fun _ => J (z ≫ g)))
    rw [sval_of σ z y J (fun _ => J (z ≫ g)) (fun _ => rfl)]
    exact k₁.symm.trans (e.trans k₂)
  · intro H j
    refine fn_ext fun y hy => ?_
    obtain ⟨J, hJ, e⟩ := exists_good M' hM' y (fun _ : PUnit => z ≫ g) (fun _ => j 0) (fun _ _ _ => rfl)
      (fun k => Set.mem_iInter.1 hy k)
    have h := H y J hJ
    rw [sval_of σ z y J j (fun k => by rw [Fin.fin_one_eq_zero k]; exact e PUnit.unit),
      val_of τ _ y J (fun _ => j 0) (fun _ => by rw [Category.id_comp]; exact e PUnit.unit)] at h
    obtain ⟨k₁, k₂⟩ := key j y hy
    exact k₁.trans (h.trans k₂.symm)
end GlobalTheory.PowGerm.FrameN
