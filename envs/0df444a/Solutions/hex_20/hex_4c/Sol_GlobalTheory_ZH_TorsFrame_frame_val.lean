-- Prove2me | solution 1 for GlobalTheory.ZH.TorsFrame.frame_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:22.617638+00:00
-- url     : https://prove2.me/submissions/f9530ce4-0d86-4cd7-ae7e-6494815a6e3f

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FrameUnit
import Definitions.hex_02.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFrameIsUnitAlongSection
import Theorems.hex_3e.hex_4f.Thm_GlobalTheory_ZH_TorsFrame_valF_res
import Theorems.hex_50.hex_dd.Thm_GlobalTheory_ZH_TorsFrame_valF_pullU
import Theorems.hex_6c.hex_41.Thm_GlobalTheory_ZH_TorsFrame_valF_mul
import Theorems.hex_da.hex_85.Thm_GlobalTheory_ZH_TorsFrame_valF_zpow_sq
import Theorems.hex_0c.hex_25.Thm_GlobalTheory_ZH_TorsFrame_le_preimage_inf
import Theorems.hex_87.hex_cf.Thm_GlobalTheory_ZH_TorsFrame_comp_mulA
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_ZH_TorsFrame_one_left
import Theorems.hex_4b.hex_22.Thm_GlobalTheory_Points_exists_le_preimage_of_iSup_eq_top
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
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
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TorsFrame
open GlobalTheory.Points
namespace GlobalTheory.ZH.TorsFrame
theorem _root_.solution {B : Scheme.{0}} (P : PolAV B) (rig : LB.Gen (P.L.pull (eSec P.A))) (n : ℕ)
    (x : baseOver B ⟶ P.A) (hx : x ^ n = 1)
    (τ : LB.Gen (LB.LinComb P.L (Y := (baseOver B).left) (K := Fin 1) (fun _ => x.left) (fun _ => 1)))
    (α : LB.Gen (LB.LinComb P.L (K := Fin 2) ![𝟙 P.A.left, (mulA P.A n).left] ![(n : ℤ) ^ 2, -1]))
    (hc : LB.Gen.Corr P.L _ _ _ _ (powFrame P.A P.L x τ ((n : ℤ) ^ 2))
        (LB.mulGen P.L _ _ _ _ (LB.pullGen P.L _ _ α x.left) (rigT P.A P.L rig (baseOver B) 1)))
    {K : Type} [Field K] (y : Sp K ⟶ B) (jP : P.L.ι) (hj : Set.range (y ≫ x.left) ⊆ P.L.U jP) :
    ∃ jP', Set.range (y ≫ eSec P.A) ⊆ P.L.U jP' ∧
      valF (X := (baseOver B).left) y _ (τ.s fun _ => jP).val ^ (n ^ 2) =
        valF (y ≫ x.left) _ (α.s ![jP, jP']).val * valF y _ (rig.s fun _ => jP').val := by
  have he : x.left ≫ (mulA P.A n).left = eSec P.A := by
    rw [comp_mulA, hx, one_left]; exact Category.id_comp _
  obtain ⟨jP', h1, h2⟩ : ∃ jP', Set.range (y ≫ eSec P.A) ⊆ P.L.U jP' ∧ (x.left = eSec P.A → jP = jP') := by
    by_cases hxe : x.left = eSec P.A
    · exact ⟨jP, hxe ▸ hj, fun _ => rfl⟩
    · obtain ⟨i, hi⟩ := exists_le_preimage_of_iSup_eq_top (y ≫ eSec P.A) P.isLB.cover
      exact ⟨i, (top_le_preimage_iff _ _).1 hi, fun h => (hxe h).elim⟩
  refine ⟨jP', h1, ?_⟩
  have c0 : x.left ≫ 𝟙 P.A.left = x.left := Category.comp_id _
  have c1 : (baseOver B).hom ≫ eSec P.A = eSec P.A := Category.id_comp _
  have H := hc (fun _ => jP) (Sum.elim ![jP, jP'] fun _ => jP') (fun _ _ _ => rfl) (by
    rintro (a | a) (b | b) hab
    · fin_cases a <;> fin_cases b
      · rfl
      · exact h2 (c0.symm.trans (hab.trans he))
      · exact (h2 (c0.symm.trans (hab.symm.trans he))).symm
      · rfl
    · fin_cases a
      · exact h2 (c0.symm.trans (hab.trans c1))
      · rfl
    · fin_cases b
      · exact (h2 (c0.symm.trans (hab.symm.trans c1))).symm
      · rfl
    · rfl) (by
    rintro a (b | b) hab
    · fin_cases b
      · rfl
      · exact h2 (hab.trans he)
    · exact h2 (hab.trans c1))
  have m0 : ∀ p, x.left (y p) ∈ P.L.U jP := fun p => hj ⟨p, rfl⟩
  have m1 : ∀ p, eSec P.A (y p) ∈ P.L.U jP' := fun p => h1 ⟨p, rfl⟩
  have m2 : ∀ p, (x.left ≫ (mulA P.A n).left) (y p) ∈ P.L.U jP' := fun p => by rw [he]; exact m1 p
  have l0 : ⊤ ≤ y ⁻¹ᵁ LB.wchart P.L (Y := (baseOver B).left) (fun _ : Fin 1 => x.left) (fun _ => jP) :=
    fun p _ => Set.mem_iInter.2 fun _ => m0 p
  have l1 : ⊤ ≤ y ⁻¹ᵁ LB.wchart P.L (Y := (baseOver B).left)
      (fun k => x.left ≫ ![𝟙 P.A.left, (mulA P.A n).left] k) ![jP, jP'] :=
    fun p _ => Set.mem_iInter.2 fun k => by
      fin_cases k
      · exact m0 p
      · exact m2 p
  have l2 : ⊤ ≤ y ⁻¹ᵁ LB.wchart P.L (Y := (baseOver B).left)
      (fun _ : Fin 1 => (baseOver B).hom ≫ eSec P.A) (fun _ => jP') :=
    fun p _ => Set.mem_iInter.2 fun _ => m1 p
  have l3 : ⊤ ≤ y ⁻¹ᵁ LB.wchart P.L (Y := (baseOver B).left)
      (Sum.elim (fun k => x.left ≫ ![𝟙 P.A.left, (mulA P.A n).left] k)
        (fun _ : Fin 1 => (baseOver B).hom ≫ eSec P.A)) (Sum.elim ![jP, jP'] fun _ => jP') :=
    fun p _ => Set.mem_iInter.2 fun k => by
      rcases k with k | k
      · exact Set.mem_iInter.1 (l1 (x := p) trivial) k
      · exact m1 p
  have l4 := le_preimage_inf (X := (baseOver B).left) y l0 l3
  have H' := (valF_res (X := (baseOver B).left) y _ l4 _).symm.trans
    ((congrArg (fun u => valF (X := (baseOver B).left) y _ (Units.val u)) H).trans
      (valF_res (X := (baseOver B).left) y _ l4 _))
  refine (valF_zpow_sq (X := (baseOver B).left) y l0 _ n).symm.trans (H'.trans
    ((valF_mul (X := (baseOver B).left) y l3 _ _).trans (congrArg₂ (· * ·) ?_ ?_)))
  · exact (valF_res (X := (baseOver B).left) y _ l3 _).trans ((valF_res (X := (baseOver B).left) y _ l1 _).trans
      (valF_pullU (X := (baseOver B).left) y _ _ _))
  · refine (valF_res (X := (baseOver B).left) y _ l3 _).trans ?_
    refine (congrArg (fun u => valF (X := (baseOver B).left) y _ (Units.val u)) (zpow_one _)).trans ?_
    refine (valF_res (X := (baseOver B).left) y _ l2 _).trans ((valF_pullU (X := (baseOver B).left) y _ _ _).trans ?_)
    exact congrArg (fun t : Sp K ⟶ B => valF t _ (rig.s fun _ => jP').val) (Category.comp_id y)
end GlobalTheory.ZH.TorsFrame
