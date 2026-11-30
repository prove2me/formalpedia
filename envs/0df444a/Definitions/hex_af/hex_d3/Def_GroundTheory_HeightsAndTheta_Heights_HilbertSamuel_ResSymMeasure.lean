-- Prove2me | Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:50:35.591048+00:00
-- url     : https://prove2.me/theorems/afd33df4-181d-5643-a86e-13dface27f3c
-- title:
--   Res Sym Measure
-- statement:
--   Definitions and structural lemmas for Res Sym Measure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
section Normalise
variable {J : Type} [Fintype J]
open Classical in

def NZAt (z : J → ℂ) (k : ℕ) : Prop :=
  ∀ h : k < Fintype.card J, z ((Fintype.equivFin J).symm ⟨k, h⟩) ≠ 0
theorem exists_nzAt (z : J → ℂ) : ∃ k, NZAt z k :=
  ⟨Fintype.card J, fun h => absurd h (lt_irrefl _)⟩
open Classical in

def idx (z : J → ℂ) : ℕ := Nat.find (exists_nzAt z)
open Classical in

def normPt (z : J → ℂ) : J → ℂ :=
  if h : idx z < Fintype.card J then (z ((Fintype.equivFin J).symm ⟨idx z, h⟩))⁻¹ • z else z
theorem nzAt_smul_iff {c : ℂ} (hc : c ≠ 0) (z : J → ℂ) (k : ℕ) : NZAt (c • z) k ↔ NZAt z k := by
  unfold NZAt
  refine forall_congr' fun h => ?_
  simp [Pi.smul_apply, smul_eq_mul, hc]
open Classical in
theorem idx_smul {c : ℂ} (hc : c ≠ 0) (z : J → ℂ) : idx (c • z) = idx z := by
  unfold idx
  refine le_antisymm (Nat.find_min' _ ((nzAt_smul_iff hc z _).2 (Nat.find_spec (exists_nzAt z))))
    (Nat.find_min' _ ((nzAt_smul_iff hc z _).1 (Nat.find_spec (exists_nzAt (c • z)))))
theorem normPt_smul {c : ℂ} (hc : c ≠ 0) (z : J → ℂ) : normPt (c • z) = normPt z := by
  classical
  have hi := idx_smul hc z
  unfold normPt
  rw [hi]
  split_ifs with h
  · rw [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv, mul_assoc, mul_left_comm, inv_mul_cancel₀ hc,
      mul_one]
  · have hz : z = 0 := by
      funext j
      by_contra hj
      apply h
      have hn : NZAt z (Fintype.equivFin J j) := fun hk => by simpa using hj
      exact lt_of_le_of_lt (Nat.find_min' _ hn) (Fintype.equivFin J j).2
    rw [hz, smul_zero]
theorem measurable_idx : Measurable (idx : (J → ℂ) → ℕ) := by
  classical
  refine measurable_find (fun z => exists_nzAt z) fun k => ?_
  by_cases hk : k < Fintype.card J
  · have : {z : J → ℂ | NZAt z k} = (fun z : J → ℂ => z ((Fintype.equivFin J).symm ⟨k, hk⟩)) ⁻¹' {0}ᶜ := by
      ext z
      simp [NZAt, hk]
    rw [this]
    exact (measurable_pi_apply _) (measurableSet_singleton 0).compl
  · have : {z : J → ℂ | NZAt z k} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun h => absurd h hk
    rw [this]
    exact MeasurableSet.univ
theorem measurable_normPt : Measurable (normPt : (J → ℂ) → J → ℂ) := by
  classical
  let G : (J → ℂ) × ℕ → J → ℂ := fun p =>
    if h : p.2 < Fintype.card J then (p.1 ((Fintype.equivFin J).symm ⟨p.2, h⟩))⁻¹ • p.1 else p.1
  have hG : Measurable G := by
    refine measurable_from_prod_countable_left fun k => ?_
    by_cases hk : k < Fintype.card J
    · simp only [G, hk, dif_pos]
      exact ((measurable_pi_apply _).inv).smul measurable_id
    · simp only [G, hk, dif_neg, not_false_eq_true]
      exact measurable_id
  have : (normPt : (J → ℂ) → J → ℂ) = G ∘ fun z => (z, idx z) := by
    funext z
    rfl
  rw [this]
  exact hG.comp (measurable_id.prodMk measurable_idx)
end Normalise
section Conj
variable {J : Type} [Fintype J]
variable {Ω : Type} [Field Ω] [CharZero Ω]
end Conj
section Resolution
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
theorem sameOrbit_eq_smul {z z' : Ix κ → ℂ} (h : SameOrbit z z') : ∃ a : ℂ, a ≠ 0 ∧ z = a • z' := by
  obtain ⟨c, hc, hz⟩ := h
  refine ⟨c (), hc (), ?_⟩
  rw [hz]
  funext p
  rfl
theorem resPt_eq_smul_lift (d : HSMDatum D Ω κ) {y₀ y : d.R.X} (hy : y ∈ d.R.U y₀) :
    ∃ a : ℂ, a ≠ 0 ∧ resPt d y = a • d.R.lift y₀ y :=
  sameOrbit_eq_smul (d.R.compat y y₀ y ⟨d.R.mem_U y, hy⟩)
theorem continuousOn_lift (d : HSMDatum D Ω κ) (y₀ : d.R.X) :
    ContinuousOn (d.R.lift y₀) (d.R.U y₀) := by
  intro y hy
  refine (continuousAt_pi.2 fun p => ?_).continuousWithinAt
  obtain ⟨j, hj⟩ := d.R.A.cover y
  have hpt : d.R.A.chart j y ∈ (d.R.A.chart j).target ∩ (d.R.A.chart j).symm ⁻¹' d.R.U y₀ :=
    ⟨(d.R.A.chart j).map_source hj, by simpa [(d.R.A.chart j).left_inv hj] using hy⟩
  have han := d.R.holo y₀ p j _ hpt
  have h2 : ContinuousAt ((fun y => d.R.lift y₀ y p) ∘ (d.R.A.chart j).symm ∘ d.R.A.chart j) y :=
    han.continuousAt.comp ((d.R.A.chart j).continuousAt hj)
  refine h2.congr ?_
  filter_upwards [(d.R.A.chart j).open_source.mem_nhds hj] with y' hy'
  simp [(d.R.A.chart j).left_inv hy']
def symPt (d : HSMDatum D Ω κ) (y : d.R.X) : Ix κ → ℂ := normPt (resPt d y)
theorem measurable_symPt (d : HSMDatum D Ω κ) : Measurable (symPt d) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y₀ : d.R.X => d.R.U y₀) d.R.isOpen_U
    fun y _ => Set.mem_iUnion.2 ⟨y, d.R.mem_U y⟩
  intro S hS
  have hloc : ∀ y₀ : d.R.X, MeasurableSet (d.R.U y₀ ∩ symPt d ⁻¹' S) := by
    intro y₀
    have hpw : Measurable ((d.R.U y₀).piecewise (d.R.lift y₀) (fun _ => 0)) :=
      (continuousOn_lift d y₀).measurable_piecewise continuousOn_const (d.R.isOpen_U y₀).measurableSet
    have he : d.R.U y₀ ∩ symPt d ⁻¹' S =
        d.R.U y₀ ∩ (d.R.U y₀).piecewise (d.R.lift y₀) (fun _ => 0) ⁻¹' (normPt ⁻¹' S) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      refine and_congr_right fun hy => ?_
      rw [Set.piecewise_eq_of_mem _ _ _ hy, symPt]
      obtain ⟨a, ha, h⟩ := resPt_eq_smul_lift d hy
      rw [h, normPt_smul ha]
    rw [he]
    exact (d.R.isOpen_U y₀).measurableSet.inter (hpw (measurable_normPt hS))
  have : symPt d ⁻¹' S = ⋃ y₀ ∈ t, (d.R.U y₀ ∩ symPt d ⁻¹' S) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, exists_and_left, exists_prop]
    constructor
    · intro hy
      obtain ⟨y₀, hy₀⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
      exact ⟨y₀, hy₀.2, hy₀.1, hy⟩
    · rintro ⟨y₀, -, -, hy⟩
      exact hy
  rw [this]
  exact Finset.measurableSet_biUnion t fun y₀ _ => hloc y₀
def symMeasure (d : HSMDatum D Ω κ) : Measure (Ix κ → ℂ) :=
  (2⁻¹ : ℝ≥0∞) • (d.dV.map (symPt d) + d.dV.map (conjPt ∘ symPt d))
instance isProbabilityMeasure_symMeasure (d : HSMDatum D Ω κ) : IsProbabilityMeasure (symMeasure d) := by
  have := d.vol.1
  have hm := measurable_symPt d
  have hc : Measurable (conjPt ∘ symPt d) := continuous_conjPt.measurable.comp hm
  constructor
  rw [symMeasure, Measure.smul_apply, Measure.add_apply, Measure.map_apply hm MeasurableSet.univ,
    Measure.map_apply hc MeasurableSet.univ, Set.preimage_univ, Set.preimage_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
end Resolution
end
end ResSym
end GroundTheory.Heights₂.Heights.HilbertSamuel


