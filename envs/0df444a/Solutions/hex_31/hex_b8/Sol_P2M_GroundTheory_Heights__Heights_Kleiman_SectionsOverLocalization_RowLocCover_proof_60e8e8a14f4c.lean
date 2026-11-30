-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_proof_60e8e8a14f4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:04:00.463552+00:00
-- url     : https://prove2.me/submissions/fb44b5a0-5a23-4688-b1d2-bc9808c6a6a0

import Mathlib
import Definitions.hex_bb.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideBis
import Definitions.hex_6a.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerExtra
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_9a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideAlt
import Definitions.hex_04.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalNeZeroOfMemCellMon
import Theorems.hex_96.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellSec_mul_a341c180bc42
import Theorems.hex_17.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellSec_shift_44b6e9ad1b60
import Theorems.hex_20.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellLocSys_eq_bot_5c2648b8e613
import Theorems.hex_7e.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellLocSys_mono_9312a94885e1
import Theorems.hex_7f.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellLocSys_le_of_2877c1b0d434
import Theorems.hex_7f.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellSec_mono_755046ca4376
import Theorems.hex_b4.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_mem_update_insert_ac05cfa7093a
import Theorems.hex_42.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_subset_update_insert_8caf57143c20
import Theorems.hex_7e.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_subset_baseCell_1c676b140ecf
import Theorems.hex_6a.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_baseCell_mono_56c86f0adebc
import Theorems.hex_87.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_cellMeets_baseCell_a790a56ce24c
import Theorems.hex_7c.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_mem_baseCell_update_c8ec907218ac
import Theorems.hex_c3.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_one_mem_secOver_3ceccf1bf8dd
import Theorems.hex_e7.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_coord_mem_secOver_6a7b924f6b82
import Theorems.hex_4c.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_chartSecOver_zero_subset_a75e0c2dacb4
import Theorems.hex_68.hex_55.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowLocCover_exists_sum_eq_one_8401bf560e43
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_1a.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_chartSecOver_of_mem_9b1b605d34fa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver chartRingOver cellMon)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
theorem _root_.solution (hGen : ChartSecGen.Statement) (hMul : ChartSecMul.Statement) (hSub : RowSub.Statement)
    (hAct : RowChartAct.Statement) : RowLocCover.Statement := by
  intro F _ K _ _ ι _ _ Ω _ _ y k₀ N e hM γ J
  classical
  choose w hw hsum using fun k => exists_sum_eq_one e hGen hMul hM J k
  have h1 : (1 : Ω) ∈ chartSecOver F y k₀ e 0 J := mem_chartSecOver_of_mem F y k₀ e 0 J (one_mem_secOver y)
  have hCmul : ∀ (δ₁ δ₂ : K → ℤ) (a b : Ω), a ∈ chartSecOver F y k₀ e δ₁ J → b ∈ chartSecOver F y k₀ e δ₂ J →
      a * b ∈ chartSecOver F y k₀ e (δ₁ + δ₂) J := fun δ₁ δ₂ a b ha hb => by
    rw [← hMul F K ι Ω y k₀ N e hM δ₁ δ₂ J]
    exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
  have hwy : ∀ k i, w k i * y ⟨k, i⟩ ∈ Kleiman.chartRing F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J := fun k i => by
    refine chartSecOver_zero_subset e hGen hM J ?_
    have := hCmul _ _ _ _ (hw k i) (mem_chartSecOver_of_mem F y k₀ e _ J (coord_mem_secOver y k i))
    rwa [neg_add_cancel] at this
  have hwpow : ∀ k i (r : ℕ), w k i ^ r ∈ chartSecOver F y k₀ e (Pi.single k (-(r : ℤ))) J := by
    intro k i r
    induction r with
    | zero => simpa using h1
    | succ r ih =>
      have := hCmul _ _ _ _ ih (hw k i)
      rw [pow_succ]
      convert this using 2
      rw [← Pi.single_neg, ← Pi.single_add]
      congr 1
      push_cast
      ring
  let fc : (∀ k, ι k) → Ω := fun c => ∏ k, w k (c k) * y ⟨k, c k⟩
  have hfc_mem : ∀ c, fc c ∈ Kleiman.chartRing F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J :=
    fun c => Subalgebra.prod_mem _ fun k _ => hwy k (c k)
  have hfc_sum : ∑ c, fc c = 1 := by
    calc ∑ c, fc c = ∏ k, ∑ i, w k i * y ⟨k, i⟩ := by rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = 1 := by simp [hsum]
  let P := {c : ∀ k, ι k // fc c ≠ 0}
  let σ := (Fintype.equivFin P).symm
  refine ⟨Fintype.card P, fun l => fc (σ l).1, fun _ => 1, fun l => hfc_mem _, fun _ => Subalgebra.one_mem _, ?_,
    fun l => ?_⟩
  · simp only [one_mul]
    rw [Equiv.sum_comp σ (fun p : P => fc p.1),
      ← Finset.sum_subtype (Finset.univ.filter fun c => fc c ≠ 0) (by simp) fc, Finset.sum_filter_ne_zero, hfc_sum]
  dsimp only
  generalize σ l = p
  obtain ⟨c, hc⟩ := p
  dsimp only
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k =>
    right_ne_zero_of_mul (Finset.prod_ne_zero_iff.mp hc k (Finset.mem_univ k))
  have hbot : ∀ I : ∀ k, Finset (ι k), ¬ CellMeets y I → cellSec F y γ (baseCell k₀ e J.1 I) = ⊥ := fun I hI => by
    unfold cellSec
    rw [if_neg fun h => hI fun k i hi => h k i (subset_baseCell k₀ e J.1 I k hi)]
  refine ⟨c, hyc, fun I _ hI => cellLocSys_eq_bot _ hc (hbot I hI), fun I I' _ hII' hI' =>
    cellLocSys_mono _ _ (cellSec_mono y γ (baseCell_mono k₀ e J.1 hII') (cellMeets_baseCell y k₀ e J hI')),
    fun I hne k => ?_⟩
  have hsubI : ∀ k', I k' ⊆ Function.update I k (insert (c k) (I k)) k' := subset_update_insert I k (c k)
  by_cases hI : CellMeets y I
  swap
  · have hI'n : ¬ CellMeets y (Function.update I k (insert (c k) (I k))) :=
      fun h => hI fun k' i hi => h k' i (hsubI k' hi)
    rw [cellLocSys_eq_bot (fun I => cellSec F y γ (baseCell k₀ e J.1 I)) hc (hbot _ hI'n),
      cellLocSys_eq_bot (fun I => cellSec F y γ (baseCell k₀ e J.1 I)) hc (hbot I hI)]
  have hI'm : CellMeets y (Function.update I k (insert (c k) (I k))) := by
    intro k' i hi
    rcases mem_update_insert hi with h | h
    · rw [h]
      exact hyc k
    · exact hI k' i h
  refine le_antisymm (cellLocSys_le_of _ _ fun n a ha => ?_)
    (cellLocSys_mono _ _ (cellSec_mono y γ (baseCell_mono k₀ e J.1 hsubI) (cellMeets_baseCell y k₀ e J hI'm)))
  obtain ⟨r, hr⟩ := cellSec_shift y γ (hyc k) (cellMeets_baseCell y k₀ e J hI)
    (fun k' i' hi' => mem_baseCell_update k₀ e J.1 I k (c k) hi') ha
  have hrest : ∏ k' ∈ Finset.univ.erase k, w k' (c k') * y ⟨k', c k'⟩ ∈
      Kleiman.chartRing F (IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm) J :=
    Subalgebra.prod_mem _ fun k' _ => hwy k' (c k')
  have hfac : ∀ z : Ω, fc c ^ r * z = (∏ k' ∈ Finset.univ.erase k, w k' (c k') * y ⟨k', c k'⟩) ^ r *
      (w k (c k) ^ r * (y ⟨k, c k⟩ ^ r * z)) := fun z => by
    simp only [fc]
    rw [← Finset.mul_prod_erase Finset.univ (fun k' => w k' (c k') * y ⟨k', c k'⟩) (Finset.mem_univ k)]
    ring
  refine ⟨r + n, ?_⟩
  rw [pow_add, mul_assoc, hfac]
  refine hAct F K ι Ω y k₀ N e γ J I _ _ (Subalgebra.pow_mem _ hrest r) ?_
  have hw' := hSub F K ι Ω y k₀ N e _ J I hne hI (hwpow k (c k) r)
  have := cellSec_mul y hw' (hr r le_rfl)
  rwa [show Pi.single k (-(r : ℤ)) + (γ + Pi.single k (r : ℤ)) = γ by rw [Pi.single_neg]; abel] at this
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.RowLocCover
