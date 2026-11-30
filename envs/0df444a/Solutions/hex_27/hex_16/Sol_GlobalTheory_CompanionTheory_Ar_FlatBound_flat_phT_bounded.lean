-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlatBound.flat_phT_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:02.091465+00:00
-- url     : https://prove2.me/submissions/68f58736-d46b-4674-bfdf-76e4f06b7dbb

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_f7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodense
import Definitions.hex_56.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PotentialBoundedPshBoth
import Theorems.hex_62.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_eq_of_mem_connectedComponent
import Theorems.hex_fa.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_continuous_of_smooth
import Theorems.hex_38.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_FlatBound_eventually_eq_sub
import Theorems.hex_b2.hex_d2.Thm_GlobalTheory_CompanionTheory_Ar_Bdry_bdry_isClosed_dense_compl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlatBound
namespace GlobalTheory.CompanionTheory.Ar.FlatBound
theorem _root_.solution : ∀ (e : ℕ) (σ : Type) (S : PB.AnSys e σ) (a : σ),
    (∀ t, ReciprocityTheory.AnForm.M.IsPsh S.A ((S.potT a t).rsmul (-1)) ∧
      ReciprocityTheory.AnForm.M.IsPsh S.A (S.potT a t)) →
    ∃ C : ℝ, ∀ t, 0 < t → t ≤ S.t₀ → ∀ x, |S.phT a t x| ≤ C := by
  intro e σ S a h
  let _ : ChartedSpace (Fin e → ℂ) S.X :=
    { atlas := Set.range S.A.chart
      chartAt := fun x => S.A.chart (S.A.cover x).choose
      mem_chart_source := fun x => (S.A.cover x).choose_spec
      chart_mem_atlas := fun _ => ⟨_, rfl⟩ }
  haveI : LocallyConnectedSpace S.X := ChartedSpace.locallyConnectedSpace (Fin e → ℂ) S.X
  obtain ⟨ht₀, -, hreg⟩ := S.reg a
  have hdense := (GlobalTheory.CompanionTheory.Ar.Bdry.bdry_isClosed_dense_compl e S.X S.A S.L S.s S.nb S.m S.W
    S.sec S.snc).2
  have hc₀ : Continuous (S.phT a S.t₀) := continuous_of_smooth (hreg S.t₀ ht₀ le_rfl).1
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc₀.continuousOn
  have hM' : ∀ x, |S.phT a S.t₀ x| ≤ M := fun x => by simpa using hM x (Set.mem_univ x)
  have hpt : ∀ x : S.X, ∃ y, y ∈ connectedComponent x ∧ y ∈ (bdry S.s)ᶜ := fun x => by
    obtain ⟨y, hy1, hy2⟩ := hdense.inter_open_nonempty _ isOpen_connectedComponent
      ⟨x, mem_connectedComponent⟩
    exact ⟨y, hy1, hy2⟩
  choose y hyc hyb using hpt
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x : S.X => connectedComponent x)
    (fun _ => isOpen_connectedComponent) (fun x _ => Set.mem_iUnion.2 ⟨x, mem_connectedComponent⟩)
  obtain ⟨B, hB⟩ := (T.image fun x => -S.ph a (y x)).exists_le
  refine ⟨|S.C| + |B| + 2 * M, fun t ht ht' x => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' x)
  obtain ⟨x₁, hx₁, hxc⟩ : ∃ x₁ ∈ T, x ∈ connectedComponent x₁ := by
    simpa using hT (Set.mem_univ x)
  have hcv : Continuous fun x => S.phT a t x - S.phT a S.t₀ x :=
    (continuous_of_smooth (hreg t ht ht').1).sub hc₀
  have hloc := fun (z : S.X) (V : Set S.X) (hV : IsOpen V) (hz : z ∈ V) hm =>
    eventually_eq_sub S a h ht ht' ht₀ le_rfl z V hV hz hm
  have e1 := eq_of_mem_connectedComponent hcv hloc hxc
  have e2 := eq_of_mem_connectedComponent hcv hloc (hyc x₁)
  have hlow : S.ph a (y x₁) ≤ S.phT a t (y x₁) := (hreg t ht ht').2.2.1 _ (hyb x₁)
  have hup : S.phT a t x ≤ S.C := (hreg t ht ht').2.1 x
  have hb : -S.ph a (y x₁) ≤ B := hB _ (Finset.mem_image_of_mem _ hx₁)
  have b1 := abs_le.1 (hM' x)
  have b2 := abs_le.1 (hM' (y x₁))
  rw [abs_le]
  constructor
  · have := neg_abs_le B
    have := le_abs_self B
    have := abs_nonneg S.C
    linarith
  · have := le_abs_self S.C
    have := abs_nonneg B
    linarith
end GlobalTheory.CompanionTheory.Ar.FlatBound
