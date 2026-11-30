-- Prove2me | solution 1 for PeskirShiryaev.SharpInequalities.logarithmic_maximal_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:15:42.347726+00:00
-- url     : https://prove2.me/submissions/09cc0d36-067b-465e-ab1c-2d8a64ce9af0

import Theorems.hex_22.hex_fe.Thm_PeskirShiryaev_SharpInequalities_ui_cadlag_limit
import Theorems.hex_19.hex_44.Thm_PeskirShiryaev_SharpInequalities_discrete_maximal_bound
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
open PeskirShiryaev.SharpInequalities

namespace GLAux

def gridFilt {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (tm : ℕ → ℝ≥0)
    (htm : Monotone tm) (N : ℕ) : Filtration ℕ mΩ where
  seq j := if j ≤ N then ℱ (tm j) else mΩ
  mono' i j hij := by
    by_cases hj : j ≤ N
    · have hi : i ≤ N := hij.trans hj
      simp only [hi, hj, if_true]; exact ℱ.mono (htm hij)
    · simp only [hj, if_false]; split_ifs
      · exact ℱ.le _
      · exact le_rfl
  le' j := by
    split_ifs
    · exact ℱ.le _
    · exact le_rfl

def gridProc {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Y : Ω → ℝ) (tm : ℕ → ℝ≥0) (N : ℕ) (j : ℕ) (ω : Ω) : ℝ :=
  if j ≤ N then X (tm j) ω else Y ω

lemma filt_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (tm : ℕ → ℝ≥0)
    (htm : Monotone tm) (N j : ℕ) (hj : j ≤ N) : gridFilt ℱ tm htm N j = ℱ (tm j) := by
  show (if j ≤ N then ℱ (tm j) else mΩ) = _
  rw [if_pos hj]

lemma filt_gt {Ω : Type*} [mΩ : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 mΩ) (tm : ℕ → ℝ≥0)
    (htm : Monotone tm) (N j : ℕ) (hj : ¬ j ≤ N) : gridFilt ℱ tm htm N j = mΩ := by
  show (if j ≤ N then ℱ (tm j) else mΩ) = _
  rw [if_neg hj]

lemma proc_le {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Y : Ω → ℝ) (tm : ℕ → ℝ≥0) (N j : ℕ) (hj : j ≤ N) :
    gridProc X Y tm N j = X (tm j) := by
  funext ω; simp [gridProc, hj]

lemma proc_gt {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (Y : Ω → ℝ) (tm : ℕ → ℝ≥0) (N j : ℕ) (hj : ¬ j ≤ N) :
    gridProc X Y tm N j = Y := by
  funext ω; simp [gridProc, hj]

lemma grid_submart {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ) (hX : Submartingale X ℱ P)
    (Y : Ω → ℝ) (hYm : Measurable Y) (hYi : Integrable Y P)
    (hcl : ∀ t, X t ≤ᵐ[P] P[Y | ℱ t]) (tm : ℕ → ℝ≥0) (htm : Monotone tm) (N : ℕ) :
    Submartingale (gridProc X Y tm N) (gridFilt ℱ tm htm N) P := by
  refine ⟨fun j => ?_, fun i j hij => ?_, fun j => ?_⟩
  · by_cases hj : j ≤ N
    · rw [filt_le ℱ tm htm N j hj, proc_le X Y tm N j hj]; exact hX.1 (tm j)
    · rw [filt_gt ℱ tm htm N j hj, proc_gt X Y tm N j hj]; exact hYm.stronglyMeasurable
  · by_cases hi : i ≤ N
    · rw [filt_le ℱ tm htm N i hi, proc_le X Y tm N i hi]
      by_cases hj : j ≤ N
      · rw [proc_le X Y tm N j hj]; exact hX.2.1 _ _ (htm hij)
      · rw [proc_gt X Y tm N j hj]; exact hcl _
    · have hj : ¬ j ≤ N := fun h => hi (hij.trans h)
      rw [filt_gt ℱ tm htm N i hi, proc_gt X Y tm N i hi, proc_gt X Y tm N j hj,
        condExp_of_stronglyMeasurable le_rfl hYm.stronglyMeasurable hYi]
  · by_cases hj : j ≤ N
    · rw [proc_le X Y tm N j hj]; exact hX.2.2 _
    · rw [proc_gt X Y tm N j hj]; exact hYi

end GLAux

open GLAux

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℝ≥0 mΩ)
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hX : IsUICadlagSubmartingale P ℱ X x) (k : LogCost) (c : ℝ) (hc : 1 < c) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧
      (∀ᵐ ω ∂P, Tendsto (fun t => X t ω) atTop (𝓝 (Y ω))) ∧
      fullMaximumExpectation P X ≤ (boundConstant k x c : EReal) +
        (c : EReal) * costExpectation P k Y := by
  obtain ⟨Y, hYm, hYi, hT, hcl⟩ := ui_cadlag_limit P ℱ X x hX
  refine ⟨Y, hYm.aemeasurable, hT, ?_⟩
  set B : EReal := (boundConstant k x c : EReal) + (c : EReal) * costExpectation P k Y with hBdef
  have hpath := hX.2.2
  have hXm : ∀ t, Measurable (X t) := fun t => ((hX.1.1 t).mono (ℱ.le t)).measurable
  let tm : ℕ → ℕ → ℝ≥0 := fun m j => (j : ℝ≥0) / 2 ^ m
  have htm : ∀ m, Monotone (tm m) := fun m i j h => by
    simp only [tm]; gcongr
  let N : ℕ → ℕ := fun m => m * 2 ^ m
  have hYnn : ∀ᵐ ω ∂P, 0 ≤ Y ω := by
    filter_upwards [hT, hpath] with ω h1 h2
    exact ge_of_tendsto' h1 (fun t => h2.2.1 t)

  let G : ℕ → Ω → ℝ≥0∞ := fun m ω =>
    ⨆ j, ⨆ (_ : j ≤ N m + 1), ENNReal.ofReal (gridProc X Y (tm m) (N m) j ω)
  have hGb : ∀ m, ((∫⁻ ω, G m ω ∂P : ℝ≥0∞) : EReal) ≤ B := by
    intro m
    have hsub := grid_submart P ℱ X hX.1 Y hYm hYi hcl (tm m) (htm m) (N m)
    have h0 : ∀ᵐ ω ∂P, gridProc X Y (tm m) (N m) 0 ω = x := by
      filter_upwards [hpath] with ω h
      simp only [gridProc, Nat.zero_le, if_true, tm, Nat.cast_zero, zero_div]
      exact h.1
    have hnn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ gridProc X Y (tm m) (N m) n ω := by
      intro n
      filter_upwards [hpath, hYnn] with ω h hy
      unfold gridProc; split_ifs
      · exact h.2.1 _
      · exact hy
    have := discrete_maximal_bound P (gridFilt ℱ (tm m) (htm m) (N m)) (gridProc X Y (tm m) (N m))
      hsub x hx h0 hnn k c hc (N m + 1)
    rwa [proc_gt X Y (tm m) (N m) (N m + 1) (by omega)] at this
  let F : ℕ → Ω → ℝ≥0∞ := fun m ω => ⨆ j, ⨆ (_ : j ≤ N m), ENNReal.ofReal (X (tm m j) ω)
  have hFG : ∀ m ω, F m ω ≤ G m ω := by
    intro m ω
    refine iSup₂_le fun j hj => le_iSup₂_of_le (f := fun j (_ : j ≤ N m + 1) =>
      ENNReal.ofReal (gridProc X Y (tm m) (N m) j ω)) j (by omega) ?_
    simp [gridProc, hj]
  have hFm : ∀ m, Measurable (F m) := by
    intro m
    exact Measurable.iSup fun j => Measurable.iSup fun _ => (hXm _).ennreal_ofReal
  have hFmono : Monotone F := by
    refine monotone_nat_of_le_succ fun m ω => ?_
    refine iSup₂_le fun j hj => ?_
    have h2 : 2 * j ≤ N (m + 1) := by
      simp only [N, pow_succ]
      have : j ≤ m * 2 ^ m := hj
      nlinarith [Nat.one_le_two_pow (n := m)]
    refine le_iSup₂_of_le (f := fun j (_ : j ≤ N (m + 1)) => ENNReal.ofReal (X (tm (m + 1) j) ω))
      (2 * j) h2 (le_of_eq ?_)
    congr 2
    simp only [tm]
    push_cast
    rw [pow_succ]
    field_simp
  have hae : ∀ᵐ ω ∂P, (⨆ t : ℝ≥0, ⨆ (_ : 0 < t), ENNReal.ofReal (X t ω)) ≤ ⨆ m, F m ω := by
    filter_upwards [hpath] with ω h
    refine iSup₂_le fun t _ => ?_
    let d : ℕ → ℝ≥0 := fun m => tm m ⌈t * 2 ^ m⌉₊
    have hge : ∀ m, t ≤ d m := by
      intro m
      simp only [d, tm]
      rw [le_div_iff₀ (by positivity)]
      exact Nat.le_ceil _
    have hlt : ∀ m, d m ≤ t + (1 / 2) ^ m := by
      intro m
      simp only [d, tm]
      rw [div_le_iff₀ (by positivity), add_mul, one_div_pow, one_div,
        inv_mul_cancel₀ (by positivity)]
      exact (Nat.ceil_lt_add_one (by positivity : (0:ℝ≥0) ≤ t * 2 ^ m)).le
    have hd : Tendsto d atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hge hlt
      simpa using (tendsto_const_nhds (x := t)).add
        (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / 2) (by norm_num))
    have hXd : Tendsto (fun m => ENNReal.ofReal (X (d m) ω)) atTop (𝓝 (ENNReal.ofReal (X t ω))) :=
      ENNReal.tendsto_ofReal ((h.2.2.1 t).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hd, Eventually.of_forall hge⟩))
    refine le_of_tendsto hXd (eventually_atTop.2 ⟨⌈t⌉₊, fun m hm => ?_⟩)
    have hj : ⌈t * 2 ^ m⌉₊ ≤ N m := by
      rw [Nat.ceil_le]
      simp only [N]
      push_cast
      gcongr
      exact (Nat.le_ceil t).trans (by exact_mod_cast hm)
    exact le_iSup_of_le m (le_iSup₂_of_le (f := fun j (_ : j ≤ N m) =>
      ENNReal.ofReal (X (tm m j) ω)) _ hj le_rfl)
  have hle : (∫⁻ ω, ⨆ t : ℝ≥0, ⨆ (_ : 0 < t), ENNReal.ofReal (X t ω) ∂P) ≤
      ⨆ m, ∫⁻ ω, G m ω ∂P := by
    calc _ ≤ ∫⁻ ω, ⨆ m, F m ω ∂P := lintegral_mono_ae hae
      _ = ⨆ m, ∫⁻ ω, F m ω ∂P := lintegral_iSup hFm hFmono
      _ ≤ _ := iSup_mono fun m => lintegral_mono (hFG m)
  have h0B : 0 ≤ B := (EReal.coe_ennreal_nonneg _).trans (hGb 0)
  unfold fullMaximumExpectation
  rw [← EReal.coe_toENNReal h0B]
  refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (hle.trans (iSup_le fun m => ?_))
  exact EReal.coe_ennreal_le_coe_ennreal_iff.1 ((hGb m).trans_eq (EReal.coe_toENNReal h0B).symm)
