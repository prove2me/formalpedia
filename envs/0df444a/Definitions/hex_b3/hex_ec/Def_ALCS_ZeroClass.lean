-- Prove2me | Definitions.hex_b3.hex_ec.Def_ALCS_ZeroClass
-- name    : ALCS_ZeroClass
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:13:23.921267+00:00
-- url     : https://prove2.me/theorems/b3ec0ed1-e799-5b08-a9bb-3d025ac90d79
-- title:
--   Zero Class
-- statement:
--   Definitions and structural lemmas for Zero Class, from Frederic Marbach (frederic-marbach/alcs; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Continuity of solutions to abstract linear control systems development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/frederic-marbach/alcs/blob/bda56576f8b2730b73a55f273511c80fabbe56f4/ALCS/ZeroClass.lean

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Definitions.hex_3c.hex_0e.Def_ALCS_Background_Phillips
public import Theorems.hex_41.hex_91.Thm_ALCS_causality
public import Theorems.hex_f9.hex_b6.Thm_ALCS_concat_congr
public import Theorems.hex_fe.hex_53.Thm_ALCS_exists_bounded_rep
public import Theorems.hex_aa.hex_4c.Thm_ALCS_memLp_of_bound
public import Theorems.hex_70.hex_fe.Thm_ALCS_norm_toLp_le
public import Theorems.hex_05.hex_f9.Thm_Phillips_chi_apply
public import Theorems.hex_19.hex_aa.Thm_Phillips_e_apply
attribute [local simp] Phillips.chi_apply
attribute [local simp] Phillips.e_apply


set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
section Endpoint
open scoped BigOperators
variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
namespace ALCS
namespace ZeroClassProof
variable (S : ALCS 𝕜 X U ∞)
lemma exists_near_extremal (h ε : ℝ) (hε : 0 < ε) :
    ∃ u : Lp U ∞ muPlus, ‖u‖ ≤ 1 ∧ ‖S.Φ h‖ - ε ≤ ‖S.Φ h u‖ := by
  by_cases hc : ‖S.Φ h‖ - ε ≤ 0
  · exact ⟨0, by simp, by simpa using hc⟩
  · by_contra hn
    have hbound : ‖S.Φ h‖ ≤ ‖S.Φ h‖ - ε := by
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_of_lt (lt_of_not_ge hc))
      intro u hu
      exact (lt_of_not_ge (fun h => hn ⟨u, hu.le, h⟩)).le
    linarith
structure Pulse (U : Type*) [NormedAddCommGroup U] (h : ℝ) where
  /-- the representative -/
  f : ℝ → U
  measurable : StronglyMeasurable f
  bound : ∀ t, ‖f t‖ ≤ 1
  off : ∀ t, t < 0 ∨ h ≤ t → f t = 0
namespace Pulse
variable {h : ℝ} (P : Pulse U h)
def input : Lp U ∞ muPlus :=
  (memLp_of_bound P.measurable P.bound).toLp P.f
lemma coe_input : ⇑P.input =ᵐ[muPlus] P.f :=
  (memLp_of_bound P.measurable P.bound).coeFn_toLp
end Pulse
lemma exists_pulse (h : ℝ) (hh : 0 ≤ h) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Pulse U h, ‖S.Φ h‖ - ε ≤ ‖S.Φ h P.input‖ := by
  obtain ⟨u, hu, hnear⟩ := exists_near_extremal S h ε hε
  obtain ⟨g, hg, hgb, hug⟩ := exists_bounded_rep u (by norm_num) hu
  let f := (Set.Ico 0 h).indicator g
  have hf : StronglyMeasurable f := hg.indicator measurableSet_Ico
  have hb : ∀ t, ‖f t‖ ≤ 1 := by
    intro t
    by_cases ht : t ∈ Set.Ico 0 h
    · simpa [f, Set.indicator_of_mem ht] using hgb t
    · simp [f, Set.indicator_of_notMem ht]
  have hoff : ∀ t, t < 0 ∨ h ≤ t → f t = 0 := by
    intro t ht
    have hnot : t ∉ Set.Ico 0 h := by
      intro hin
      rcases ht with ht | ht
      · exact (not_lt_of_ge hin.1) ht
      · exact (not_lt_of_ge ht) hin.2
    exact Set.indicator_of_notMem hnot g
  let P : Pulse U h := ⟨f, hf, hb, hoff⟩
  have hraw : f =ᵐ[muPlus] concat h g (fun _ => (0 : U)) := by
    have hpos : ∀ᵐ t ∂muPlus, t ∈ Set.Ici (0 : ℝ) :=
      ae_restrict_mem measurableSet_Ici
    filter_upwards [hpos] with t ht
    have ht0 : 0 ≤ t := ht
    by_cases hth : t < h
    · simp [f, concat, hth, Set.mem_Ico, ht0]
    · simp [f, concat, hth, Set.mem_Ico]
  have hcat : ⇑P.input =ᵐ[muPlus] concat h ⇑u ⇑(0 : Lp U ∞ muPlus) :=
    P.coe_input.trans (hraw.trans (concat_congr h hug (Lp.coeFn_zero U ∞ muPlus)).symm)
  refine ⟨P, ?_⟩
  rwa [S.causality h hh u 0 P.input hcat]
def err (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
lemma err_pos (n : ℕ) : 0 < err n := by
  unfold err
  positivity
structure FrozenPulse (S : ALCS 𝕜 X U ∞) (n : ℕ) (h : ℝ) where
  pulse : Pulse U h
  near : ‖S.Φ h‖ - err n ≤ ‖S.Φ h pulse.input‖
  /-- the free-evolution time -/
  r : ℝ
  r_pos : 0 < r
  r_le : r ≤ h
  close : ‖S.T r (S.Φ h pulse.input) - S.Φ h pulse.input‖ ≤ err n
lemma frozenPulse_nonempty (n : ℕ) (h : ℝ) (hh : 0 < h) :
    Nonempty (FrozenPulse S n h) := by
  obtain ⟨P, hP⟩ := exists_pulse S h hh.le (err n) (err_pos n)
  obtain ⟨δ, hδ, hc⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (S.T_cont (S.Φ h P.input)) (err n) (err_pos n)
  let r := min h (δ / 2)
  have hr : 0 < r := lt_min hh (by positivity)
  have hrh : r ≤ h := min_le_left _ _
  have hrδ : r < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨⟨P, hP, r, hr, hrh, ?_⟩⟩
  have hc' := hc (Set.mem_Ici.2 hr.le)
    (show dist r 0 < δ by simpa [Real.dist_eq, abs_of_pos hr] using hrδ)
  have hclose : ‖S.T r (S.Φ h P.input) - S.Φ h P.input‖ < err n := by
    simpa only [dist_eq_norm] using hc'
  exact hclose.le
def choosePulse (n : ℕ) (h : ℝ) (hh : 0 < h) : FrozenPulse S n h :=
  Classical.choice (frozenPulse_nonempty S n h hh)
def positiveTimes : ℕ → {h : ℝ // 0 < h} :=
  Nat.rec ⟨1 / 4, by norm_num⟩
    (fun n h =>
      ⟨(choosePulse S n h.1 h.2).r / 4,
        div_pos (choosePulse S n h.1 h.2).r_pos (by norm_num)⟩)
def h (n : ℕ) : ℝ := (positiveTimes S n).1
def data (n : ℕ) : FrozenPulse S n (h S n) :=
  choosePulse S n (h S n) (positiveTimes S n).2
def r (n : ℕ) : ℝ := (data S n).r
def x (n : ℕ) : X := S.Φ (h S n) (data S n).pulse.input
lemma h_pos (n : ℕ) : 0 < h S n := (positiveTimes S n).2
lemma r_pos (n : ℕ) : 0 < r S n := (data S n).r_pos
lemma r_le_h (n : ℕ) : r S n ≤ h S n := (data S n).r_le
lemma h_succ (n : ℕ) : h S (n + 1) = r S n / 4 := rfl
def start (n : ℕ) : ℝ := 1 - r S n - h S n
def window (n : ℕ) : Set ℝ := Set.Ico (start S n) (start S n + h S n)
def block (n : ℕ) (t : ℝ) : U := (data S n).pulse.f (t - start S n)
lemma finish_le_next (n : ℕ) : start S n + h S n ≤ start S (n + 1) := by
  have h₁ := r_le_h S (n + 1)
  have h₂ := h_succ S n
  have h₃ := (r_pos S n).le
  dsimp [start]
  linarith
lemma start_mono : Monotone (start S) := by
  apply monotone_nat_of_le_succ
  intro n
  have := finish_le_next S n
  have := (h_pos S n).le
  linarith
lemma finish_le_start {i j : ℕ} (hij : i < j) :
    start S i + h S i ≤ start S j :=
  (finish_le_next S i).trans (start_mono S (Nat.succ_le_of_lt hij))
lemma window_unique {i j : ℕ} {t : ℝ}
    (hi : t ∈ window S i) (hj : t ∈ window S j) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hji
  · have := finish_le_start S hij
    have hi' := hi.2
    have hj' := hj.1
    linarith
  · exact hij
  · have := finish_le_start S hji
    have hj' := hj.2
    have hi' := hi.1
    linarith
lemma block_measurable (n : ℕ) : StronglyMeasurable (block S n) :=
  (data S n).pulse.measurable.comp_measurable (measurable_id.sub_const _)
lemma block_bound (n : ℕ) (t : ℝ) : ‖block S n t‖ ≤ 1 :=
  (data S n).pulse.bound _
lemma block_off (n : ℕ) {t : ℝ} (ht : t ∉ window S n) : block S n t = 0 := by
  apply (data S n).pulse.off
  by_cases hs : t < start S n
  · left
    linarith
  · right
    by_contra hh
    apply ht
    constructor
    · exact not_lt.1 hs
    · change t < start S n + h S n
      linarith
def packRaw (a : Phillips.Linfty 𝕜) : ℝ → U := by
  classical
  exact fun t => if ht : ∃ n, t ∈ window S n then
    a (Classical.choose ht) • block S (Classical.choose ht) t else 0
lemma packRaw_on (a : Phillips.Linfty 𝕜) {n : ℕ} {t : ℝ}
    (ht : t ∈ window S n) : packRaw S a t = a n • block S n t := by
  classical
  have hex : ∃ j, t ∈ window S j := ⟨n, ht⟩
  have heq : Classical.choose hex = n :=
    window_unique S (Classical.choose_spec hex) ht
  simp only [packRaw, dif_pos hex, heq]
lemma packRaw_off (a : Phillips.Linfty 𝕜) {t : ℝ}
    (ht : ¬ ∃ n, t ∈ window S n) : packRaw S a t = 0 := by
  classical
  simp [packRaw, ht]
lemma packRaw_add (a b : Phillips.Linfty 𝕜) (t : ℝ) :
    packRaw S (a + b) t = packRaw S a t + packRaw S b t := by
  classical
  by_cases ht : ∃ n, t ∈ window S n
  · obtain ⟨n, hn⟩ := ht
    rw [packRaw_on S (a + b) hn, packRaw_on S a hn, packRaw_on S b hn]
    simp only [BoundedContinuousFunction.add_apply, add_smul]
  · simp only [packRaw_off S (a + b) ht, packRaw_off S a ht,
      packRaw_off S b ht, add_zero]
lemma packRaw_smul (c : 𝕜) (a : Phillips.Linfty 𝕜) (t : ℝ) :
    packRaw S (c • a) t = c • packRaw S a t := by
  classical
  by_cases ht : ∃ n, t ∈ window S n
  · obtain ⟨n, hn⟩ := ht
    rw [packRaw_on S (c • a) hn, packRaw_on S a hn]
    simp only [BoundedContinuousFunction.smul_apply, smul_eq_mul, smul_smul]
  · simp only [packRaw_off S (c • a) ht, packRaw_off S a ht, smul_zero]
lemma packRaw_bound (a : Phillips.Linfty 𝕜) (t : ℝ) :
    ‖packRaw S a t‖ ≤ ‖a‖ := by
  classical
  by_cases ht : ∃ n, t ∈ window S n
  · obtain ⟨n, hn⟩ := ht
    rw [packRaw_on S a hn, norm_smul]
    have ha : ‖a n‖ ≤ ‖a‖ :=
      (BoundedContinuousFunction.norm_le (norm_nonneg a)).1 le_rfl n
    calc
      ‖a n‖ * ‖block S n t‖ ≤ ‖a n‖ * 1 :=
        mul_le_mul_of_nonneg_left (block_bound S n t) (norm_nonneg _)
      _ ≤ ‖a‖ := by simpa using ha
  · rw [packRaw_off S a ht, norm_zero]
    exact norm_nonneg _
lemma partial_sums_eventually (a : Phillips.Linfty 𝕜) (t : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range N, a n • block S n t) = packRaw S a t := by
  classical
  by_cases ht : ∃ n, t ∈ window S n
  · obtain ⟨n, hn⟩ := ht
    filter_upwards [eventually_ge_atTop (n + 1)] with N hN
    rw [packRaw_on S a hn]
    apply Finset.sum_eq_single n
    · intro j _ hjn
      have hj : t ∉ window S j :=
        fun hj => hjn (window_unique S hj hn)
      simp [block_off S j hj]
    · intro hnN
      exact (hnN (Finset.mem_range.2 (by omega))).elim
  · filter_upwards [] with N
    rw [packRaw_off S a ht]
    apply Finset.sum_eq_zero
    intro n _
    have hn : t ∉ window S n := fun hn => ht ⟨n, hn⟩
    simp [block_off S n hn]
lemma packRaw_measurable (a : Phillips.Linfty 𝕜) :
    StronglyMeasurable (packRaw S a) := by
  classical
  apply stronglyMeasurable_of_tendsto atTop
    (f := fun N t => ∑ n ∈ Finset.range N, a n • block S n t)
  · intro N
    exact Finset.stronglyMeasurable_fun_sum (Finset.range N)
      (fun n _ => (block_measurable S n).const_smul (a n))
  · apply tendsto_pi_nhds.2
    intro t
    exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm (partial_sums_eventually S a t))
lemma packRaw_memLp (a : Phillips.Linfty 𝕜) : MemLp (packRaw S a) ∞ muPlus :=
  memLp_of_bound (packRaw_measurable S a) (packRaw_bound S a)
def packedInput (a : Phillips.Linfty 𝕜) : Lp U ∞ muPlus :=
  (packRaw_memLp S a).toLp (packRaw S a)
lemma packedInput_ae (a : Phillips.Linfty 𝕜) :
    ⇑(packedInput S a) =ᵐ[muPlus] packRaw S a :=
  (packRaw_memLp S a).coeFn_toLp
lemma packedInput_norm (a : Phillips.Linfty 𝕜) : ‖packedInput S a‖ ≤ ‖a‖ :=
  norm_toLp_le _ (norm_nonneg _) (packRaw_bound S a)
lemma packedInput_add (a b : Phillips.Linfty 𝕜) :
    packedInput S (a + b) = packedInput S a + packedInput S b := by
  apply Lp.ext
  filter_upwards [packedInput_ae S (a + b), packedInput_ae S a,
    packedInput_ae S b, Lp.coeFn_add (packedInput S a) (packedInput S b)]
      with t hab ha hb hsum
  rw [hab, hsum]
  simpa only [Pi.add_apply, ha, hb] using packRaw_add S a b t
lemma packedInput_smul (c : 𝕜) (a : Phillips.Linfty 𝕜) :
    packedInput S (c • a) = c • packedInput S a := by
  apply Lp.ext
  filter_upwards [packedInput_ae S (c • a), packedInput_ae S a,
    Lp.coeFn_smul c (packedInput S a)] with t hca ha hsmul
  rw [hca, hsmul]
  simpa only [Pi.smul_apply, ha] using packRaw_smul S c a t
def packing : Phillips.Linfty 𝕜 →L[𝕜] Lp U ∞ muPlus :=
  LinearMap.mkContinuous
    { toFun := packedInput S
      map_add' := packedInput_add S
      map_smul' := fun c a => by
        simpa using packedInput_smul S c a }
    1 (fun a => by simpa using packedInput_norm S a)
def packedOperator : Phillips.Linfty 𝕜 →L[𝕜] X :=
  (S.Φ 1).comp (packing S)
def normRange : Set ℝ := (fun t : ℝ => ‖S.Φ t‖) '' Set.Ioi 0
def ell : ℝ := sInf (normRange S)
end ZeroClassProof
open ZeroClassProof
end ALCS
end Endpoint
end


