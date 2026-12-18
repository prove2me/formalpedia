-- Prove2me | solution 1 for RobustTrust.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:52:29.355486+00:00
-- url     : https://prove2.me/submissions/75d0ce67-51c5-4809-a854-c86649f1b7f7

import Mathlib
import Definitions.hex_c4.hex_02.Def_RobustTrust_Menus
import Theorems.hex_a0.hex_ef.Thm_RobustTrust_lemma_2
import Theorems.hex_75.hex_6b.Thm_MeasurableSelection_exists_measurable_argmax_usc
open MeasureTheory ProbabilityTheory Set Filter Topology Metric

namespace L3
open RobustTrust
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {Ω : Type} [Fintype Ω]

lemma dot_sub (s : Belief Ω) (w w' : Ω → ℝ) : dot s.1 w - dot s.1 w' = dot s.1 (w - w') := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

lemma dot_abs_le (s : Belief Ω) (w : Ω → ℝ) : |dot s.1 w| ≤ ‖w‖ := by
  unfold dot
  calc |∑ ω, s.1 ω * w ω| ≤ ∑ ω, |s.1 ω * w ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, s.1 ω * ‖w‖ := Finset.sum_le_sum fun ω _ => by
        rw [abs_mul, abs_of_nonneg (s.2.1 ω)]
        exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm w ω) (s.2.1 ω)
    _ = ‖w‖ := by rw [← Finset.sum_mul, s.2.2, one_mul]

lemma dot_lip (s : Belief Ω) (w w' : Ω → ℝ) : |dot s.1 w - dot s.1 w'| ≤ dist w w' := by
  rw [dot_sub, dist_eq_norm]; exact dot_abs_le s _

lemma cont_dot_w (s : Belief Ω) : Continuous fun w : Ω → ℝ => dot s.1 w :=
  continuous_finset_sum _ fun ω _ => continuous_const.mul (continuous_apply ω)

lemma cont_dot_pair : Continuous fun p : Belief Ω × (Ω → ℝ) => dot p.1.1 p.2 :=
  continuous_finset_sum _ fun ω _ =>
    ((continuous_apply ω).comp (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_apply ω).comp continuous_snd)

lemma bdd_img (s : Belief Ω) {S : Set (Ω → ℝ)} (hb : Bornology.IsBounded S) :
    BddAbove ((fun w => dot s.1 w) '' S) ∧ BddBelow ((fun w => dot s.1 w) '' S) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  refine ⟨⟨R, ?_⟩, ⟨-R, ?_⟩⟩ <;> rintro _ ⟨w, hw, rfl⟩ <;>
    have h1 := dot_abs_le s w <;> have h2 : ‖w‖ ≤ R := by simpa using hR hw
  · exact (le_abs_self _).trans (h1.trans h2)
  · have := neg_abs_le (dot s.1 w); linarith

lemma hull_sub_half (s : Belief Ω) (S : Set (Ω → ℝ)) (c : ℝ) (h : ∀ w ∈ S, dot s.1 w ≤ c) :
    ∀ w ∈ closure (convexHull ℝ S), dot s.1 w ≤ c := by
  have hconv : Convex ℝ {w : Ω → ℝ | dot s.1 w ≤ c} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have : ∑ ω, s.1 ω * (a * x ω + b * y ω) = a * ∑ ω, s.1 ω * x ω + b * ∑ ω, s.1 ω * y ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  have hcl : IsClosed {w : Ω → ℝ | dot s.1 w ≤ c} := isClosed_le (cont_dot_w s) continuous_const
  exact closure_minimal (convexHull_min h hconv) hcl

lemma hull_sub_half' (s : Belief Ω) (S : Set (Ω → ℝ)) (c : ℝ) (h : ∀ w ∈ S, c ≤ dot s.1 w) :
    ∀ w ∈ closure (convexHull ℝ S), c ≤ dot s.1 w := by
  have hconv : Convex ℝ {w : Ω → ℝ | c ≤ dot s.1 w} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_setOf_eq, dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    have : ∑ ω, s.1 ω * (a * x ω + b * y ω) = a * ∑ ω, s.1 ω * x ω + b * ∑ ω, s.1 ω * y ω := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this]
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  have hcl : IsClosed {w : Ω → ℝ | c ≤ dot s.1 w} := isClosed_le continuous_const (cont_dot_w s)
  exact closure_minimal (convexHull_min h hconv) hcl

lemma hull_bdd {S : Set (Ω → ℝ)} (hb : Bornology.IsBounded S) :
    Bornology.IsBounded (closure (convexHull ℝ S)) :=
  (isBounded_convexHull.2 hb).closure

lemma upper_hull (s : Belief Ω) {S : Set (Ω → ℝ)} (hne : S.Nonempty) (hb : Bornology.IsBounded S) :
    upperSupp (closure (convexHull ℝ S)) s = upperSupp S s := by
  unfold upperSupp
  apply le_antisymm
  · refine csSup_le ((hne.mono (subset_closure.trans' (subset_convexHull ℝ S))).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hull_sub_half s S _ (fun w hw => le_csSup (bdd_img s hb).1 (mem_image_of_mem _ hw)) w hw
  · exact csSup_le_csSup (bdd_img s (hull_bdd hb)).1 (hne.image _)
      (image_mono ((subset_convexHull ℝ S).trans subset_closure))

lemma lower_hull (s : Belief Ω) {S : Set (Ω → ℝ)} (hne : S.Nonempty) (hb : Bornology.IsBounded S) :
    lowerSupp (closure (convexHull ℝ S)) s = lowerSupp S s := by
  unfold lowerSupp
  apply le_antisymm
  · exact csInf_le_csInf (bdd_img s (hull_bdd hb)).2 (hne.image _)
      (image_mono ((subset_convexHull ℝ S).trans subset_closure))
  · refine le_csInf ((hne.mono (subset_closure.trans' (subset_convexHull ℝ S))).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hull_sub_half' s S _ (fun w hw => csInf_le (bdd_img s hb).2 (mem_image_of_mem _ hw)) w hw

lemma meas_coord (ω : Ω) : Measurable (fun a : Belief Ω => a.1 ω) :=
  ((continuous_apply ω).comp continuous_subtype_val).measurable

lemma meas_dot_pair (g : Belief Ω → Ω → ℝ) (hg : Measurable g) :
    Measurable (fun p : Belief Ω × Belief Ω => dot p.1.1 (g p.2)) := by
  unfold dot
  exact Finset.measurable_sum _ (fun ω _ => ((meas_coord ω).comp measurable_fst).mul
    (((measurable_pi_apply ω).comp hg).comp measurable_snd))

lemma meas_dot_diag (g : Belief Ω → Ω → ℝ) (hg : Measurable g) :
    Measurable (fun s : Belief Ω => dot s.1 (g s)) :=
  (meas_dot_pair g hg).comp (measurable_id.prodMk measurable_id)

lemma inner_meas (β : ReportStrat Ω) (F : Belief Ω × Belief Ω → ℝ) (hF : Measurable F) :
    Measurable (fun s => ∫ m, F (s, m) ∂(β.1 s)) := by
  haveI := β.2
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := β.1) hF.stronglyMeasurable).measurable

lemma bdd_int (ρ : Measure (Belief Ω)) [IsFiniteMeasure ρ] (f : Belief Ω → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : ∀ x, |f x| ≤ K) : Integrable f ρ :=
  Integrable.of_bound hf.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hK x)

lemma lower_cont (K : Set (Ω → ℝ)) (hK : IsCompact K) : Continuous (lowerSupp K) :=
  hK.continuous_sInf (f := fun (s : Belief Ω) w => dot s.1 w) cont_dot_pair

lemma upper_cont (K : Set (Ω → ℝ)) (hK : IsCompact K) : Continuous (upperSupp K) :=
  hK.continuous_sSup (f := fun (s : Belief Ω) w => dot s.1 w) cont_dot_pair

section Model
variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma W_bound : ∃ B, ∀ w ∈ feasibleProfiles D, ‖w‖ ≤ B := by
  obtain ⟨B, hB⟩ := (lemma_2 D hD).1.isBounded.subset_closedBall 0
  exact ⟨B, fun w hw => by simpa using hB hw⟩

lemma hull_sub (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    profileHull g ⊆ feasibleProfiles D :=
  closure_minimal (convexHull_min (range_subset_iff.2 hg.2) (lemma_2 D hD).2.1)
    (lemma_2 D hD).1.isClosed

lemma hull_menu [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    IsMenu D (profileHull g) :=
  ⟨hull_sub D hD g hg, (range_nonempty g).mono ((subset_convexHull ℝ _).trans subset_closure),
    (lemma_2 D hD).1.of_isClosed_subset isClosed_closure (hull_sub D hD g hg),
    (convex_convexHull ℝ _).closure⟩

lemma range_bdd (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    Bornology.IsBounded (range g) :=
  (lemma_2 D hD).1.isBounded.subset (range_subset_iff.2 hg.2)

lemma lower_eq [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) (s : Belief Ω) :
    lowerSupp (profileHull g) s = ⨅ m, dot s.1 (g m) := by
  unfold profileHull
  rw [lower_hull s (range_nonempty g) (range_bdd D hD g hg), lowerSupp, ← range_comp]
  rfl

lemma dot_g_bound (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    ∃ B, ∀ s m : Belief Ω, |dot s.1 (g m)| ≤ B := by
  obtain ⟨B, hB⟩ := W_bound D hD
  exact ⟨B, fun s m => (dot_abs_le s _).trans (hB _ (hg.2 m))⟩

lemma unif_bound : ∃ B, ∀ g : Belief Ω → Ω → ℝ, IsProfileMap D g →
    ∀ s m : Belief Ω, |dot s.1 (g m)| ≤ B := by
  obtain ⟨B, hB⟩ := W_bound D hD
  exact ⟨B, fun g hg s m => (dot_abs_le s _).trans (hB _ (hg.2 m))⟩

lemma agent_nonempty : Nonempty (AgentStrat D) := by
  haveI : Nonempty D.A := hD.1
  exact ⟨⟨Kernel.const _ (Measure.dirac (Classical.arbitrary D.A)), inferInstance⟩⟩

variable (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1)
include hα

lemma inner_int (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) (β : ReportStrat Ω) :
    Integrable (fun s => ∫ m, dot s.1 (g m) ∂(β.1 s)) τ := by
  haveI := β.2
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  refine bdd_int τ _ (inner_meas β _ (meas_dot_pair g hg.1)) B fun s => ?_
  have := norm_integral_le_of_norm_le_const (μ := β.1 s) (f := fun m => dot s.1 (g m)) (C := B)
    (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact hB s m)
  simpa using this

lemma diag_int (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    Integrable (fun s : Belief Ω => dot s.1 (g s)) τ := by
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  exact bdd_int τ _ (meas_dot_diag g hg.1) B fun s => hB s s

lemma lower_int [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    Integrable (fun s => lowerSupp (profileHull g) s) τ := by
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  refine bdd_int τ _ (lower_cont _ (hull_menu D hD g hg).2.2.1).measurable B fun s => ?_
  rw [lower_eq D hD g hg s]
  obtain ⟨m⟩ := ‹Nonempty (Belief Ω)›
  have hbdd : BddBelow (range fun m => dot s.1 (g m)) := ⟨-B, by
    rintro _ ⟨m, rfl⟩; have := hB s m; have := neg_abs_le (dot s.1 (g m)); linarith⟩
  rw [abs_le]; constructor
  · exact le_ciInf fun m => by have := hB s m; have := neg_abs_le (dot s.1 (g m)); linarith
  · exact (ciInf_le hbdd m).trans ((le_abs_self _).trans (hB s m))

lemma formula_le [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g)
    (β : ReportStrat Ω) :
    ∫ s, (α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) ∂τ ≤ payoffVg τ α β g := by
  haveI := β.2
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  unfold payoffVg
  rw [integral_add ((diag_int D hD τ α hα g hg).const_mul _)
    ((lower_int D hD τ α hα g hg).const_mul _), integral_const_mul, integral_const_mul]
  have h1 : ∫ s, lowerSupp (profileHull g) s ∂τ ≤ ∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ := by
    refine integral_mono (lower_int D hD τ α hα g hg) (inner_int D hD τ α hα g hg β) fun s => ?_
    have hbdd : BddBelow (range fun m => dot s.1 (g m)) := ⟨-B, by
      rintro _ ⟨m, rfl⟩; have := hB s m; have := neg_abs_le (dot s.1 (g m)); linarith⟩
    have hle : ∀ m, lowerSupp (profileHull g) s ≤ dot s.1 (g m) := fun m => by
      rw [lower_eq D hD g hg s]; exact ciInf_le hbdd m
    have hi : Integrable (fun m => dot s.1 (g m)) (β.1 s) :=
      bdd_int _ _ ((meas_dot_pair g hg.1).comp (measurable_const.prodMk measurable_id)) B (hB s)
    calc lowerSupp (profileHull g) s = ∫ m, lowerSupp (profileHull g) s ∂(β.1 s) := by simp
      _ ≤ _ := integral_mono (integrable_const _) hi hle
  have := mul_le_mul_of_nonneg_left h1 (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  linarith

lemma approx_beta [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g)
    (ε : ℝ) (hε : 0 < ε) : ∃ β : ReportStrat Ω,
    payoffVg τ α β g ≤ ∫ s, (α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) ∂τ + ε := by
  obtain ⟨B, hB⟩ := dot_g_bound D hD g hg
  have htb : TotallyBounded (range g) :=
    (lemma_2 D hD).1.totallyBounded.subset (range_subset_iff.2 hg.2)
  obtain ⟨t, hts, htf, hcov⟩ := finite_approx_of_totallyBounded htb ε hε
  obtain ⟨n, f, hf⟩ := htf.fin_embedding
  have hmem : ∀ i, ∃ m, g m = f i := fun i => hts (hf ▸ mem_range_self i)
  choose mi hmi using hmem
  obtain ⟨m0⟩ := ‹Nonempty (Belief Ω)›
  have hn : 0 < n := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov (mem_range_self m0))
    rw [← hf] at hy
    obtain ⟨i, -⟩ := hy
    exact Nat.pos_of_ne_zero fun h => (h ▸ i).elim0
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set φ : Belief Ω × Fin n → EReal := fun p => ((-dot p.1.1 (g (mi p.2)) : ℝ) : EReal)
  have hφ : Continuous φ := by
    refine continuous_coe_real_ereal.comp ?_
    refine continuous_prod_of_discrete_right.2 fun i => ?_
    exact ((cont_dot_pair (Ω := Ω)).comp (continuous_id.prodMk (continuous_const (y := g (mi i))))).neg
  obtain ⟨k, hk, hkmax⟩ := MeasurableSelection.exists_measurable_argmax_usc φ hφ.upperSemicontinuous
  have hmin : ∀ s i, dot s.1 (g (mi (k s))) ≤ dot s.1 (g (mi i)) := fun s i => by
    have h1 : φ (s, i) ≤ φ (s, k s) := by rw [hkmax s]; exact le_iSup (fun j => φ (s, j)) i
    simp only [φ, EReal.coe_le_coe_iff] at h1
    linarith
  have hmeas : Measurable fun s => mi (k s) := Measurable.of_discrete.comp hk
  refine ⟨⟨Kernel.deterministic _ hmeas, inferInstance⟩, ?_⟩
  have hbdd : ∀ s : Belief Ω, BddBelow (range fun m => dot s.1 (g m)) := fun s => ⟨-B, by
    rintro _ ⟨m, rfl⟩; have := hB s m; have := neg_abs_le (dot s.1 (g m)); linarith⟩
  have hpt : ∀ s, dot s.1 (g (mi (k s))) ≤ lowerSupp (profileHull g) s + ε := fun s => by
    rw [lower_eq D hD g hg s]
    have : dot s.1 (g (mi (k s))) - ε ≤ ⨅ m, dot s.1 (g m) := le_ciInf fun m => by
      obtain ⟨y, hy, hdy⟩ := mem_iUnion₂.1 (hcov (mem_range_self m))
      rw [← hf] at hy
      obtain ⟨i, rfl⟩ := hy
      rw [mem_ball, ← hmi i] at hdy
      have h1 := dot_lip s (g m) (g (mi i))
      have h2 := hmin s i
      rw [abs_le] at h1
      linarith [h1.1, h1.2]
    linarith
  unfold payoffVg
  simp only [Kernel.deterministic_apply]
  have hint : ∀ s : Belief Ω, ∫ m, dot s.1 (g m) ∂(Measure.dirac (mi (k s))) =
      dot s.1 (g (mi (k s))) := fun s => integral_dirac _ _
  simp_rw [hint]
  have hi2 : Integrable (fun s : Belief Ω => dot s.1 (g (mi (k s)))) τ :=
    bdd_int τ _ ((meas_dot_pair g hg.1).comp (measurable_id.prodMk hmeas)) B fun s => hB s _
  rw [integral_add ((diag_int D hD τ α hα g hg).const_mul _)
    ((lower_int D hD τ α hα g hg).const_mul _), integral_const_mul, integral_const_mul]
  have h1 : ∫ s, dot s.1 (g (mi (k s))) ∂τ ≤ ∫ s, lowerSupp (profileHull g) s ∂τ + ε := by
    have := integral_mono hi2 ((lower_int D hD τ α hα g hg).add (integrable_const ε)) hpt
    simp only [Pi.add_apply] at this
    rwa [integral_add (lower_int D hD τ α hα g hg) (integrable_const ε), integral_const,
      probReal_univ, one_smul] at this
  have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  nlinarith [hα.1]

lemma wcg_eq [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    worstCaseG τ α g =
      ∫ s, (α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) ∂τ := by
  haveI : Nonempty (ReportStrat Ω) := ⟨⟨Kernel.id, inferInstance⟩⟩
  have hbdd : BddBelow (range fun β => payoffVg τ α β g) :=
    ⟨_, by rintro _ ⟨β, rfl⟩; exact formula_le D hD τ α hα g hg β⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨β, hβ⟩ := approx_beta D hD τ α hα g hg ε hε
    exact (ciInf_le hbdd β).trans hβ
  · exact le_ciInf (formula_le D hD τ α hα g hg)

lemma payoffVg_abs (g : Belief Ω → Ω → ℝ) (B : ℝ)
    (hB : ∀ s m : Belief Ω, |dot s.1 (g m)| ≤ B) (β : ReportStrat Ω) : |payoffVg τ α β g| ≤ B := by
  haveI := β.2
  unfold payoffVg
  have h1 : |∫ s, dot s.1 (g s) ∂τ| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := τ) (f := fun s => dot s.1 (g s)) (C := B)
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hB s s)
    simpa using this
  have h2 : |∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := τ)
      (f := fun s => ∫ m, dot s.1 (g m) ∂(β.1 s)) (C := B)
      (Filter.Eventually.of_forall fun s => by
        have := norm_integral_le_of_norm_le_const (μ := β.1 s) (f := fun m => dot s.1 (g m))
          (C := B) (Filter.Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact hB s m)
        simpa using this)
    simpa using this
  have ha : 0 ≤ 1 - α := by linarith [hα.2]
  calc |α * ∫ s, dot s.1 (g s) ∂τ + (1 - α) * ∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ|
      ≤ |α * ∫ s, dot s.1 (g s) ∂τ| + |(1 - α) * ∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ| :=
        abs_add_le _ _
    _ = α * |∫ s, dot s.1 (g s) ∂τ| + (1 - α) * |∫ s, ∫ m, dot s.1 (g m) ∂(β.1 s) ∂τ| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg ha]
    _ ≤ α * B + (1 - α) * B := add_le_add (mul_le_mul_of_nonneg_left h1 hα.1)
        (mul_le_mul_of_nonneg_left h2 ha)
    _ = B := by ring

lemma wcg_abs (g : Belief Ω → Ω → ℝ) (B : ℝ)
    (hB : ∀ s m : Belief Ω, |dot s.1 (g m)| ≤ B) : |worstCaseG τ α g| ≤ B := by
  haveI : Nonempty (ReportStrat Ω) := ⟨⟨Kernel.id, inferInstance⟩⟩
  obtain ⟨β⟩ := ‹Nonempty (ReportStrat Ω)›
  have hbdd : BddBelow (range fun β => payoffVg τ α β g) := ⟨-B, by
    rintro _ ⟨β, rfl⟩; have := payoffVg_abs D hD τ α hα g B hB β; rw [abs_le] at this; exact this.1⟩
  rw [abs_le]; constructor
  · exact le_ciInf fun β => by
      have := payoffVg_abs D hD τ α hα g B hB β; rw [abs_le] at this; exact this.1
  · exact (ciInf_le hbdd β).trans ((le_abs_self _).trans (payoffVg_abs D hD τ α hα g B hB β))


lemma opt_eq : optValue D τ α =
    ⨆ g : {g : Belief Ω → Ω → ℝ // IsProfileMap D g}, worstCaseG τ α g.1 := by
  obtain ⟨B, hB⟩ := unif_bound D hD
  haveI := agent_nonempty D hD
  obtain ⟨σ0⟩ := ‹Nonempty (AgentStrat D)›
  haveI : Nonempty {g : Belief Ω → Ω → ℝ // IsProfileMap D g} :=
    ⟨⟨stratProfile D σ0, (lemma_2 D hD).2.2.1 σ0⟩⟩
  have hb1 : BddAbove (range fun g : {g : Belief Ω → Ω → ℝ // IsProfileMap D g} =>
      worstCaseG τ α g.1) := ⟨B, by
    rintro _ ⟨g, rfl⟩
    exact (le_abs_self _).trans (wcg_abs D hD τ α hα g.1 B (hB g.1 g.2))⟩
  have hb2 : BddAbove (range fun σ => worstCase D τ α σ) := ⟨B, by
    rintro _ ⟨σ, rfl⟩
    exact (le_abs_self _).trans (wcg_abs D hD τ α hα _ B (hB _ ((lemma_2 D hD).2.2.1 σ)))⟩
  unfold optValue
  apply le_antisymm
  · exact ciSup_le fun σ => le_ciSup hb1 ⟨stratProfile D σ, (lemma_2 D hD).2.2.1 σ⟩
  · refine ciSup_le fun g => ?_
    obtain ⟨σ, hσ⟩ := (lemma_2 D hD).2.2.2 g.1 g.2
    have : stratProfile D σ = g.1 := funext hσ
    calc worstCaseG τ α g.1 = worstCase D τ α σ := by rw [← this]; rfl
      _ ≤ _ := le_ciSup hb2 σ

lemma menu_int (C : Set (Ω → ℝ)) (hC : IsCompact C) :
    Integrable (fun s => α * upperSupp C s + (1 - α) * lowerSupp C s) τ := by
  have hc : Continuous (fun s => α * upperSupp C s + (1 - α) * lowerSupp C s) :=
    (continuous_const.mul (upper_cont C hC)).add (continuous_const.mul (lower_cont C hC))
  exact integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)

lemma formula_int [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    Integrable (fun s => α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) τ :=
  ((diag_int D hD τ α hα g hg).const_mul _).add ((lower_int D hD τ α hα g hg).const_mul _)

lemma G_le_wcg [Nonempty (Belief Ω)] (C : Set (Ω → ℝ)) (hC : IsMenu D C)
    (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g)
    (hsel : ∀ m, g m ∈ C ∧ ∀ w ∈ C, dot m.1 w ≤ dot m.1 (g m)) :
    menuValue τ α C ≤ worstCaseG τ α g := by
  rw [wcg_eq D hD τ α hα g hg]
  unfold menuValue
  refine integral_mono (menu_int D hD τ α hα C hC.2.2.1) (formula_int D hD τ α hα g hg) fun s => ?_
  have hu : upperSupp C s = dot s.1 (g s) := IsGreatest.csSup_eq
    ⟨mem_image_of_mem _ (hsel s).1, by rintro _ ⟨w, hw, rfl⟩; exact (hsel s).2 w hw⟩
  have hsub : profileHull g ⊆ C :=
    closure_minimal (convexHull_min (range_subset_iff.2 fun m => (hsel m).1) hC.2.2.2)
      hC.2.2.1.isClosed
  have hl : lowerSupp C s ≤ lowerSupp (profileHull g) s :=
    csInf_le_csInf (bdd_img s hC.2.2.1.isBounded).2
      ((hull_menu D hD g hg).2.1.image _) (image_mono hsub)
  rw [hu]
  have := mul_le_mul_of_nonneg_left hl (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
  linarith

lemma select (C : Set (Ω → ℝ)) (hC : IsMenu D C) :
    ∃ g : Belief Ω → Ω → ℝ, IsProfileMap D g ∧ ∀ m, g m ∈ C ∧ ∀ w ∈ C, dot m.1 w ≤ dot m.1 (g m) := by
  haveI : CompactSpace C := isCompact_iff_compactSpace.1 hC.2.2.1
  haveI : Nonempty C := hC.2.1.to_subtype
  set φ : Belief Ω × C → EReal := fun p => ((dot p.1.1 p.2.1 : ℝ) : EReal)
  have hφ : Continuous φ := continuous_coe_real_ereal.comp
    ((cont_dot_pair (Ω := Ω)).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨f, hf, hfmax⟩ := MeasurableSelection.exists_measurable_argmax_usc φ hφ.upperSemicontinuous
  refine ⟨fun m => (f m).1, ⟨measurable_subtype_coe.comp hf, fun m => hC.1 (f m).2⟩,
    fun m => ⟨(f m).2, fun w hw => ?_⟩⟩
  have h1 : φ (m, ⟨w, hw⟩) ≤ φ (m, f m) := by
    rw [hfmax m]; exact le_iSup (fun y => φ (m, y)) ⟨w, hw⟩
  simpa [φ] using h1

lemma G_le_opt [Nonempty (Belief Ω)] (C : Set (Ω → ℝ)) (hC : IsMenu D C) :
    menuValue τ α C ≤ optValue D τ α := by
  obtain ⟨B, hB⟩ := unif_bound D hD
  obtain ⟨g, hg, hsel⟩ := select D hD α hα C hC
  have hb1 : BddAbove (range fun g : {g : Belief Ω → Ω → ℝ // IsProfileMap D g} =>
      worstCaseG τ α g.1) := ⟨B, by
    rintro _ ⟨g, rfl⟩
    exact (le_abs_self _).trans (wcg_abs D hD τ α hα g.1 B (hB g.1 g.2))⟩
  rw [opt_eq D hD τ α hα]
  exact (G_le_wcg D hD τ α hα C hC g hg hsel).trans (le_ciSup hb1 ⟨g, hg⟩)

lemma wcg_le_G [Nonempty (Belief Ω)] (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    worstCaseG τ α g ≤ menuValue τ α (profileHull g) := by
  rw [wcg_eq D hD τ α hα g hg]
  unfold menuValue
  have hK := hull_menu D hD g hg
  refine integral_mono (formula_int D hD τ α hα g hg) (menu_int D hD τ α hα _ hK.2.2.1) fun s => ?_
  have hu : dot s.1 (g s) ≤ upperSupp (profileHull g) s :=
    le_csSup (bdd_img s hK.2.2.1.isBounded).1
      (mem_image_of_mem _ (subset_closure (subset_convexHull ℝ _ (mem_range_self s))))
  have := mul_le_mul_of_nonneg_left hu hα.1
  simp only
  linarith

open TopologicalSpace in
lemma close_pt (K1 K2 : NonemptyCompacts (feasibleProfiles D)) (w : feasibleProfiles D)
    (hw : w ∈ (K1 : Set (feasibleProfiles D))) :
    ∃ w' ∈ (K2 : Set (feasibleProfiles D)), dist w w' ≤ dist K1 K2 := by
  obtain ⟨y, hy, hd⟩ := K2.isCompact.exists_infDist_eq_dist K2.nonempty w
  refine ⟨y, hy, ?_⟩
  rw [← hd, NonemptyCompacts.dist_eq]
  exact infDist_le_hausdorffDist_of_mem hw (hausdorffEDist_ne_top_of_nonempty_of_bounded
    K1.nonempty K2.nonempty K1.isCompact.isBounded K2.isCompact.isBounded)

open TopologicalSpace in
lemma upper_lip (K1 K2 : NonemptyCompacts (feasibleProfiles D)) (s : Belief Ω) :
    upperSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s ≤
      upperSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s + dist K1 K2 := by
  have hb2 : Bornology.IsBounded (Subtype.val '' (K2 : Set (feasibleProfiles D))) :=
    (lemma_2 D hD).1.isBounded.subset (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  refine csSup_le (K1.nonempty.image _ |>.image _) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  obtain ⟨w', hw', hd⟩ := close_pt D hD α hα K1 K2 w hw
  have h1 := dot_lip s w.1 w'.1
  have h2 : dot s.1 w'.1 ≤ upperSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s :=
    le_csSup (bdd_img s hb2).1 (mem_image_of_mem _ (mem_image_of_mem _ hw'))
  rw [Subtype.dist_eq] at hd
  rw [abs_le] at h1
  linarith [h1.2]

open TopologicalSpace in
lemma lower_lip (K1 K2 : NonemptyCompacts (feasibleProfiles D)) (s : Belief Ω) :
    lowerSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s ≤
      lowerSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s + dist K1 K2 := by
  have hb2 : Bornology.IsBounded (Subtype.val '' (K2 : Set (feasibleProfiles D))) :=
    (lemma_2 D hD).1.isBounded.subset (by rintro _ ⟨x, -, rfl⟩; exact x.2)
  have : lowerSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s - dist K1 K2 ≤
      lowerSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s := by
    refine le_csInf (K1.nonempty.image _ |>.image _) ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨w', hw', hd⟩ := close_pt D hD α hα K1 K2 w hw
    have h1 := dot_lip s w.1 w'.1
    have h2 : lowerSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s ≤ dot s.1 w'.1 :=
      csInf_le (bdd_img s hb2).2 (mem_image_of_mem _ (mem_image_of_mem _ hw'))
    rw [Subtype.dist_eq] at hd
    rw [abs_le] at h1
    linarith [h1.1]
  linarith

open TopologicalSpace in
lemma Γ_lip (K1 K2 : NonemptyCompacts (feasibleProfiles D)) :
    menuValue τ α (Subtype.val '' (K1 : Set (feasibleProfiles D))) ≤
      menuValue τ α (Subtype.val '' (K2 : Set (feasibleProfiles D))) + dist K1 K2 := by
  have hc : ∀ K : NonemptyCompacts (feasibleProfiles D),
      IsCompact (Subtype.val '' (K : Set (feasibleProfiles D))) :=
    fun K => K.isCompact.image continuous_subtype_val
  unfold menuValue
  have hpt : ∀ s, α * upperSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s +
      (1 - α) * lowerSupp (Subtype.val '' (K1 : Set (feasibleProfiles D))) s ≤
      (α * upperSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s +
      (1 - α) * lowerSupp (Subtype.val '' (K2 : Set (feasibleProfiles D))) s) + dist K1 K2 := by
    intro s
    have h1 := upper_lip D hD α hα K1 K2 s
    have h2 := lower_lip D hD α hα K2 K1 s
    rw [dist_comm] at h2
    have := mul_le_mul_of_nonneg_left h1 hα.1
    have := mul_le_mul_of_nonneg_left h2 (by linarith [hα.2] : (0:ℝ) ≤ 1 - α)
    nlinarith
  have := integral_mono (menu_int D hD τ α hα _ (hc K1))
    ((menu_int D hD τ α hα _ (hc K2)).add (integrable_const (dist K1 K2))) hpt
  simp only [Pi.add_apply] at this
  rwa [integral_add (menu_int D hD τ α hα _ (hc K2)) (integrable_const _), integral_const,
    probReal_univ, one_smul] at this

open TopologicalSpace in
lemma exists_max_menu [Nonempty (Belief Ω)] :
    ∃ C, IsMenu D C ∧ ∀ C', IsMenu D C' → menuValue τ α C' ≤ menuValue τ α C := by
  haveI : CompactSpace (feasibleProfiles D) := isCompact_iff_compactSpace.1 (lemma_2 D hD).1
  have hne : (feasibleProfiles D).Nonempty := by
    haveI := agent_nonempty D hD
    obtain ⟨σ⟩ := ‹Nonempty (AgentStrat D)›
    obtain ⟨m⟩ := ‹Nonempty (Belief Ω)›
    exact ⟨_, ⟨privAt D σ m, rfl⟩⟩
  haveI : Nonempty (feasibleProfiles D) := hne.to_subtype
  set Γ : NonemptyCompacts (feasibleProfiles D) → ℝ :=
    fun K => menuValue τ α (Subtype.val '' (K : Set (feasibleProfiles D)))
  have hΓ : Continuous Γ :=
    (LipschitzWith.of_le_add fun K1 K2 => Γ_lip D hD τ α hα K1 K2).continuous
  obtain ⟨K, -, hK⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hΓ.continuousOn
  have hsubW : Subtype.val '' (K : Set (feasibleProfiles D)) ⊆ feasibleProfiles D := by
    rintro _ ⟨x, -, rfl⟩; exact x.2
  have hKne : (Subtype.val '' (K : Set (feasibleProfiles D))).Nonempty := K.nonempty.image _
  have hKb : Bornology.IsBounded (Subtype.val '' (K : Set (feasibleProfiles D))) :=
    (lemma_2 D hD).1.isBounded.subset hsubW
  set C := closure (convexHull ℝ (Subtype.val '' (K : Set (feasibleProfiles D))))
  have hCW : C ⊆ feasibleProfiles D :=
    closure_minimal (convexHull_min hsubW (lemma_2 D hD).2.1) (lemma_2 D hD).1.isClosed
  have hCm : IsMenu D C := ⟨hCW, hKne.mono ((subset_convexHull ℝ _).trans subset_closure),
    (lemma_2 D hD).1.of_isClosed_subset isClosed_closure hCW, (convex_convexHull ℝ _).closure⟩
  have hCK : menuValue τ α C = Γ K := by
    simp only [Γ, menuValue, C, upper_hull _ hKne hKb, lower_hull _ hKne hKb]
  refine ⟨C, hCm, fun C' hC' => ?_⟩
  have hpre : IsCompact (Subtype.val ⁻¹' C' : Set (feasibleProfiles D)) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hC'.1]
    exact hC'.2.2.1
  obtain ⟨w, hw⟩ := hC'.2.1
  set K' : NonemptyCompacts (feasibleProfiles D) := ⟨⟨_, hpre⟩, ⟨⟨w, hC'.1 hw⟩, hw⟩⟩
  have : Γ K' = menuValue τ α C' := by
    simp only [Γ, K']
    rw [show ((⟨⟨_, hpre⟩, ⟨⟨w, hC'.1 hw⟩, hw⟩⟩ : NonemptyCompacts (feasibleProfiles D)) :
      Set (feasibleProfiles D)) = Subtype.val ⁻¹' C' from rfl, Subtype.image_preimage_coe,
      inter_eq_right.2 hC'.1]
  rw [← this, hCK]
  exact hK (mem_univ K')

end Model

end L3

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (α : ℝ) (hα : α ∈ Icc (0 : ℝ) 1) :
    (∀ g : Belief Ω → Ω → ℝ, IsProfileMap D g →
        worstCaseG τ α g = ∫ s, (α * dot s.1 (g s) + (1 - α) * lowerSupp (profileHull g) s) ∂τ) ∧
      optValue D τ α = ⨆ g : {g : Belief Ω → Ω → ℝ // IsProfileMap D g}, worstCaseG τ α g.1 ∧
      (∃ C : Set (Ω → ℝ), IsMenu D C ∧ menuValue τ α C = optValue D τ α ∧
        ∀ C' : Set (Ω → ℝ), IsMenu D C' → menuValue τ α C' ≤ menuValue τ α C) ∧
      ∀ C : Set (Ω → ℝ), IsMenu D C →
        (∀ C' : Set (Ω → ℝ), IsMenu D C' → menuValue τ α C' ≤ menuValue τ α C) →
        ∀ σ : AgentStrat D,
          (∀ m, stratProfile D σ m ∈ C ∧ ∀ w ∈ C, dot m.1 w ≤ dot m.1 (stratProfile D σ m)) →
          IsOptimal D τ α σ := by
  haveI : IsProbabilityMeasure τ := hτ.1
  haveI : Nonempty (Belief Ω) := ⟨μ₀⟩
  obtain ⟨C, hC, hCmax⟩ := L3.exists_max_menu D hD τ α hα
  have hCopt : menuValue τ α C = optValue D τ α := by
    apply le_antisymm (L3.G_le_opt D hD τ α hα C hC)
    rw [L3.opt_eq D hD τ α hα]
    haveI := L3.agent_nonempty D hD
    obtain ⟨σ0⟩ := ‹Nonempty (AgentStrat D)›
    haveI : Nonempty {g : Belief Ω → Ω → ℝ // IsProfileMap D g} :=
      ⟨⟨stratProfile D σ0, (lemma_2 D hD).2.2.1 σ0⟩⟩
    exact ciSup_le fun g => (L3.wcg_le_G D hD τ α hα g.1 g.2).trans
      (hCmax _ (L3.hull_menu D hD g.1 g.2))
  refine ⟨fun g hg => L3.wcg_eq D hD τ α hα g hg, L3.opt_eq D hD τ α hα,
    ⟨C, hC, hCopt, hCmax⟩, fun C' hC' hC'max σ hσ σ' => ?_⟩
  obtain ⟨B, hB⟩ := L3.unif_bound D hD
  have hb2 : BddAbove (range fun σ => worstCase D τ α σ) := ⟨B, by
    rintro _ ⟨σ, rfl⟩
    exact (le_abs_self _).trans (L3.wcg_abs D hD τ α hα _ B (hB _ ((lemma_2 D hD).2.2.1 σ)))⟩
  calc worstCase D τ α σ' ≤ optValue D τ α := le_ciSup hb2 σ'
    _ = menuValue τ α C := hCopt.symm
    _ ≤ menuValue τ α C' := hC'max C hC
    _ ≤ worstCaseG τ α (stratProfile D σ) :=
        L3.G_le_wcg D hD τ α hα C' hC' _ ((lemma_2 D hD).2.2.1 σ) hσ
    _ = worstCase D τ α σ := rfl
