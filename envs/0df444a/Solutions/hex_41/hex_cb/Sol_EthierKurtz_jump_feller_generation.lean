-- Prove2me | solution 1 for EthierKurtz.jump_feller_generation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:34:48.87438+00:00
-- url     : https://prove2.me/submissions/ed1bb83b-7761-47f6-981d-6e2b9bfa2cbd

import Mathlib
import Definitions.hex_96.hex_c0.Def_EthierKurtz_weightedJumpGraph
import Definitions.hex_1d.hex_cf.Def_EthierKurtz_IsStronglyContinuousContractionSemigroup
import Theorems.hex_ad.hex_a2.Thm_EthierKurtz_hille_yosida_closed_dissipative_relation

section ModDual
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology
open scoped CompactlySupported ZeroAtInfty

namespace JumpFeller

lemma c0b {X : Type*} [TopologicalSpace X] (g : C₀(X, ℝ)) (q : X) : ‖g q‖ ≤ ‖g‖ := by
  have := g.toBCF.norm_coe_le_norm q
  rwa [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm] at this

lemma c0nle {X : Type*} [TopologicalSpace X] (g : C₀(X, ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ q, ‖g q‖ ≤ C) : ‖g‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

lemma pos_dominant {X : Type*} [TopologicalSpace X] [Nonempty X]
    (Λ : StrongDual ℝ C₀(X, ℝ)) :
    ∃ L : C₀(X, ℝ) →ₗ[ℝ] ℝ, (∀ g : C₀(X, ℝ), (∀ q, 0 ≤ g q) → 0 ≤ L g) ∧
      (∀ g : C₀(X, ℝ), (∀ q, 0 ≤ g q) → Λ g ≤ L g) ∧ ∀ g, L g ≤ ‖Λ‖ * ‖g‖ := by
  set c := ‖Λ‖ with hc
  have hc0 : 0 ≤ c := by rw [hc]; exact norm_nonneg Λ
  have hbdd : ∀ g : C₀(X, ℝ), BddAbove (Set.range fun q => max (g q) 0) := fun g =>
    ⟨‖g‖, by
      rintro _ ⟨q, rfl⟩
      exact max_le ((le_abs_self _).trans (c0b g q)) (norm_nonneg g)⟩
  let S : C₀(X, ℝ) → ℝ := fun g => ⨆ q, max (g q) 0
  have hS0 : ∀ g, 0 ≤ S g := fun g =>
    (le_max_right (g (Classical.arbitrary X)) 0).trans (le_ciSup (hbdd g) _)
  have hSle : ∀ g q, max (g q) 0 ≤ S g := fun g q => le_ciSup (hbdd g) q
  have hShom : ∀ t : ℝ, 0 ≤ t → ∀ g, S (t • g) = t * S g := by
    intro t ht g
    simp only [S, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
    rw [Real.mul_iSup_of_nonneg ht]
    congr 1; ext q
    rw [mul_max_of_nonneg _ _ ht, mul_zero]
  have hSadd : ∀ a b, S (a + b) ≤ S a + S b := by
    intro a b
    refine ciSup_le fun q => ?_
    have h1 := hSle a q
    have h2 := hSle b q
    simp only [ZeroAtInftyContinuousMap.add_apply]
    refine max_le ?_ (add_nonneg (hS0 a) (hS0 b))
    have := le_max_left (a q) 0
    have := le_max_left (b q) 0
    linarith
  let N : C₀(X, ℝ) → ℝ := fun g => c * S g
  let P := {g : C₀(X, ℝ) // ∀ q, 0 ≤ g q}
  haveI : Nonempty P := ⟨⟨0, fun q => le_rfl⟩⟩
  have hlow : ∀ x (g : P), -(c * ‖x‖) ≤ N (x + g.1) - Λ g.1 := by
    intro x g
    have hg : ‖g.1‖ ≤ S (x + g.1) + ‖x‖ := by
      refine c0nle _ (add_nonneg (hS0 _) (norm_nonneg _)) fun q => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (g.2 q)]
      have h1 := hSle (x + g.1) q
      have h2 := le_max_left ((x + g.1) q) 0
      have h34 := abs_le.1 (show |x q| ≤ ‖x‖ from c0b x q)
      simp only [ZeroAtInftyContinuousMap.add_apply] at h1 h2
      linarith [h34.1, h34.2]
    have hΛ : Λ g.1 ≤ c * ‖g.1‖ := (le_abs_self _).trans (Λ.le_opNorm g.1)
    have := mul_le_mul_of_nonneg_left hg hc0
    simp only [N]
    nlinarith
  let N' : C₀(X, ℝ) → ℝ := fun x => ⨅ g : P, (N (x + g.1) - Λ g.1)
  have hbddN' : ∀ x, BddBelow (Set.range fun g : P => N (x + g.1) - Λ g.1) := fun x =>
    ⟨-(c * ‖x‖), by rintro _ ⟨g, rfl⟩; exact hlow x g⟩
  have hN'le : ∀ x (g : P), N' x ≤ N (x + g.1) - Λ g.1 := fun x g => ciInf_le (hbddN' x) g
  have hNhom : ∀ t : ℝ, 0 ≤ t → ∀ g, N (t • g) = t * N g := by
    intro t ht g; simp only [N]; rw [hShom t ht]; ring
  have hN'hom : ∀ t : ℝ, 0 < t → ∀ x, N' (t • x) = t * N' x := by
    intro t ht x
    apply le_antisymm
    · -- `N' (t x) ≤ t (N(x+g) - Λ g)` for every `g`
      have : N' (t • x) / t ≤ N' x := by
        refine le_ciInf fun g => ?_
        rw [div_le_iff₀ ht]
        have hg' : ∀ q, 0 ≤ (t • g.1) q := fun q => by
          simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]; exact mul_nonneg ht.le (g.2 q)
        have := hN'le (t • x) ⟨t • g.1, hg'⟩
        simp only at this
        rw [show t • x + t • g.1 = t • (x + g.1) by ext q; simp [mul_add], hNhom t ht.le,
          map_smul, smul_eq_mul] at this
        linarith
      rw [div_le_iff₀ ht] at this; linarith
    · refine le_ciInf fun g => ?_
      have hg' : ∀ q, 0 ≤ (t⁻¹ • g.1) q := fun q => by
        simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.2 ht.le) (g.2 q)
      have := hN'le x ⟨t⁻¹ • g.1, hg'⟩
      simp only at this
      have e : t • x + g.1 = t • (x + t⁻¹ • g.1) := by
        ext q; simp [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne']
      rw [e, hNhom t ht.le]
      have e2 : Λ g.1 = t * Λ (t⁻¹ • g.1) := by
        rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
      rw [e2]
      nlinarith
  have hN'add : ∀ x y, N' (x + y) ≤ N' x + N' y := by
    intro x y
    have : N' (x + y) - N' y ≤ N' x := by
      refine le_ciInf fun g1 => ?_
      have : N' (x + y) - (N (x + g1.1) - Λ g1.1) ≤ N' y := by
        refine le_ciInf fun g2 => ?_
        have hg : ∀ q, 0 ≤ (g1.1 + g2.1) q := fun q => by
          simp only [ZeroAtInftyContinuousMap.add_apply]; exact add_nonneg (g1.2 q) (g2.2 q)
        have h1 := hN'le (x + y) ⟨g1.1 + g2.1, hg⟩
        simp only at h1
        have h2 : x + y + (g1.1 + g2.1) = (x + g1.1) + (y + g2.1) := by abel
        rw [h2, map_add] at h1
        have h3 : N ((x + g1.1) + (y + g2.1)) ≤ N (x + g1.1) + N (y + g2.1) := by
          simp only [N]; rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hSadd _ _) hc0
        linarith
      linarith
    linarith
  obtain ⟨L, -, hL⟩ := exists_extension_of_le_sublinear
    (⟨⊥, 0⟩ : C₀(X, ℝ) →ₗ.[ℝ] ℝ) N' hN'hom hN'add
    (fun x => by
      have hx : (x : C₀(X, ℝ)) = 0 := (Submodule.mem_bot ℝ).1 x.2
      show (0 : (⊥ : Submodule ℝ C₀(X, ℝ)) →ₗ[ℝ] ℝ) x ≤ N' x
      rw [LinearMap.zero_apply, hx]
      refine le_ciInf fun g => ?_
      have := hlow 0 g
      simpa using this)
  refine ⟨L, fun g hg => ?_, fun g hg => ?_, fun g => ?_⟩
  · have h1 := (hL (-g)).trans (hN'le (-g) ⟨0, fun q => le_rfl⟩)
    simp only [add_zero, map_zero, sub_zero, map_neg] at h1
    have h2 : S (-g) = 0 := le_antisymm (ciSup_le fun q => max_le (by simp; exact hg q) le_rfl)
      (hS0 _)
    simp only [N, h2, mul_zero] at h1
    linarith
  · have h1 := (hL (-g)).trans (hN'le (-g) ⟨g, hg⟩)
    simp only [neg_add_cancel, map_neg] at h1
    have h2 : N 0 = 0 := by
      have := hNhom 0 le_rfl 0; simpa using this
    rw [h2] at h1
    linarith
  · have h1 := (hL g).trans (hN'le g ⟨0, fun q => le_rfl⟩)
    simp only [add_zero, map_zero, sub_zero] at h1
    refine h1.trans ?_
    simp only [N]
    refine mul_le_mul_of_nonneg_left (ciSup_le fun q => max_le ?_ (norm_nonneg _)) hc0
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact c0b g q)


section Rep

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- a compactly supported continuous function as an element of `C₀` -/
def toC0 (f : C_c(X, ℝ)) : C₀(X, ℝ) := ⟨⟨f, f.continuous⟩, ZeroAtInftyContinuousMapClass.zero_at_infty f⟩

lemma toC0_apply (f : C_c(X, ℝ)) (x : X) : toC0 f x = f x := rfl

/-- Urysohn bump in `C_c` equal to one on a compact set -/
lemma exists_cc_one {K : Set X} (hK : IsCompact K) :
    ∃ f : C_c(X, ℝ), (∀ x ∈ K, f x = 1) ∧ ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨f, h1, -, hcs, hI⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (Set.disjoint_empty K)
  exact ⟨⟨f, hcs⟩, fun x hx => h1 hx, fun x => hI x⟩

/-- cutoff approximation of a `C₀` function by a compactly supported one -/
lemma exists_cc_close (v : C₀(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : C_c(X, ℝ), ∀ x, |v x - w x| ≤ ε := by
  have hK : IsCompact {x | ε ≤ |v x|} := by
    have ht := (ZeroAtInftyContinuousMapClass.zero_at_infty v)
    have hc : IsClosed {x | ε ≤ |v x|} := isClosed_le continuous_const (v.continuous.abs)
    have hev : {x | |v x| < ε} ∈ cocompact X := by
      exact ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa using hε))
    obtain ⟨t, htc, hts⟩ := mem_cocompact.1 hev
    refine htc.of_isClosed_subset hc fun x hx => ?_
    by_contra hxt
    have := hts hxt
    simp only [Set.mem_ofPred_eq] at this hx
    linarith
  obtain ⟨f, hf1, hf01⟩ := exists_cc_one hK
  refine ⟨⟨⟨fun x => f x * v x, f.continuous.mul v.continuous⟩, f.hasCompactSupport.mul_right⟩,
    fun x => ?_⟩
  show |v x - f x * v x| ≤ ε
  by_cases hx : ε ≤ |v x|
  · rw [hf1 x hx]; simp; exact hε.le
  · push Not at hx
    have h01 := hf01 x
    rw [show v x - f x * v x = (1 - f x) * v x by ring, abs_mul, abs_of_nonneg (by linarith)]
    nlinarith [abs_nonneg (v x)]


/-- positive bounded linear functionals on `C₀` are integrals against finite measures -/
theorem pos_rep (P : C₀(X, ℝ) →ₗ[ℝ] ℝ) (hpos : ∀ g : C₀(X, ℝ), (∀ q, 0 ≤ g q) → 0 ≤ P g)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ g, P g ≤ C * ‖g‖) :
    ∃ μ : Measure X, IsFiniteMeasure μ ∧ ∀ v : C₀(X, ℝ), P v = ∫ q, v q ∂μ := by
  have hC2 : ∀ g, |P g| ≤ C * ‖g‖ := fun g => by
    rw [abs_le]; constructor
    · have := hC (-g); rw [map_neg, norm_neg] at this; linarith
    · exact hC g
  let Lc : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => P (toC0 f)
      map_add' := fun f g => by rw [← map_add]; rfl
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, smul_eq_mul]; rw [← smul_eq_mul, ← map_smul]; rfl }
  let Λc : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Lc (fun f hf => hpos _ (fun q => hf q))
  set μ := RealRMK.rieszMeasure Λc
  have hK : ∀ K : Set X, IsCompact K → μ K ≤ ENNReal.ofReal C := by
    intro K hKc
    obtain ⟨f, hf1, hf01⟩ := exists_cc_one hKc
    refine (RealRMK.rieszMeasure_le_of_eq_one Λc (fun x => (hf01 x).1) hKc hf1).trans ?_
    refine ENNReal.ofReal_le_ofReal ?_
    show P (toC0 f) ≤ C
    refine (hC _).trans ?_
    have hn : ‖toC0 f‖ ≤ 1 := c0nle _ zero_le_one fun q => by
      rw [toC0_apply, Real.norm_eq_abs, abs_of_nonneg (hf01 q).1]; exact (hf01 q).2
    nlinarith [norm_nonneg (toC0 f)]
  have hfin : IsFiniteMeasure μ := by
    constructor
    rw [isOpen_univ.measure_eq_iSup_isCompact μ]
    refine lt_of_le_of_lt (iSup₂_le fun K _ => iSup_le fun hKc => hK K hKc) ENNReal.ofReal_lt_top
  refine ⟨μ, hfin, fun v => ?_⟩
  -- approximate by compactly supported functions
  have hcc : ∀ w : C_c(X, ℝ), P (toC0 w) = ∫ q, w q ∂μ := fun w =>
    (RealRMK.integral_rieszMeasure Λc w).symm
  have hint : ∀ u : C₀(X, ℝ), Integrable (fun q => u q) μ := fun u =>
    Integrable.of_bound u.continuous.aestronglyMeasurable ‖u‖ (ae_of_all _ fun q => c0b u q)
  set m := μ.real Set.univ
  have key : ∀ ε > 0, |P v - ∫ q, v q ∂μ| ≤ (C + m) * ε := by
    intro ε hε
    obtain ⟨w, hw⟩ := exists_cc_close v hε
    have hn : ‖v - toC0 w‖ ≤ ε := c0nle _ hε.le fun q => by
      rw [ZeroAtInftyContinuousMap.sub_apply, toC0_apply, Real.norm_eq_abs]; exact hw q
    have e1 : |P v - P (toC0 w)| ≤ C * ε := by
      rw [← map_sub]; refine (hC2 _).trans ?_
      exact mul_le_mul_of_nonneg_left hn hC0
    have e2 : |∫ q, w q ∂μ - ∫ q, v q ∂μ| ≤ m * ε := by
      have hw' : Integrable (fun q => w q) μ := hint (toC0 w)
      rw [← integral_sub hw' (hint v)]
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := ε) (ae_of_all _ fun q => ?_)).trans (le_of_eq ?_)
      · rw [Real.norm_eq_abs, abs_sub_comm]; exact hw q
      · simp [m, mul_comm]
    rw [hcc w] at e1
    calc |P v - ∫ q, v q ∂μ| ≤ |P v - ∫ q, w q ∂μ| + |∫ q, w q ∂μ - ∫ q, v q ∂μ| := abs_sub_le _ _ _
      _ ≤ C * ε + m * ε := add_le_add e1 e2
      _ = _ := by ring
  have hm0 : 0 ≤ m := measureReal_nonneg
  by_contra hne
  have hp : 0 < |P v - ∫ q, v q ∂μ| := abs_pos.2 (sub_ne_zero.2 hne)
  have := key (|P v - ∫ q, v q ∂μ| / (2 * (C + m + 1))) (by positivity)
  have h2 : (C + m) * (|P v - ∫ q, v q ∂μ| / (2 * (C + m + 1))) < |P v - ∫ q, v q ∂μ| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith

/-- continuous linear functionals on `C₀` respect bounded pointwise convergence -/
theorem bp_cont [Nonempty X] (ℓ : StrongDual ℝ C₀(X, ℝ)) (v : ℕ → C₀(X, ℝ)) (w : C₀(X, ℝ))
    {M : ℝ} (hM : ∀ n q, |v n q| ≤ M) (hpt : ∀ q, Tendsto (fun n => v n q) atTop (𝓝 (w q))) :
    Tendsto (fun n => ℓ (v n)) atTop (𝓝 (ℓ w)) := by
  obtain ⟨L, hL0, hLℓ, hLb⟩ := pos_dominant ℓ
  obtain ⟨μ1, h1, hμ1⟩ := pos_rep L hL0 (norm_nonneg ℓ) hLb
  have hb2 : ∀ g, (L - ℓ.toLinearMap) g ≤ (2 * ‖ℓ‖) * ‖g‖ := fun g => by
    simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe]
    have a := hLb g
    have b := neg_le_of_abs_le ((le_of_eq (Real.norm_eq_abs _).symm).trans (ℓ.le_opNorm g))
    linarith
  obtain ⟨μ2, h2, hμ2⟩ := pos_rep (L - ℓ.toLinearMap) (fun g hg => by
    have := hLℓ g hg
    simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe]; linarith)
    (by have := norm_nonneg ℓ; positivity) hb2
  have hrep : ∀ u : C₀(X, ℝ), ℓ u = ∫ q, u q ∂μ1 - ∫ q, u q ∂μ2 := by
    intro u
    have a := hμ1 u
    have b := hμ2 u
    simp only [LinearMap.sub_apply, ContinuousLinearMap.coe_coe] at b
    linarith
  simp_rw [hrep]
  have dct : ∀ (μ : Measure X) [IsFiniteMeasure μ],
      Tendsto (fun n => ∫ q, v n q ∂μ) atTop (𝓝 (∫ q, w q ∂μ)) := by
    intro μ _
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => (v n).continuous.aestronglyMeasurable)
      (integrable_const M) (fun n => ae_of_all _ fun q => ?_) (ae_of_all _ hpt)
    rw [Real.norm_eq_abs]; exact hM n q
  exact (dct μ1).sub (dct μ2)

end Rep

end JumpFeller

end ModDual

section ModJump
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction

namespace JumpFeller

variable {E : Type*} [MetricSpace E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

/-- the jump kernel operator -/
noncomputable def Kf (μ : E → ProbabilityMeasure E) (f : E → ℝ) (x : E) : ℝ := ∫ y, f y ∂(μ x : Measure E)

lemma K_continuous {μ : E → ProbabilityMeasure E} (hweak : Continuous μ) (f : E →ᵇ ℝ) :
    Continuous (Kf μ f) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp hweak

lemma K_abs_le (μ : E → ProbabilityMeasure E) {f : E → ℝ} {M : ℝ} (hf : ∀ y, |f y| ≤ M)
    (x : E) : |Kf μ f x| ≤ M := by
  unfold Kf
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := M) (ae_of_all _ fun y => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]; exact hf y

lemma integrable_of_c0 (μ : E → ProbabilityMeasure E) (f : C₀(E, ℝ)) (x : E) :
    Integrable (fun y => f y) (μ x : Measure E) :=
  Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖ (ae_of_all _ fun y => c0b f y)

lemma jumpOp_eq (rate : E → ℝ) (μ : E → ProbabilityMeasure E) (f : C₀(E, ℝ)) (x : E) :
    EthierKurtz.jumpOperator rate μ f x = rate x * (Kf μ f x - f x) := by
  unfold EthierKurtz.jumpOperator Kf
  rw [integral_sub (integrable_of_c0 μ f x) (integrable_const _)]
  simp


lemma isCompact_ge_abs (f : C₀(E, ℝ)) {ε : ℝ} (hε : 0 < ε) : IsCompact {x | ε ≤ |f x|} := by
  have ht := (ZeroAtInftyContinuousMapClass.zero_at_infty f)
  have hc : IsClosed {x | ε ≤ |f x|} := isClosed_le continuous_const (f.continuous.abs)
  have hev : {x | |f x| < ε} ∈ cocompact E :=
    ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < ε by simpa using hε))
  obtain ⟨t, htc, hts⟩ := mem_cocompact.1 hev
  refine htc.of_isClosed_subset hc fun x hx => ?_
  by_contra hxt
  have := hts hxt
  simp only [Set.mem_ofPred_eq] at this hx
  linarith

/-- a `C₀` function attains the maximum of its absolute value -/
lemma exists_max_abs [Nonempty E] (f : C₀(E, ℝ)) : ∃ x0, ∀ x, |f x| ≤ |f x0| := by
  by_cases h : ∀ x, f x = 0
  · exact ⟨Classical.arbitrary E, fun x => by simp [h]⟩
  push Not at h
  obtain ⟨x1, hx1⟩ := h
  have hp : 0 < |f x1| := abs_pos.2 hx1
  obtain ⟨x0, hx0K, hx0⟩ := (isCompact_ge_abs f hp).exists_isMaxOn ⟨x1, show |f x1| ≤ |f x1| from le_refl _⟩
    (f.continuous.abs.continuousOn)
  refine ⟨x0, fun x => ?_⟩
  by_cases hx : |f x1| ≤ |f x|
  · exact hx0 hx
  · push Not at hx
    exact hx.le.trans (hx0 (le_refl _ : |f x1| ≤ |f x1|))

/-- a `C₀` function with a negative value attains its minimum -/
lemma exists_min_of_neg (f : C₀(E, ℝ)) {x1 : E} (hx1 : f x1 < 0) : ∃ x0, ∀ x, f x0 ≤ f x := by
  have hp : 0 < |f x1| := abs_pos.2 hx1.ne
  obtain ⟨x0, hx0K, hx0⟩ := (isCompact_ge_abs f hp).exists_isMinOn ⟨x1, show |f x1| ≤ |f x1| from le_refl _⟩
    (f.continuous.continuousOn)
  refine ⟨x0, fun x => ?_⟩
  have h0 : f x0 ≤ f x1 := hx0 (le_refl _ : |f x1| ≤ |f x1|)
  by_cases hx : |f x1| ≤ |f x|
  · exact hx0 hx
  · push Not at hx
    have := abs_lt.1 hx
    rw [abs_of_neg hx1] at this
    linarith [this.1]


/-- the bundled hypotheses of Theorem 3.1 -/
structure JData (E : Type*) [MetricSpace E] [LocallyCompactSpace E] [MeasurableSpace E]
    [BorelSpace E] where
  rate : C(E, ℝ)
  γ : C(E, ℝ)
  η : C(E, ℝ)
  μ : E → ProbabilityMeasure E
  hrate : ∀ x, 0 ≤ rate x
  hweak : Continuous μ
  hγ : ∀ x, 0 < γ x
  hη : ∀ x, 0 < η x
  hγvanish : Tendsto (fun x => (γ x)⁻¹) (cocompact E) (𝓝 0)
  hηvanish : Tendsto (fun x => (η x)⁻¹) (cocompact E) (𝓝 0)
  C₁ : ℝ
  h32 : ∀ x, rate x / γ x ≤ C₁
  h33 : ∀ K : Set E, IsCompact K →
      Tendsto (fun x => rate x * ((μ x : Measure E) K).toReal) (cocompact E) (𝓝 0)
  C₂ : ℝ
  h34 : ∀ x, rate x * (∫ y, (γ x - γ y) / γ y ∂(μ x : Measure E)) ≤ C₂
  h35integrable : ∀ x, 0 < rate x → Integrable (fun y => (η y - η x) / η x) (μ x : Measure E)
  C₃ : ℝ
  h35 : ∀ x, rate x * (∫ y, (η y - η x) / η x ∂(μ x : Measure E)) ≤ C₃

namespace JData

variable (J : JData E)

/-- the weight `h = 1/γ` as a `C₀` function -/
noncomputable def hC : C₀(E, ℝ) :=
  ⟨⟨fun x => (J.γ x)⁻¹, J.γ.continuous.inv₀ fun x => (J.hγ x).ne'⟩, J.hγvanish⟩

lemma hC_apply (x : E) : J.hC x = (J.γ x)⁻¹ := rfl

lemma hC_pos (x : E) : 0 < J.hC x := inv_pos.2 (J.hγ x)

lemma W1 (x : E) : J.rate x * J.hC x ≤ J.C₁ := by
  rw [hC_apply, ← div_eq_mul_inv]; exact J.h32 x

lemma W2 (x : E) : J.rate x * (Kf J.μ J.hC x - J.hC x) ≤ J.C₂ * J.hC x := by
  have hint := integrable_of_c0 J.μ J.hC x
  have e : ∫ y, (J.γ x - J.γ y) / J.γ y ∂(J.μ x : Measure E) = J.γ x * Kf J.μ J.hC x - 1 := by
    have : ∀ y, (J.γ x - J.γ y) / J.γ y = J.γ x * J.hC y - 1 := fun y => by
      rw [hC_apply]; field_simp [(J.hγ y).ne']
    simp_rw [this]
    rw [integral_sub (hint.const_mul _) (integrable_const _), integral_const_mul]
    simp [Kf]
  have h := J.h34 x
  rw [e] at h
  have hg := J.hγ x
  have hh : J.hC x * J.γ x = 1 := by rw [hC_apply]; field_simp
  have hhp := J.hC_pos x
  have : J.rate x * (Kf J.μ J.hC x - J.hC x) = J.hC x * (J.rate x * (J.γ x * Kf J.μ J.hC x - 1)) := by
    rw [hC_apply]; field_simp
  rw [this]
  calc J.hC x * (J.rate x * (J.γ x * Kf J.μ J.hC x - 1)) ≤ J.hC x * J.C₂ :=
        mul_le_mul_of_nonneg_left h hhp.le
    _ = _ := by ring

lemma W4 (x : E) (hr : 0 < J.rate x) :
    J.rate x * (Kf J.μ J.η x - J.η x) ≤ J.C₃ * J.η x := by
  have hint := J.h35integrable x hr
  have hη := J.hη x
  have hηint : Integrable (fun y => J.η y) (J.μ x : Measure E) := by
    have := (hint.mul_const (J.η x)).add (integrable_const (J.η x))
    refine this.congr (ae_of_all _ fun y => ?_)
    simp only [Pi.add_apply]; field_simp; ring
  have e : ∫ y, (J.η y - J.η x) / J.η x ∂(J.μ x : Measure E) = (Kf J.μ J.η x - J.η x) / J.η x := by
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_sub hηint (integrable_const _)]
    simp [Kf]
  have h := J.h35 x
  rw [e] at h
  have : J.rate x * (Kf J.μ J.η x - J.η x) = J.η x * (J.rate x * ((Kf J.μ J.η x - J.η x) / J.η x)) := by
    field_simp
  rw [this]
  calc _ ≤ J.η x * J.C₃ := mul_le_mul_of_nonneg_left h hη.le
    _ = _ := by ring

end JData


namespace JData

variable (J : JData E)

/-- pairs satisfying the jump equation pointwise -/
def PW : Set (C₀(E, ℝ) × C₀(E, ℝ)) :=
  {p | ∀ x, p.2 x = J.rate x * (Kf J.μ p.1 x - p.1 x)}

lemma Kf_lip (f g : C₀(E, ℝ)) (x : E) : |Kf J.μ f x - Kf J.μ g x| ≤ ‖f - g‖ := by
  have : Kf J.μ f x - Kf J.μ g x = Kf J.μ (⇑(f - g)) x := by
    unfold Kf
    rw [← integral_sub (integrable_of_c0 J.μ f x) (integrable_of_c0 J.μ g x)]
    rfl
  rw [this]
  exact K_abs_le J.μ (fun y => by rw [← Real.norm_eq_abs]; exact c0b _ y) x

lemma PW_closed : IsClosed J.PW := by
  have : J.PW = ⋂ x : E, {p : C₀(E, ℝ) × C₀(E, ℝ) | p.2 x = J.rate x * (Kf J.μ p.1 x - p.1 x)} := by
    ext p; simp [PW]
  rw [this]
  refine isClosed_iInter fun x => isClosed_eq ?_ ?_
  · exact (show Continuous fun φ : C₀(E, ℝ) => φ x from
      LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b => by
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← ZeroAtInftyContinuousMap.sub_apply,
          ← Real.norm_eq_abs]; exact c0b _ _)).comp continuous_snd
  · refine continuous_const.mul (Continuous.sub ?_ ?_)
    · exact (show Continuous fun φ : C₀(E, ℝ) => Kf J.μ (φ : E → ℝ) x from
        LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b => by
        rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]; exact J.Kf_lip a b x)).comp continuous_fst
    · exact (show Continuous fun φ : C₀(E, ℝ) => φ x from
        LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b => by
          rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← ZeroAtInftyContinuousMap.sub_apply,
            ← Real.norm_eq_abs]; exact c0b _ _)).comp continuous_fst

lemma Kf_ge_min {f : C₀(E, ℝ)} {x0 : E} (h : ∀ x, f x0 ≤ f x) (x : E) : f x0 ≤ Kf J.μ f x := by
  unfold Kf
  have : ∫ _y, f x0 ∂(J.μ x : Measure E) ≤ ∫ y, f y ∂(J.μ x : Measure E) :=
    integral_mono (integrable_const _) (integrable_of_c0 J.μ f x) h
  simpa using this

lemma Kf_le_max {f : C₀(E, ℝ)} {x0 : E} (h : ∀ x, f x ≤ f x0) (x : E) : Kf J.μ f x ≤ f x0 := by
  unfold Kf
  have : ∫ y, f y ∂(J.μ x : Measure E) ≤ ∫ _y, f x0 ∂(J.μ x : Measure E) :=
    integral_mono (integrable_of_c0 J.μ f x) (integrable_const _) h
  simpa using this

/-- resolvent positivity (minimum principle) on `PW` -/
lemma PW_pos {p : C₀(E, ℝ) × C₀(E, ℝ)} (hp : p ∈ J.PW) {lam : ℝ} (hlam : 0 < lam)
    (h : ∀ x, 0 ≤ (lam • p.1 - p.2) x) : ∀ x, 0 ≤ p.1 x := by
  intro x1
  by_contra hneg
  push Not at hneg
  obtain ⟨x0, hx0⟩ := exists_min_of_neg p.1 hneg
  have hmin : p.1 x0 < 0 := lt_of_le_of_lt (hx0 x1) hneg
  have hg : 0 ≤ p.2 x0 := by
    rw [hp x0]
    exact mul_nonneg (J.hrate x0) (sub_nonneg.2 (J.Kf_ge_min hx0 x0))
  have := h x0
  simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul] at this
  nlinarith

/-- dissipativity on `PW` -/
lemma PW_diss [Nonempty E] {p : C₀(E, ℝ) × C₀(E, ℝ)} (hp : p ∈ J.PW) {lam : ℝ} (hlam : 0 < lam) :
    lam * ‖p.1‖ ≤ ‖lam • p.1 - p.2‖ := by
  obtain ⟨x0, hx0⟩ := exists_max_abs p.1
  have hn : ‖p.1‖ = |p.1 x0| := le_antisymm (c0nle _ (abs_nonneg _) fun q => by
    rw [Real.norm_eq_abs]; exact hx0 q) (by rw [← Real.norm_eq_abs]; exact c0b _ _)
  rw [hn]
  have hb : |(lam • p.1 - p.2) x0| ≤ ‖lam • p.1 - p.2‖ := by rw [← Real.norm_eq_abs]; exact c0b _ _
  refine le_trans ?_ hb
  simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
  rw [hp x0]
  rcases le_or_gt 0 (p.1 x0) with hpos | hneg
  · have hmax : ∀ x, p.1 x ≤ p.1 x0 := fun x => by
      have := hx0 x; rw [abs_of_nonneg hpos] at this; exact (le_abs_self _).trans this
    have hK := J.Kf_le_max hmax x0
    have hr := J.hrate x0
    rw [abs_of_nonneg hpos]
    have : J.rate x0 * (Kf J.μ p.1 x0 - p.1 x0) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr (by linarith)
    rw [abs_of_nonneg (by nlinarith)]
    linarith
  · have hmin : ∀ x, p.1 x0 ≤ p.1 x := fun x => by
      have := hx0 x; rw [abs_of_neg hneg] at this; linarith [neg_abs_le (p.1 x)]
    have hK := J.Kf_ge_min hmin x0
    have hr := J.hrate x0
    rw [abs_of_neg hneg]
    have : 0 ≤ J.rate x0 * (Kf J.μ p.1 x0 - p.1 x0) := mul_nonneg hr (by linarith)
    rw [abs_of_neg (by nlinarith)]
    linarith

end JData

end JumpFeller

end ModJump

section ModTrunc
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction NNReal CompactlySupported

namespace JumpFeller

variable {E : Type*} [MetricSpace E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

namespace JData

variable (J : JData E)

/-- the truncated rate -/
def lt (φ : C_c(E, ℝ)) (x : E) : ℝ := φ x * J.rate x

lemma lt_nonneg {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : E) : 0 ≤ J.lt φ x :=
  mul_nonneg (hφ x).1 (J.hrate x)

lemma lt_le {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : E) : J.lt φ x ≤ J.rate x := by
  unfold lt; nlinarith [(hφ x).1, (hφ x).2, J.hrate x]

lemma lt_continuous (φ : C_c(E, ℝ)) : Continuous (J.lt φ) := φ.continuous.mul J.rate.continuous

lemma lt_bdd (φ : C_c(E, ℝ)) : ∃ Λ, 0 ≤ Λ ∧ ∀ x, |J.lt φ x| ≤ Λ := by
  obtain ⟨Λ, hΛ⟩ := (J.lt_continuous φ).bounded_above_of_compact_support
    (φ.hasCompactSupport.mul_right)
  exact ⟨max Λ 0, le_max_right _ _, fun x => by
    have := hΛ x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩

lemma lt_zero_of_not {φ : C_c(E, ℝ)} {x : E} (hx : x ∉ tsupport φ) : J.lt φ x = 0 := by
  unfold lt; rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

/-- the fixed point map -/
noncomputable def Φfun (α : ℝ) (φ : C_c(E, ℝ)) (g f : C₀(E, ℝ)) (x : E) : ℝ :=
  (g x + J.lt φ x * Kf J.μ f x) / (α + J.lt φ x)

lemma Φfun_continuous {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g f : C₀(E, ℝ)) : Continuous (J.Φfun α φ g f) := by
  refine Continuous.div (g.continuous.add ((J.lt_continuous φ).mul (K_continuous J.hweak f.toBCF)))
    (continuous_const.add (J.lt_continuous φ)) fun x => ?_
  have := J.lt_nonneg hφ x; linarith

lemma Φfun_tendsto {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g f : C₀(E, ℝ)) : Tendsto (J.Φfun α φ g f) (cocompact E) (𝓝 0) := by
  have h1 : ∀ᶠ x in cocompact E, J.Φfun α φ g f x = g x / α := by
    filter_upwards [φ.hasCompactSupport.compl_mem_cocompact] with x hx
    unfold Φfun; rw [J.lt_zero_of_not hx]; simp
  rw [tendsto_congr' h1]
  simpa using (ZeroAtInftyContinuousMapClass.zero_at_infty g).div_const α

/-- the fixed point map on `C₀` -/
noncomputable def Φ {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g : C₀(E, ℝ)) (f : C₀(E, ℝ)) : C₀(E, ℝ) :=
  ⟨⟨J.Φfun α φ g f, J.Φfun_continuous hα hφ g f⟩, J.Φfun_tendsto hα hφ g f⟩

lemma Φ_apply {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g f : C₀(E, ℝ)) (x : E) : J.Φ hα hφ g f x = J.Φfun α φ g f x := rfl


lemma ratio_le {α t Λ : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (htΛ : t ≤ Λ) : t / (α + t) ≤ Λ / (α + Λ) := by
  have hΛ : 0 ≤ Λ := ht.trans htΛ
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma Φ_lip {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) {Λ : ℝ}
    (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x, |J.lt φ x| ≤ Λ) (g f1 f2 : C₀(E, ℝ)) :
    ‖J.Φ hα hφ g f1 - J.Φ hα hφ g f2‖ ≤ Λ / (α + Λ) * ‖f1 - f2‖ := by
  refine c0nle _ (by positivity) fun x => ?_
  rw [ZeroAtInftyContinuousMap.sub_apply, Φ_apply, Φ_apply, Real.norm_eq_abs]
  have hl := J.lt_nonneg hφ x
  have hd : 0 < α + J.lt φ x := by linarith
  have e : J.Φfun α φ g f1 x - J.Φfun α φ g f2 x =
      J.lt φ x / (α + J.lt φ x) * (Kf J.μ f1 x - Kf J.μ f2 x) := by
    unfold Φfun; field_simp; ring
  rw [e, abs_mul, abs_of_nonneg (div_nonneg hl hd.le)]
  have hr := ratio_le hα hl ((le_abs_self _).trans (hΛ x))
  exact mul_le_mul hr (J.Kf_lip f1 f2 x) (abs_nonneg _) (by positivity)

lemma Φ_contracting {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g : C₀(E, ℝ)) : ∃ K : ℝ≥0, ContractingWith K (J.Φ hα hφ g) := by
  obtain ⟨Λ, hΛ0, hΛ⟩ := J.lt_bdd φ
  refine ⟨⟨Λ / (α + Λ), by positivity⟩, ?_, ?_⟩
  · show Λ / (α + Λ) < 1
    rw [div_lt_one (by linarith)]; linarith
  · refine LipschitzWith.of_dist_le_mul fun f1 f2 => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact J.Φ_lip hα hφ hΛ0 hΛ g f1 f2

/-- the truncated resolvent -/
noncomputable def res {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g : C₀(E, ℝ)) : C₀(E, ℝ) :=
  ContractingWith.fixedPoint (J.Φ hα hφ g) (Classical.choose_spec (J.Φ_contracting hα hφ g))

lemma res_fixed {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g : C₀(E, ℝ)) : J.Φ hα hφ g (J.res hα hφ g) = J.res hα hφ g :=
  ContractingWith.fixedPoint_isFixedPt (Classical.choose_spec (J.Φ_contracting hα hφ g))

lemma res_eq {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g : C₀(E, ℝ)) (x : E) :
    (α + J.lt φ x) * J.res hα hφ g x = g x + J.lt φ x * Kf J.μ (J.res hα hφ g) x := by
  have h := congrArg (fun f : C₀(E, ℝ) => f x) (J.res_fixed hα hφ g)
  simp only [Φ_apply, Φfun] at h
  have hd : 0 < α + J.lt φ x := by have := J.lt_nonneg hφ x; linarith
  rw [← h]; field_simp


lemma res_zero {α : ℝ} (hα : 0 < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g : C₀(E, ℝ)) {x : E} (hg : g x = 0) (hx : x ∉ tsupport φ) : J.res hα hφ g x = 0 := by
  have h := J.res_eq hα hφ g x
  rw [J.lt_zero_of_not hx, hg] at h
  simp at h
  rcases h with h | h
  · linarith
  · exact h

lemma Kf_sub (f1 f2 : C₀(E, ℝ)) (x : E) : Kf J.μ (⇑(f1 - f2)) x = Kf J.μ f1 x - Kf J.μ f2 x := by
  unfold Kf
  rw [← integral_sub (integrable_of_c0 J.μ f1 x) (integrable_of_c0 J.μ f2 x)]; rfl

lemma Kf_add (f1 f2 : C₀(E, ℝ)) (x : E) : Kf J.μ (⇑(f1 + f2)) x = Kf J.μ f1 x + Kf J.μ f2 x := by
  unfold Kf
  rw [← integral_add (integrable_of_c0 J.μ f1 x) (integrable_of_c0 J.μ f2 x)]; rfl

lemma Kf_smul (c : ℝ) (f : C₀(E, ℝ)) (x : E) : Kf J.μ (⇑(c • f)) x = c * Kf J.μ f x := by
  unfold Kf
  rw [← integral_const_mul]; rfl

/-- the nonnegative version of `C₂` -/
noncomputable def C₂' : ℝ := max J.C₂ 0

lemma W2' {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (x : E) :
    J.lt φ x * (Kf J.μ J.hC x - J.hC x) ≤ J.C₂' * J.hC x := by
  have h := J.W2 x
  have hh := J.hC_pos x
  have hc : J.C₂ * J.hC x ≤ J.C₂' * J.hC x := mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le
  have h0 : 0 ≤ J.C₂' * J.hC x := mul_nonneg (le_max_right _ _) hh.le
  unfold lt
  rcases le_or_gt 0 (Kf J.μ J.hC x - J.hC x) with hk | hk
  · have := mul_le_mul_of_nonneg_right (hφ x).2 (mul_nonneg (J.hrate x) hk)
    nlinarith
  · have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hφ x).1 (J.hrate x)) hk.le
    linarith

/-- the weighted bound on truncated resolvents -/
lemma res_bound {α : ℝ} (hα : J.C₂' < α) {φ : C_c(E, ℝ)} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (g : C₀(E, ℝ)) {c : ℝ} (hg : ∀ x, |g x| ≤ c * (α - J.C₂') * J.hC x) (x : E) :
    |J.res (lt_of_le_of_lt (le_max_right _ _) hα) hφ g x| ≤ c * J.hC x := by
  have hα0 : 0 < α := lt_of_le_of_lt (le_max_right _ _) hα
  set f := J.res hα0 hφ g
  rw [abs_le]; constructor
  · -- lower bound: `c h + f ≥ 0`
    set z := c • J.hC + f
    by_contra hneg
    push Not at hneg
    have hz1 : z x < 0 := by
      simp only [z, ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply,
        smul_eq_mul]; linarith
    obtain ⟨x0, hx0⟩ := exists_min_of_neg z hz1
    have hzx0 : z x0 < 0 := lt_of_le_of_lt (hx0 x) hz1
    have hK := J.Kf_ge_min hx0 x0
    have he := J.res_eq hα0 hφ g x0
    have hKz : Kf J.μ z x0 = c * Kf J.μ J.hC x0 + Kf J.μ f x0 := by
      simp only [z]; rw [J.Kf_add, J.Kf_smul]
    have hzv : z x0 = c * J.hC x0 + f x0 := by
      simp only [z, ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
    have hW := J.W2' hφ x0
    have hl := J.lt_nonneg hφ x0
    have hgx := (abs_le.1 (hg x0)).1
    have hc0 : 0 ≤ c := by
      have := (abs_nonneg _).trans (hg x0)
      have hh := J.hC_pos x0
      have : 0 ≤ c * ((α - J.C₂') * J.hC x0) := by linarith [mul_assoc c (α - J.C₂') (J.hC x0)]
      exact nonneg_of_mul_nonneg_left this (mul_pos (by linarith) hh) |> fun h => by
        rcases (mul_nonneg_iff.1 this) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · nlinarith [mul_pos (show (0:ℝ) < α - J.C₂' by linarith) hh]
    -- (α + lt) z = c α h - c lt (Kh - h) + g + lt K z
    have key : (α + J.lt φ x0) * z x0 =
        c * α * J.hC x0 - c * (J.lt φ x0 * (Kf J.μ J.hC x0 - J.hC x0)) + g x0 +
          J.lt φ x0 * Kf J.μ z x0 := by
      rw [hzv, hKz]; linear_combination he
    have h1 : c * (J.lt φ x0 * (Kf J.μ J.hC x0 - J.hC x0)) ≤ c * (J.C₂' * J.hC x0) :=
      mul_le_mul_of_nonneg_left hW hc0
    have h2 : J.lt φ x0 * z x0 ≤ J.lt φ x0 * Kf J.μ z x0 := mul_le_mul_of_nonneg_left hK hl
    nlinarith
  · -- upper bound: `c h - f ≥ 0`
    set z := c • J.hC - f
    by_contra hneg
    push Not at hneg
    have hz1 : z x < 0 := by
      simp only [z, ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
        smul_eq_mul]; linarith
    obtain ⟨x0, hx0⟩ := exists_min_of_neg z hz1
    have hzx0 : z x0 < 0 := lt_of_le_of_lt (hx0 x) hz1
    have hK := J.Kf_ge_min hx0 x0
    have he := J.res_eq hα0 hφ g x0
    have hKz : Kf J.μ z x0 = c * Kf J.μ J.hC x0 - Kf J.μ f x0 := by
      simp only [z]; rw [J.Kf_sub, J.Kf_smul]
    have hzv : z x0 = c * J.hC x0 - f x0 := by
      simp only [z, ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
    have hW := J.W2' hφ x0
    have hl := J.lt_nonneg hφ x0
    have hgx := (abs_le.1 (hg x0)).2
    have hc0 : 0 ≤ c := by
      have hh := J.hC_pos x0
      have := (abs_nonneg _).trans (hg x0)
      by_contra hc; push Not at hc
      nlinarith [mul_pos (show (0:ℝ) < α - J.C₂' by linarith) hh]
    have key : (α + J.lt φ x0) * z x0 =
        c * α * J.hC x0 - c * (J.lt φ x0 * (Kf J.μ J.hC x0 - J.hC x0)) - g x0 +
          J.lt φ x0 * Kf J.μ z x0 := by
      rw [hzv, hKz]; linear_combination -he
    have h1 : c * (J.lt φ x0 * (Kf J.μ J.hC x0 - J.hC x0)) ≤ c * (J.C₂' * J.hC x0) :=
      mul_le_mul_of_nonneg_left hW hc0
    have h2 : J.lt φ x0 * z x0 ≤ J.lt φ x0 * Kf J.μ z x0 := mul_le_mul_of_nonneg_left hK hl
    nlinarith

end JData

end JumpFeller

end ModTrunc

section ModRange
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction NNReal CompactlySupported

namespace JumpFeller

variable {E : Type*} [MetricSpace E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

namespace JData

variable (J : JData E)

lemma isCompact_eta_le (n : ℝ) (hn : 0 < n) : IsCompact {x | J.η x ≤ n} := by
  have hc : IsClosed {x | J.η x ≤ n} := isClosed_le J.η.continuous continuous_const
  have hev : {x | (J.η x)⁻¹ < n⁻¹} ∈ cocompact E :=
    J.hηvanish.eventually (gt_mem_nhds (inv_pos.2 hn))
  obtain ⟨t, htc, hts⟩ := mem_cocompact.1 hev
  refine htc.of_isClosed_subset hc fun x hx => ?_
  by_contra hxt
  have := hts hxt
  simp only [Set.mem_ofPred_eq] at this hx
  have hη := J.hη x
  have : n < J.η x := by
    rwa [inv_lt_inv₀ hη hn] at this
  linarith

/-- jump operator of a compactly supported `C₀` function is `C₀` -/
lemma jump_c0_of_cc (f : C₀(E, ℝ)) (hf : HasCompactSupport (f : E → ℝ)) :
    ∃ g : C₀(E, ℝ), ∀ x, g x = EthierKurtz.jumpOperator J.rate J.μ f x := by
  have hcont : Continuous fun x => J.rate x * (Kf J.μ f x - f x) :=
    J.rate.continuous.mul ((K_continuous J.hweak f.toBCF).sub f.continuous)
  have htend : Tendsto (fun x => J.rate x * (Kf J.μ f x - f x)) (cocompact E) (𝓝 0) := by
    have h33 := J.h33 _ hf
    have hb : ∀ x, x ∉ tsupport f → |J.rate x * (Kf J.μ f x - f x)| ≤
        ‖f‖ * (J.rate x * ((J.μ x : Measure E) (tsupport f)).toReal) := by
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx, sub_zero, abs_mul, abs_of_nonneg (J.hrate x)]
      have : |Kf J.μ f x| ≤ ‖f‖ * ((J.μ x : Measure E) (tsupport f)).toReal := by
        unfold Kf
        have hle : ∀ y, |f y| ≤ (tsupport f).indicator (fun _ => ‖f‖) y := fun y => by
          by_cases hy : y ∈ tsupport f
          · rw [Set.indicator_of_mem hy, ← Real.norm_eq_abs]; exact c0b f y
          · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, abs_zero]
        rw [← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono (g := (tsupport f).indicator (fun _ => ‖f‖))
          (integrable_of_c0 J.μ f x).norm ?_ (fun y => ?_)).trans (le_of_eq ?_)
        · exact (integrable_const ‖f‖).indicator (isClosed_tsupport f).measurableSet
        · rw [Real.norm_eq_abs]; exact hle y
        · rw [integral_indicator (isClosed_tsupport f).measurableSet, setIntegral_const]
          simp [Measure.real, mul_comm]
      nlinarith [J.hrate x]
    have h1 := h33.const_mul ‖f‖
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [hf.compl_mem_cocompact] with x hx
    rw [Real.norm_eq_abs]; exact hb x hx
  refine ⟨⟨⟨_, hcont⟩, htend⟩, fun x => ?_⟩
  show J.rate x * (Kf J.μ f x - f x) = _
  rw [jumpOp_eq]


abbrev G := EthierKurtz.weightedJumpGraph J.rate J.γ J.μ

lemma G_add {p q : C₀(E, ℝ) × C₀(E, ℝ)} (hp : p ∈ J.G) (hq : q ∈ J.G) : p + q ∈ J.G := by
  obtain ⟨⟨hp1, hp1e⟩, hp2⟩ := hp
  obtain ⟨⟨hq1, hq1e⟩, hq2⟩ := hq
  refine ⟨⟨hp1 + hq1, fun x => ?_⟩, fun x => ?_⟩
  · simp [hp1e, hq1e, mul_add]
  · rw [Prod.snd_add, ZeroAtInftyContinuousMap.add_apply, hp2, hq2, Prod.fst_add, jumpOp_eq, jumpOp_eq,
      jumpOp_eq, J.Kf_add]
    simp only [ZeroAtInftyContinuousMap.add_apply]; ring

lemma G_smul (c : ℝ) {p : C₀(E, ℝ) × C₀(E, ℝ)} (hp : p ∈ J.G) : c • p ∈ J.G := by
  obtain ⟨⟨hp1, hp1e⟩, hp2⟩ := hp
  refine ⟨⟨c • hp1, fun x => ?_⟩, fun x => ?_⟩
  · simp [hp1e]; ring
  · show (c • p.2) x = EthierKurtz.jumpOperator J.rate J.μ (⇑(c • p.1)) x
    rw [ZeroAtInftyContinuousMap.smul_apply, hp2, jumpOp_eq, jumpOp_eq, J.Kf_smul]
    simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]; ring

lemma G_zero : (0 : C₀(E, ℝ) × C₀(E, ℝ)) ∈ J.G :=
  ⟨⟨0, fun x => by simp⟩, fun x => by simp [EthierKurtz.jumpOperator]⟩

/-- the graph as a submodule -/
def Gsub : Submodule ℝ (C₀(E, ℝ) × C₀(E, ℝ)) where
  carrier := J.G
  add_mem' := J.G_add
  zero_mem' := J.G_zero
  smul_mem' := fun c _ hp => J.G_smul c hp

/-- the nonnegative version of `C₃` -/
noncomputable def C₃' : ℝ := max J.C₃ 0

/-- the resolvent parameter -/
noncomputable def α : ℝ := max J.C₂' J.C₃' + 1

lemma α_pos : 0 < J.α := by
  unfold α C₂'; have := le_max_right J.C₂ 0; have := le_max_left (max J.C₂ 0) J.C₃'; linarith

/-- the range set -/
noncomputable def Rsub : Submodule ℝ C₀(E, ℝ) :=
  (J.Gsub).map (J.α • LinearMap.fst ℝ C₀(E, ℝ) C₀(E, ℝ) - LinearMap.snd ℝ C₀(E, ℝ) C₀(E, ℝ))

lemma mem_Rsub {v : C₀(E, ℝ)} : v ∈ J.Rsub ↔ ∃ p ∈ J.G, J.α • p.1 - p.2 = v := by
  simp [Rsub, Gsub]


lemma α_gt : J.C₂' < J.α := by unfold α; have := le_max_left J.C₂' J.C₃'; linarith

lemma α_gt3 : J.C₃' < J.α := by unfold α; have := le_max_right J.C₂' J.C₃'; linarith

/-- the cutoffs adapted to `η` -/
lemma exists_phi (n : ℕ) : ∃ φ : C_c(E, ℝ), (∀ x, J.η x ≤ (n : ℝ) + 1 → φ x = 1) ∧
    ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := by
  obtain ⟨φ, h1, h01⟩ := exists_cc_one (J.isCompact_eta_le ((n : ℝ) + 1) (by positivity))
  exact ⟨φ, fun x hx => h1 x hx, h01⟩

noncomputable def phi (n : ℕ) : C_c(E, ℝ) := Classical.choose (J.exists_phi n)
lemma phi_one (n : ℕ) (x : E) (hx : J.η x ≤ (n : ℝ) + 1) : J.phi n x = 1 :=
  (Classical.choose_spec (J.exists_phi n)).1 x hx
lemma phi_01 (n : ℕ) : ∀ x, 0 ≤ J.phi n x ∧ J.phi n x ≤ 1 :=
  (Classical.choose_spec (J.exists_phi n)).2

lemma C₂'_nonneg : 0 ≤ J.C₂' := le_max_right _ _

/-- every compactly supported `C₀` function lies in the closure of the range -/
lemma cc_mem_closure [Nonempty E] (g : C₀(E, ℝ)) (hg : HasCompactSupport (g : E → ℝ)) :
    g ∈ closure (J.Rsub : Set C₀(E, ℝ)) := by
  have hα0 := J.α_pos
  -- the weight bound
  obtain ⟨M, hM⟩ := hg.isCompact.exists_bound_of_continuousOn J.γ.continuous.continuousOn
  set M' := max M 1
  have hM' : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set c := ‖g‖ * M' / (J.α - J.C₂')
  have hαc : 0 < J.α - J.C₂' := by have := J.α_gt; linarith
  have hc0 : 0 ≤ c := by positivity
  have hgc : ∀ x, |g x| ≤ c * (J.α - J.C₂') * J.hC x := by
    intro x
    have hcα : c * (J.α - J.C₂') = ‖g‖ * M' := by simp only [c]; field_simp
    rw [hcα]
    by_cases hx : x ∈ tsupport g
    · have hγx : J.γ x ≤ M' := by
        have := hM x hx; rw [Real.norm_eq_abs] at this
        exact (le_abs_self _).trans (this.trans (le_max_left _ _))
      have hh : 1 ≤ M' * J.hC x := by
        rw [hC_apply, ← div_eq_mul_inv, le_div_iff₀ (J.hγ x)]; linarith
      have := c0b g x
      rw [Real.norm_eq_abs] at this
      nlinarith [norm_nonneg g]
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      have := J.hC_pos x; positivity
  -- the approximating sequence
  set f : ℕ → C₀(E, ℝ) := fun n => J.res hα0 (J.phi_01 n) g
  have hres_eq : ∀ n, f n = J.res (lt_of_le_of_lt (le_max_right _ _) J.α_gt) (J.phi_01 n) g :=
    fun n => rfl
  have hfb : ∀ n x, |f n x| ≤ c * J.hC x := fun n x => by
    rw [hres_eq]; exact J.res_bound J.α_gt (J.phi_01 n) g hgc x
  have hfc : ∀ n, HasCompactSupport (f n : E → ℝ) := by
    intro n
    have hK := hg.isCompact.union (J.phi n).hasCompactSupport.isCompact
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_
      ((isClosed_tsupport _).union (isClosed_tsupport _)))
    intro x hx
    by_contra hx'
    simp only [Set.mem_union, not_or] at hx'
    exact hx (J.res_zero hα0 (J.phi_01 n) g (image_eq_zero_of_notMem_tsupport hx'.1) hx'.2)
  choose A hA using fun n => J.jump_c0_of_cc (f n) (hfc n)
  have hG : ∀ n, (f n, A n) ∈ J.G := by
    intro n
    refine ⟨⟨⟨⟨fun x => J.γ x * f n x, J.γ.continuous.mul (f n).continuous⟩,
      ((hfc n).mul_left).is_zero_at_infty⟩, fun x => rfl⟩, fun x => hA n x⟩
  set v : ℕ → C₀(E, ℝ) := fun n => J.α • f n - A n
  have hvR : ∀ n, v n ∈ J.Rsub := fun n => J.mem_Rsub.2 ⟨_, hG n, rfl⟩
  -- the error identity
  have herr : ∀ n x, v n x - g x = (J.phi n x - 1) * J.rate x * (Kf J.μ (f n) x - f n x) := by
    intro n x
    have he := J.res_eq hα0 (J.phi_01 n) g x
    simp only [v, ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
      smul_eq_mul, hA n x, jumpOp_eq]
    unfold lt at he
    linear_combination he
  -- uniform bound
  set B := c * (J.C₂' * ‖J.hC‖ + 2 * max J.C₁ 0)
  have hvb : ∀ n x, |v n x| ≤ ‖g‖ + B := by
    intro n x
    have hK : |Kf J.μ (f n) x| ≤ c * Kf J.μ J.hC x := by
      unfold Kf
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (integrable_of_c0 J.μ _ x).norm
        ((integrable_of_c0 J.μ J.hC x).const_mul c) fun y => ?_)
      rw [Real.norm_eq_abs]; exact hfb n y
    have hW := J.W2 x
    have hW1 := J.W1 x
    have hh := J.hC_pos x
    have hhn : J.hC x ≤ ‖J.hC‖ := by have := c0b J.hC x; rwa [Real.norm_eq_abs, abs_of_pos hh] at this
    have hr := J.hrate x
    have hφ := J.phi_01 n x
    have hC₂ : J.C₂ * J.hC x ≤ J.C₂' * ‖J.hC‖ :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le).trans
        (mul_le_mul_of_nonneg_left hhn J.C₂'_nonneg)
    have hrK : J.rate x * (Kf J.μ J.hC x + J.hC x) ≤ J.C₂' * ‖J.hC‖ + 2 * max J.C₁ 0 := by
      nlinarith [le_max_left J.C₁ 0]
    have e2 : |v n x - g x| ≤ B := by
      rw [herr]
      rw [abs_mul, abs_mul, abs_of_nonneg hr]
      have h1 : |J.phi n x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hφ.1, hφ.2]
      have h2 : |Kf J.μ (f n) x - f n x| ≤ c * (Kf J.μ J.hC x + J.hC x) := by
        refine (abs_sub _ _).trans ?_
        have := hfb n x; nlinarith
      calc |J.phi n x - 1| * J.rate x * |Kf J.μ (f n) x - f n x| ≤ 1 * J.rate x * (c * (Kf J.μ J.hC x + J.hC x)) := by
            gcongr
        _ = c * (J.rate x * (Kf J.μ J.hC x + J.hC x)) := by ring
        _ ≤ B := mul_le_mul_of_nonneg_left hrK hc0
    have hgn := c0b g x
    rw [Real.norm_eq_abs] at hgn
    calc |v n x| = |(v n x - g x) + g x| := by ring_nf
      _ ≤ |v n x - g x| + |g x| := abs_add_le _ _
      _ ≤ _ := by linarith
  -- pointwise convergence
  have hvp : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (g x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (J.η x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : J.phi n x = 1 := J.phi_one n x (by
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    have h2 := herr n x
    rw [h1, sub_self, zero_mul, zero_mul] at h2
    linarith
  -- Hahn-Banach
  by_contra hnot
  set S := (J.Rsub).topologicalClosure
  have hS : (S : Set C₀(E, ℝ)) = closure (J.Rsub : Set C₀(E, ℝ)) := rfl
  obtain ⟨ℓ, u, hℓS, hℓg⟩ := geometric_hahn_banach_closed_point (S.convex) (by rw [hS]; exact isClosed_closure)
    (by rw [hS]; exact hnot)
  have hℓ0 : ∀ w ∈ J.Rsub, ℓ w = 0 := by
    intro w hw
    have hwS : ∀ t : ℝ, t • w ∈ S := fun t =>
      (J.Rsub).le_topologicalClosure ((J.Rsub).smul_mem t hw)
    by_contra hne
    have h1 := hℓS _ (hwS ((u + 1) / ℓ w))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    linarith
  have hu : 0 < u := by
    have := hℓS 0 (S.zero_mem); simpa using this
  have hlim := bp_cont ℓ v g hvb hvp
  have hz : (fun n => ℓ (v n)) = fun _ => 0 := funext fun n => hℓ0 _ (hvR n)
  rw [hz] at hlim
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  linarith


/-- density of the range of `α - A` on the graph -/
theorem range_dense [Nonempty E] (v : C₀(E, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p ∈ J.G, ‖(J.α • p.1 - p.2) - v‖ < δ := by
  obtain ⟨w, hw⟩ := exists_cc_close v (ε := δ / 3) (by positivity)
  have hwc : HasCompactSupport (toC0 w : E → ℝ) := w.hasCompactSupport
  have hmem := J.cc_mem_closure (toC0 w) hwc
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨r, hr, hrd⟩ := hmem (δ / 3) (by positivity)
  obtain ⟨p, hp, hpr⟩ := J.mem_Rsub.1 hr
  refine ⟨p, hp, ?_⟩
  rw [hpr]
  have h1 : ‖v - toC0 w‖ ≤ δ / 3 := c0nle _ (by positivity) fun x => by
    rw [ZeroAtInftyContinuousMap.sub_apply, toC0_apply, Real.norm_eq_abs]; exact hw x
  rw [dist_eq_norm] at hrd
  calc ‖r - v‖ = ‖(r - toC0 w) + (toC0 w - v)‖ := by congr 1; abel
    _ ≤ ‖r - toC0 w‖ + ‖toC0 w - v‖ := norm_add_le _ _
    _ < δ := by rw [norm_sub_rev (toC0 w) v, norm_sub_rev r]; linarith

end JData

end JumpFeller

end ModRange

section ModPos
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace EK376

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : ℝ → E →L[ℝ] E}

theorem T_norm_le (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T)
    {t : ℝ} (ht : 0 ≤ t) (x : E) : ‖T t x‖ ≤ ‖x‖ :=
  (T t).le_opNorm x |>.trans (by
    have := hT.2.2.1 t ht
    nlinarith [norm_nonneg x])

theorem T_comm (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) : T s (T t x) = T t (T s x) := by
  have h1 := hT.2.1 s t hs ht
  have h2 := hT.2.1 t s ht hs
  rw [add_comm] at h2
  have := h1.symm.trans h2
  exact congrArg (fun L => L x) this

theorem T_shift (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (x : E) : T a (T (b - a) x) = T b x := by
  have := hT.2.1 a (b - a) ha (by linarith)
  rw [show a + (b - a) = b by ring] at this
  rw [this, ContinuousLinearMap.comp_apply]

theorem T_cont (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) (x : E) :
    ContinuousOn (fun s => T s x) (Ici 0) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hT.2.2.2 x) ε hε
  refine ⟨δ, hδ, fun {s'} hs' hd => ?_⟩
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → b - a < δ → ‖T b x - T a x‖ < ε := by
    intro a b ha hab hba
    have h1 : T b x - T a x = T a (T (b - a) x - x) := by
      rw [map_sub, T_shift hT ha hab.le]
    rw [h1]
    refine lt_of_le_of_lt (T_norm_le hT ha _) ?_
    have := hδ' (show (0:ℝ) < b - a by linarith)
      (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; exact hba)
    rwa [dist_eq_norm] at this
  have hs0 : (0:ℝ) ≤ s := hs
  have hs0' : (0:ℝ) ≤ s' := hs'
  rw [Real.dist_eq] at hd
  rw [dist_eq_norm]
  rcases lt_trichotomy s s' with h | h | h
  · exact key s s' hs0 h (by rw [abs_lt] at hd; linarith)
  · subst h; simpa using hε
  · rw [norm_sub_rev]; exact key s' s hs0' h (by rw [abs_lt] at hd; linarith)

/-- The generator relation. -/
def Gen (T : ℝ → E →L[ℝ] E) (f g : E) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (T t f - f)) (𝓝[>] (0 : ℝ)) (𝓝 g)

theorem Gen_sub {f g f' g' : E} (h : Gen T f g) (h' : Gen T f' g') :
    Gen T (f - f') (g - g') := by
  unfold Gen at *
  refine (h.sub h').congr (fun t => ?_)
  rw [map_sub, ← smul_sub]
  congr 1
  abel

theorem Gen_smul (c : ℝ) {f g : E} (h : Gen T f g) : Gen T (c • f) (c • g) := by
  unfold Gen at *
  refine (h.const_smul c).congr (fun t => ?_)
  rw [map_smul, ← smul_sub, smul_comm]

theorem T_hasDerivWithinAt (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T)
    {z w : E} (hz : Gen T z w) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r => T r z) (T s w) (Ici s) s := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici,
    hasDerivWithinAt_iff_tendsto_slope' (show s ∉ Ioi s from lt_irrefl s)]
  have h1 : Tendsto (fun y : ℝ => y - s) (𝓝[>] s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun y : ℝ => y - s) (𝓝 s) (𝓝 (s - s)) :=
        ((continuous_id.sub continuous_const).tendsto s)
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact sub_pos.2 (mem_Ioi.1 hy)
  have h2 := ((T s).continuous.tendsto w).comp (hz.comp h1)
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : s < y := hy
  simp only [Function.comp_apply]
  rw [slope_def_module, map_smul, map_sub, T_shift hT hs hy'.le]

end Basic

section Res

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ → E →L[ℝ] E}

noncomputable def G (T : ℝ → E →L[ℝ] E) (lam : ℝ) (x : E) (s : ℝ) : E :=
  Real.exp (-lam * s) • T (max s 0) x

theorem G_cont (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) (lam : ℝ) (x : E) :
    Continuous (G T lam x) := by
  unfold G
  refine (Real.continuous_exp.comp (by fun_prop)).smul ?_
  exact (T_cont hT x).comp_continuous (continuous_id.max continuous_const)
    (fun s => Set.mem_Ici.2 (le_max_right s 0))

theorem G_norm (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) (lam : ℝ) (x : E)
    {s : ℝ} (hs : 0 ≤ s) : ‖G T lam x s‖ ≤ Real.exp (-lam * s) * ‖x‖ := by
  unfold G
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, max_eq_left hs]
  exact mul_le_mul_of_nonneg_left (T_norm_le hT hs x) (Real.exp_pos _).le

theorem G_int (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) (x : E) : IntegrableOn (G T lam x) (Ioi 0) := by
  refine Integrable.mono' (g := fun s => Real.exp (-lam * s) * ‖x‖)
    ((exp_neg_integrableOn_Ioi 0 hlam).mul_const _) (G_cont hT lam x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact G_norm hT lam x (le_of_lt hs)

theorem G_add (lam : ℝ) (x y : E) : G T lam (x + y) = G T lam x + G T lam y := by
  funext s; simp [G, smul_add]

theorem G_smul (lam : ℝ) (c : ℝ) (x : E) : G T lam (c • x) = c • G T lam x := by
  funext s; simp [G, smul_comm c]

noncomputable def Rint (T : ℝ → E →L[ℝ] E) (lam : ℝ) (x : E) : E :=
  ∫ s in Ioi (0:ℝ), G T lam x s

theorem Rint_norm (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) (x : E) : lam * ‖Rint T lam x‖ ≤ ‖x‖ := by
  unfold Rint
  have h1 : ‖∫ s in Ioi (0:ℝ), G T lam x s‖ ≤ ∫ s in Ioi (0:ℝ), Real.exp (-lam * s) * ‖x‖ := by
    refine norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hlam).mul_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact G_norm hT lam x (le_of_lt hs)
  have h2 : ∫ s in Ioi (0:ℝ), Real.exp (-lam * s) * ‖x‖ = ‖x‖ / lam := by
    rw [integral_mul_const, integral_exp_mul_Ioi (by linarith : -lam < 0)]
    simp only [mul_zero, Real.exp_zero]
    rw [neg_div_neg_eq]
    ring
  rw [h2] at h1
  calc lam * _ ≤ lam * (‖x‖ / lam) := mul_le_mul_of_nonneg_left h1 hlam.le
    _ = ‖x‖ := by field_simp

noncomputable def J (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => lam • Rint T lam x
      map_add' := fun x y => by
        show lam • Rint T lam (x + y) = lam • Rint T lam x + lam • Rint T lam y
        rw [← smul_add]
        congr 1
        unfold Rint
        rw [G_add]
        exact integral_add (G_int hT hlam x) (G_int hT hlam y)
      map_smul' := fun c x => by
        show lam • Rint T lam (c • x) = c • (lam • Rint T lam x)
        unfold Rint
        rw [G_smul, smul_comm c lam]
        congr 1
        exact integral_smul c (G T lam x) }
    1 (fun x => by
      show ‖lam • Rint T lam x‖ ≤ 1 * ‖x‖
      rw [norm_smul, Real.norm_of_nonneg hlam.le, one_mul]
      exact Rint_norm hT hlam x)

theorem J_apply (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) (x : E) : J hT hlam x = lam • Rint T lam x := rfl

theorem J_norm (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) : ‖J hT hlam‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

theorem J_comm (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) {r : ℝ} (hr : 0 ≤ r) (x : E) : T r (J hT hlam x) = J hT hlam (T r x) := by
  rw [J_apply, J_apply, map_smul]
  congr 1
  unfold Rint
  rw [← ContinuousLinearMap.integral_comp_comm _ (G_int hT hlam x)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  simp only [G, map_smul]
  rw [T_comm hT hr (le_max_right _ _)]

theorem T_Rint_shift (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) (x : E) {r : ℝ} (hr : 0 ≤ r) :
    T r (Rint T lam x) = Real.exp (lam * r) • ∫ s in Ioi r, G T lam x s := by
  unfold Rint
  rw [← ContinuousLinearMap.integral_comp_comm _ (G_int hT hlam x)]
  have : ∀ s ∈ Ioi (0:ℝ), T r (G T lam x s) = Real.exp (lam * r) • G T lam x (s + r) := by
    intro s hs
    have hs0 : (0:ℝ) < s := hs
    simp only [G, map_smul, smul_smul]
    rw [max_eq_left hs0.le, max_eq_left (by linarith : (0:ℝ) ≤ s + r)]
    rw [show T r (T s x) = T (s + r) x from by
      rw [T_comm hT hr hs0.le, ← ContinuousLinearMap.comp_apply, ← hT.2.1 s r hs0.le hr]]
    congr 1
    rw [← Real.exp_add]; congr 1; ring
  rw [setIntegral_congr_fun measurableSet_Ioi this, integral_smul]
  congr 1
  have := (measurePreserving_add_right volume r).setIntegral_preimage_emb
    (measurableEmbedding_addRight r) (G T lam x) (Ioi r)
  rw [preimage_add_const_Ioi, sub_self] at this
  exact this

theorem gen_J (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) {lam : ℝ}
    (hlam : 0 < lam) (x : E) :
    Gen T (J hT hlam x) (lam • (J hT hlam x - x)) := by
  set I := Rint T lam x with hI
  have hGc := G_cont hT lam x
  have hG0 : G T lam x 0 = x := by simp [G, hT.1]
  have hΦ : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, G T lam x s) x 0 := by
    have := (hGc.integral_hasStrictDerivAt 0 0).hasDerivAt
    rwa [hG0] at this
  have hΦs := hΦ.tendsto_slope_zero_right
  simp only [zero_add, intervalIntegral.integral_same, sub_zero] at hΦs
  have hE : HasDerivAt (fun r : ℝ => Real.exp (lam * r)) lam 0 := by
    have := ((hasDerivAt_id (0:ℝ)).const_mul lam).exp
    simpa using this
  have hEs := hE.tendsto_slope_zero_right
  simp only [zero_add, mul_zero, Real.exp_zero, smul_eq_mul] at hEs
  have hEc : Tendsto (fun r : ℝ => Real.exp (lam * r)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have : Tendsto (fun r : ℝ => Real.exp (lam * r)) (𝓝 (0:ℝ)) (𝓝 (Real.exp (lam * 0))) :=
      (by fun_prop : Continuous fun r : ℝ => Real.exp (lam * r)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r : ℝ => lam • ((r⁻¹ * (Real.exp (lam * r) - 1)) • I -
      Real.exp (lam * r) • (r⁻¹ • ∫ s in (0:ℝ)..r, G T lam x s))) (𝓝[>] (0:ℝ))
      (𝓝 (lam • (lam • I - (1:ℝ) • x))) := by
    refine Tendsto.const_smul (Tendsto.sub ?_ ?_) lam
    · exact hEs.smul_const I
    · exact hEc.smul hΦs
  unfold Gen
  rw [J_apply]
  have htarget : lam • (lam • I - (1:ℝ) • x) = lam • (lam • Rint T lam x - x) := by
    simp [hI]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : (0:ℝ) < r := hr
  have hshift := T_Rint_shift hT hlam x hr'.le
  have hsplit : ∫ s in Ioi r, G T lam x s = I - ∫ s in (0:ℝ)..r, G T lam x s := by
    have := setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (f := G T lam x) ((G_int hT hlam x).mono_set Ioc_subset_Ioi_self)
      ((G_int hT hlam x).mono_set (Ioi_subset_Ioi hr'.le))
    rw [Ioc_union_Ioi_eq_Ioi hr'.le] at this
    rw [intervalIntegral.integral_of_le hr'.le, hI]
    unfold Rint
    rw [this]; abel
  rw [map_smul, hshift, hsplit]
  module

/-- Approximate identity: `J_{n+1} x → x`. -/
theorem J_tendsto (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T) (x : E) :
    Tendsto (fun n : ℕ => J hT (Nat.cast_add_one_pos n) x) atTop (𝓝 x) := by
  have key : ∀ lam : ℝ, ∀ hlam : 0 < lam,
      J hT hlam x = ∫ u in Ioi (0:ℝ), G T lam x (lam⁻¹ * u) := by
    intro lam hlam
    rw [J_apply, Rint, integral_comp_mul_left_Ioi (G T lam x) 0 (inv_pos.2 hlam), mul_zero,
      inv_inv]
  have hlim : Tendsto (fun n : ℕ => ∫ u in Ioi (0:ℝ), G T ((n:ℝ)+1) x (((n:ℝ)+1)⁻¹ * u))
      atTop (𝓝 (∫ u in Ioi (0:ℝ), Real.exp (-u) • x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => Real.exp (-u) * ‖x‖)
      (Eventually.of_forall (fun n => ((G_cont hT _ x).comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable)) ?_ ?_ ?_
    · refine Eventually.of_forall (fun n => ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : (0:ℝ) < u := hu
      have hn : (0:ℝ) < (n:ℝ) + 1 := Nat.cast_add_one_pos n
      have := G_norm hT ((n:ℝ)+1) x (s := ((n:ℝ)+1)⁻¹ * u) (by positivity)
      have he : -((n:ℝ)+1) * (((n:ℝ)+1)⁻¹ * u) = -u := by field_simp
      rw [he] at this
      exact this
    · simpa using (exp_neg_integrableOn_Ioi 0 one_pos).mul_const ‖x‖
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : (0:ℝ) < u := hu
      have hseq : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹ * u) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (fun n => ?_)⟩
        · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const u
          simpa using this
        · show (0:ℝ) < ((n:ℝ)+1)⁻¹ * u
          have hn : (0:ℝ) < (n:ℝ) + 1 := Nat.cast_add_one_pos n
          positivity
      have h2 := (hT.2.2.2 x).comp hseq
      have h3 := (tendsto_const_nhds (x := Real.exp (-u))).smul h2
      refine h3.congr (fun n => ?_)
      have hn : (0:ℝ) < (n:ℝ) + 1 := Nat.cast_add_one_pos n
      simp only [Function.comp_apply, G]
      rw [max_eq_left (by positivity)]
      congr 2
      field_simp
  rw [integral_smul_const, integral_exp_neg_Ioi_zero, one_smul] at hlim
  refine hlim.congr (fun n => (key _ _).symm)

end Res

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (P : E → Prop)

theorem exp_smul_pos (hP0 : P 0) (hPadd : ∀ x y, P x → P y → P (x + y))
    (hPsmul : ∀ {c : ℝ} {x}, 0 ≤ c → P x → P (c • x)) (hPcl : IsClosed {x | P x})
    {K : E →L[ℝ] E} (hK : ∀ y, P y → P (K y))
    {c : ℝ} (hc : 0 ≤ c) {y : E} (hy : P y) : P (NormedSpace.exp (c • K) y) := by
  have hpow : ∀ n : ℕ, ∀ y, P y → P (((c • K) ^ n) y) := by
    intro n
    induction n with
    | zero => intro y hy; exact hy
    | succ n ih =>
      intro y hy
      rw [pow_succ]
      exact ih _ (hPsmul hc (hK y hy))
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (c • K)
  have hs2 := (ContinuousLinearMap.apply ℝ E y).hasSum hs
  refine hPcl.mem_of_tendsto hs2.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  refine Finset.sum_induction _ P hPadd hP0 (fun i _ => ?_)
  exact hPsmul (by positivity) (hpow i y hy)

theorem exp_one_smul (x : ℝ) :
    NormedSpace.exp (x • (1 : E →L[ℝ] E)) = Real.exp x • (1 : E →L[ℝ] E) := by
  have := NormedSpace.algebraMap_exp_comm (𝔸 := E →L[ℝ] E) x
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at this
  rw [← this, Real.exp_eq_exp_ℝ]

theorem exp_B (K : E →L[ℝ] E) (r c : ℝ) :
    NormedSpace.exp (r • (c • (K - 1))) =
      Real.exp (-(r * c)) • NormedSpace.exp ((r * c) • K) := by
  have e : r • (c • (K - 1)) = (r * c) • K + (-(r * c)) • (1 : E →L[ℝ] E) := by
    rw [smul_sub, smul_sub, smul_smul, smul_smul, neg_smul, ← sub_eq_add_neg]
  have hmem : ∀ A : E →L[ℝ] E, A ∈ Metric.eball (0 : E →L[ℝ] E)
      (NormedSpace.expSeries ℝ (E →L[ℝ] E)).radius := by
    intro A
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  rw [e, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    ((Commute.one_right _).smul_right _) (hmem _) (hmem _), exp_one_smul, mul_smul_comm,
    mul_one]

theorem norm_exp_le (K : E →L[ℝ] E) (hK : ‖K‖ ≤ 1) {a : ℝ} (ha : 0 ≤ a) :
    ‖NormedSpace.exp (a • K)‖ ≤ Real.exp a := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (a • K)
  have hr : HasSum (fun n : ℕ => (n.factorial⁻¹ : ℝ) • a ^ n) (Real.exp a) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a
  rw [← hs.tsum_eq]
  refine tsum_of_norm_bounded hr (fun n => ?_)
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  have hnorm : ‖a • K‖ ≤ a := by
    rw [norm_smul, Real.norm_of_nonneg ha]; exact mul_le_of_le_one_right ha hK
  have : ‖(a • K) ^ n‖ ≤ a ^ n := by
    rcases n with _ | n
    · rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.norm_id_le
    · exact (norm_pow_le' _ (Nat.succ_pos n)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem norm_exp_B_le (K : E →L[ℝ] E) (hK : ‖K‖ ≤ 1) {r c : ℝ} (hr : 0 ≤ r) (hc : 0 ≤ c) :
    ‖NormedSpace.exp (r • (c • (K - 1)))‖ ≤ 1 := by
  rw [exp_B, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-(r * c)) * ‖NormedSpace.exp ((r * c) • K)‖
      ≤ Real.exp (-(r * c)) * Real.exp (r * c) :=
        mul_le_mul_of_nonneg_left (norm_exp_le K hK (mul_nonneg hr hc)) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Yosida-type comparison estimate. -/
theorem yosida_est {T : ℝ → E →L[ℝ] E}
    (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T)
    {B : E →L[ℝ] E} (hBc : ∀ s : ℝ, 0 ≤ s → ∀ y, B (T s y) = T s (B y))
    (hBn : ∀ r : ℝ, 0 ≤ r → ‖NormedSpace.exp (r • B)‖ ≤ 1) {z w : E} (hz : Gen T z w)
    {t : ℝ} (ht : 0 ≤ t) : ‖T t z - NormedSpace.exp (t • B) z‖ ≤ ‖w - B z‖ * t := by
  set φ : ℝ → E := fun s => NormedSpace.exp ((t - s) • B) (T s z) with hφdef
  have hexp : ∀ s, HasDerivAt (fun s : ℝ => NormedSpace.exp ((t - s) • B))
      (-(NormedSpace.exp ((t - s) • B) * B)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) B (t - s)
    have h2 : HasDerivAt (fun s : ℝ => t - s) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub t
    have := h1.scomp s h2
    simpa [Function.comp_def] using this
  have hφ : ∀ s ∈ Ico 0 t, HasDerivWithinAt φ
      (NormedSpace.exp ((t - s) • B) (T s (w - B z))) (Ici s) s := by
    intro s hs
    have h1 := (hexp s).hasDerivWithinAt (s := Ici s)
    have h2 := T_hasDerivWithinAt hT hz hs.1
    have := h1.clm_apply h2
    convert this using 1
    rw [ContinuousLinearMap.neg_apply]
    simp only [map_sub, ← hBc s hs.1]
    show _ = -(NormedSpace.exp ((t - s) • B) (B (T s z))) + _
    abel
  have hcont : ContinuousOn φ (Icc 0 t) := by
    have hc1 : Continuous (fun s : ℝ => NormedSpace.exp ((t - s) • B)) :=
      continuous_iff_continuousAt.2 (fun s => (hexp s).continuousAt)
    exact hc1.continuousOn.clm_apply ((T_cont hT z).mono Icc_subset_Ici_self)
  have hbound : ∀ s ∈ Ico 0 t,
      ‖NormedSpace.exp ((t - s) • B) (T s (w - B z))‖ ≤ ‖w - B z‖ := by
    intro s hs
    calc _ ≤ ‖NormedSpace.exp ((t - s) • B)‖ * ‖T s (w - B z)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖w - B z‖ :=
          mul_le_mul (hBn _ (by linarith [hs.2])) (T_norm_le hT hs.1 _) (norm_nonneg _)
            zero_le_one
      _ = _ := one_mul _
  have := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hφ hbound t
    (right_mem_Icc.2 ht)
  simp only [hφdef, sub_self, zero_smul, NormedSpace.exp_zero, sub_zero, hT.1] at this
  exact this

theorem Gen_eq_zero {T : ℝ → E →L[ℝ] E} (hP0 : P 0)
    (hPpt : ∀ x, P x → P (-x) → x = 0)
    (HP : ∀ f g, Gen T f g → ∀ lam : ℝ, 0 < lam → P (lam • f - g) → P f)
    {d : E} {lam : ℝ} (hlam : 0 < lam) (h : Gen T d (lam • d)) : d = 0 := by
  have h1 := HP d _ h lam hlam (by rw [sub_self]; exact hP0)
  have h' := Gen_smul (-1) h
  have h2 := HP _ _ h' lam hlam (by rw [smul_comm, sub_self]; exact hP0)
  rw [neg_one_smul] at h2
  exact hPpt d h1 h2

theorem abstract_pos {T : ℝ → E →L[ℝ] E} (hP0 : P 0)
    (hPadd : ∀ x y, P x → P y → P (x + y))
    (hPsmul : ∀ {c : ℝ} {x}, 0 ≤ c → P x → P (c • x)) (hPcl : IsClosed {x | P x})
    (hPpt : ∀ x, P x → P (-x) → x = 0)
    (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T)
    (HP : ∀ f g, Gen T f g → ∀ lam : ℝ, 0 < lam → P (lam • f - g) → P f) :
    ∀ t : ℝ, 0 ≤ t → ∀ f, P f → P (T t f) := by
  intro t ht x hx
  have Jpos : ∀ {lam : ℝ} (hlam : 0 < lam) (y : E), P y → P (J hT hlam y) := by
    intro lam hlam y hy
    refine HP _ _ (gen_J hT hlam y) lam hlam ?_
    have : lam • J hT hlam y - lam • (J hT hlam y - y) = lam • y := by
      rw [smul_sub]; abel
    rw [this]
    exact hPsmul hlam.le hy
  have Jid : ∀ {lam : ℝ} (hlam : 0 < lam) {z w : E}, Gen T z w →
      J hT hlam w = lam • (J hT hlam z - z) := by
    intro lam hlam z w hz
    have h1 := gen_J hT hlam w
    have h2 := gen_J hT hlam z
    have h3 := Gen_smul lam (Gen_sub h2 hz)
    have h4 := Gen_sub h1 h3
    have h5 : lam • (J hT hlam w - w) - lam • (lam • (J hT hlam z - z) - w) =
        lam • (J hT hlam w - lam • (J hT hlam z - z)) := by
      simp only [smul_sub]; abel
    rw [h5] at h4
    exact sub_eq_zero.1 (Gen_eq_zero P hP0 hPpt HP hlam h4)
  have step1 : ∀ m : ℕ, P (T t (J hT (Nat.cast_add_one_pos m) x)) := by
    intro m
    set z := J hT (Nat.cast_add_one_pos m) x with hzdef
    set w := ((m:ℝ) + 1) • (z - x) with hwdef
    have hz : Gen T z w := gen_J hT _ x
    have hzpos : P z := Jpos _ x hx
    have hest : ∀ n : ℕ, ‖T t z - NormedSpace.exp
        (t • (((n:ℝ) + 1) • (J hT (Nat.cast_add_one_pos n) - 1))) z‖ ≤
        ‖w - J hT (Nat.cast_add_one_pos n) w‖ * t := by
      intro n
      have hBz : (((n:ℝ) + 1) • (J hT (Nat.cast_add_one_pos n) - 1)) z =
          J hT (Nat.cast_add_one_pos n) w :=
        (show (((n:ℝ) + 1) • (J hT (Nat.cast_add_one_pos n) - 1)) z =
          ((n:ℝ) + 1) • (J hT (Nat.cast_add_one_pos n) z - z) from rfl).trans (Jid _ hz).symm
      rw [← hBz]
      refine yosida_est hT ?_ ?_ hz ht
      · intro s hs y
        show ((n:ℝ) + 1) • (J hT (Nat.cast_add_one_pos n) (T s y) - T s y) =
          T s (((n:ℝ) + 1) • (J hT (Nat.cast_add_one_pos n) y - y))
        rw [map_smul, map_sub, J_comm hT _ hs]
      · intro r hr
        exact norm_exp_B_le _ (J_norm hT _) hr (Nat.cast_add_one_pos n).le
    have hconv : Tendsto (fun n : ℕ => NormedSpace.exp
        (t • (((n:ℝ) + 1) • (J hT (Nat.cast_add_one_pos n) - 1))) z) atTop (𝓝 (T t z)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hw := J_tendsto hT w
      have h0 : Tendsto (fun n : ℕ => ‖w - J hT (Nat.cast_add_one_pos n) w‖ * t) atTop
          (𝓝 (0 * t)) := by
        refine Tendsto.mul_const t ?_
        have := (tendsto_iff_norm_sub_tendsto_zero.1 hw)
        refine this.congr (fun n => ?_)
        rw [norm_sub_rev]
      rw [zero_mul] at h0
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
      rw [norm_sub_rev]
      exact hest n
    refine hPcl.mem_of_tendsto hconv (Eventually.of_forall fun n => ?_)
    show P (NormedSpace.exp (t • (((n:ℝ) + 1) • (J hT (Nat.cast_add_one_pos n) - 1))) z)
    rw [exp_B]
    exact hPsmul (Real.exp_pos _).le (exp_smul_pos P hP0 hPadd hPsmul hPcl
      (fun y hy => Jpos _ y hy) (mul_nonneg ht (Nat.cast_add_one_pos n).le) hzpos)
  have hlim := ((T t).continuous.tendsto x).comp (J_tendsto hT x)
  exact hPcl.mem_of_tendsto hlim (Eventually.of_forall step1)

end Cone

end EK376

end ModPos

section ModJGen
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction NNReal CompactlySupported

namespace JumpFeller

variable {E : Type*} [MetricSpace E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

namespace JData

variable (J : JData E)

lemma G_sub_PW : J.G ⊆ J.PW := fun p hp x => by rw [hp.2 x, jumpOp_eq]

lemma closureG_sub_PW : closure J.G ⊆ J.PW := closure_minimal J.G_sub_PW J.PW_closed

/-- compactly supported functions belong to the graph domain -/
lemma cc_graph (f : C₀(E, ℝ)) (hf : HasCompactSupport (f : E → ℝ)) : ∃ g, (f, g) ∈ J.G := by
  obtain ⟨A, hA⟩ := J.jump_c0_of_cc f hf
  exact ⟨A, ⟨⟨⟨fun x => J.γ x * f x, J.γ.continuous.mul f.continuous⟩,
    (hf.mul_left).is_zero_at_infty⟩, fun x => rfl⟩, fun x => hA x⟩

lemma dense_dom (v : C₀(E, ℝ)) {δ : ℝ} (hδ : 0 < δ) : ∃ p ∈ J.G, ‖p.1 - v‖ < δ := by
  obtain ⟨w, hw⟩ := exists_cc_close v (ε := δ / 2) (by positivity)
  obtain ⟨g, hg⟩ := J.cc_graph (toC0 w) w.hasCompactSupport
  refine ⟨_, hg, ?_⟩
  have : ‖v - toC0 w‖ ≤ δ / 2 := c0nle _ (by positivity) fun x => by
    rw [ZeroAtInftyContinuousMap.sub_apply, toC0_apply, Real.norm_eq_abs]; exact hw x
  rw [norm_sub_rev]; linarith

/-- the closed generator relation -/
noncomputable def Acl : Submodule ℝ (C₀(E, ℝ) × C₀(E, ℝ)) := (J.Gsub).topologicalClosure

lemma Acl_coe : (J.Acl : Set (C₀(E, ℝ) × C₀(E, ℝ))) = closure J.G := rfl

theorem exists_T [Nonempty E] : ∃ T : ℝ → C₀(E, ℝ) →L[ℝ] C₀(E, ℝ),
    EthierKurtz.IsStronglyContinuousContractionSemigroup T ∧
    ∀ f g, Tendsto (fun t : ℝ => t⁻¹ • (T t f - f)) (𝓝[>] (0 : ℝ)) (𝓝 g) ↔ (f, g) ∈ closure J.G := by
  have hsub : J.G ⊆ (J.Acl : Set _) := by rw [Acl_coe]; exact subset_closure
  obtain ⟨T, hT, hgen⟩ := EthierKurtz.hille_yosida_closed_dissipative_relation J.Acl
    (by rw [Acl_coe]; exact isClosed_closure)
    (fun fg hfg lam hlam => J.PW_diss (J.closureG_sub_PW hfg) hlam)
    ⟨J.α, J.α_pos, fun h δ hδ => by
      obtain ⟨p, hp, hpd⟩ := J.range_dense h hδ
      exact ⟨p, hsub hp, hpd⟩⟩
    (fun h δ hδ => by
      obtain ⟨p, hp, hpd⟩ := J.dense_dom h hδ
      exact ⟨p, hsub hp, hpd⟩)
  exact ⟨T, hT, fun f g => by rw [hgen f g]; rfl⟩

/-- positivity of a semigroup whose generator is the closed graph -/
theorem T_pos [Nonempty E] {T : ℝ → C₀(E, ℝ) →L[ℝ] C₀(E, ℝ)}
    (hT : EthierKurtz.IsStronglyContinuousContractionSemigroup T)
    (hgen : ∀ f g, Tendsto (fun t : ℝ => t⁻¹ • (T t f - f)) (𝓝[>] (0 : ℝ)) (𝓝 g) ↔
      (f, g) ∈ closure J.G) :
    ∀ t : ℝ, 0 ≤ t → ∀ f : C₀(E, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T t f x := by
  have hcl : IsClosed {f : C₀(E, ℝ) | ∀ x, 0 ≤ f x} := by
    have : {f : C₀(E, ℝ) | ∀ x, 0 ≤ f x} = ⋂ x : E, {f : C₀(E, ℝ) | 0 ≤ f x} := by ext; simp
    rw [this]
    refine isClosed_iInter fun x => isClosed_le continuous_const ?_
    exact LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← ZeroAtInftyContinuousMap.sub_apply,
        ← Real.norm_eq_abs]; exact c0b _ _)
  exact EK376.abstract_pos (fun f : C₀(E, ℝ) => ∀ x, 0 ≤ f x) (fun x => le_rfl)
    (fun a b ha hb x => by rw [ZeroAtInftyContinuousMap.add_apply]; exact add_nonneg (ha x) (hb x))
    (fun {c} {a} hc ha x => by
      rw [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]; exact mul_nonneg hc (ha x))
    hcl
    (fun a h1 h2 => by
      ext x; have := h1 x; have := h2 x
      rw [ZeroAtInftyContinuousMap.neg_apply] at this
      simp only [ZeroAtInftyContinuousMap.zero_apply]; linarith)
    hT
    (fun f g hfg lam hlam hP => J.PW_pos (p := (f, g)) (J.closureG_sub_PW ((hgen f g).1 hfg)) hlam hP)


lemma rate_Kh_h (x : E) : J.rate x * (Kf J.μ J.hC x + J.hC x) ≤ J.C₂' * ‖J.hC‖ + 2 * max J.C₁ 0 := by
  have hW := J.W2 x
  have hW1 := J.W1 x
  have hh := J.hC_pos x
  have hhn : J.hC x ≤ ‖J.hC‖ := by have := c0b J.hC x; rwa [Real.norm_eq_abs, abs_of_pos hh] at this
  have hC₂ : J.C₂ * J.hC x ≤ J.C₂' * ‖J.hC‖ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le).trans
      (mul_le_mul_of_nonneg_left hhn J.C₂'_nonneg)
  nlinarith [le_max_left J.C₁ 0, J.hrate x]

/-- the compactly supported part of the graph is a core -/
theorem G_sub_closure_cc :
    J.G ⊆ closure {fg : C₀(E, ℝ) × C₀(E, ℝ) | fg ∈ J.G ∧ HasCompactSupport (fg.1 : E → ℝ)} := by
  rintro ⟨f, g⟩ ⟨⟨hγf, hγfe⟩, hg⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  set B := ‖J.hC‖ + (J.C₂' * ‖J.hC‖ + 2 * max J.C₁ 0) + 1
  have hB : 0 < B := by have := J.C₂'_nonneg; have := le_max_right J.C₁ 0; positivity
  set ε' := ε / (2 * B)
  have hε' : 0 < ε' := by positivity
  obtain ⟨ψ, hψ1, hψ01⟩ := exists_cc_one (isCompact_ge_abs hγf hε')
  set f' : C₀(E, ℝ) := ⟨⟨fun x => ψ x * f x, ψ.continuous.mul f.continuous⟩,
    (ψ.hasCompactSupport.mul_right).is_zero_at_infty⟩
  have hf'c : HasCompactSupport (f' : E → ℝ) := ψ.hasCompactSupport.mul_right
  obtain ⟨g', hg'⟩ := J.cc_graph f' hf'c
  refine ⟨(f', g'), ⟨hg', hf'c⟩, ?_⟩
  -- pointwise bound on `f - f'`
  have hd : ∀ y, |f y - f' y| ≤ ε' * J.hC y := by
    intro y
    show |f y - ψ y * f y| ≤ ε' * J.hC y
    by_cases hy : ε' ≤ |hγf y|
    · rw [hψ1 y hy]; simp; exact mul_nonneg hε'.le (J.hC_pos y).le
    · push Not at hy
      rw [hγfe y, abs_mul, abs_of_pos (J.hγ y)] at hy
      have hγ := J.hγ y
      have hfy : |f y| < ε' * J.hC y := by
        rw [hC_apply, ← div_eq_mul_inv, lt_div_iff₀ hγ]; linarith
      rw [show f y - ψ y * f y = (1 - ψ y) * f y by ring, abs_mul,
        abs_of_nonneg (by linarith [(hψ01 y).2])]
      nlinarith [(hψ01 y).1, abs_nonneg (f y)]
  have hn1 : ‖f - f'‖ ≤ ε' * ‖J.hC‖ := c0nle _ (by positivity) fun y => by
    rw [ZeroAtInftyContinuousMap.sub_apply, Real.norm_eq_abs]
    refine (hd y).trans (mul_le_mul_of_nonneg_left ?_ hε'.le)
    have := c0b J.hC y; rwa [Real.norm_eq_abs, abs_of_pos (J.hC_pos y)] at this
  have hn2 : ‖g - g'‖ ≤ ε' * (J.C₂' * ‖J.hC‖ + 2 * max J.C₁ 0) := by
    refine c0nle _ (by have := J.C₂'_nonneg; have := le_max_right J.C₁ 0; positivity) fun x => ?_
    have hgx : g x - g' x = J.rate x * (Kf J.μ (⇑(f - f')) x - (f - f') x) := by
      rw [hg x, hg'.2 x, jumpOp_eq, jumpOp_eq, J.Kf_sub]
      simp only [ZeroAtInftyContinuousMap.sub_apply]; ring
    rw [ZeroAtInftyContinuousMap.sub_apply, hgx, Real.norm_eq_abs, abs_mul, abs_of_nonneg (J.hrate x)]
    have hK : |Kf J.μ (⇑(f - f')) x| ≤ ε' * Kf J.μ J.hC x := by
      unfold Kf
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans (integral_mono (integrable_of_c0 J.μ _ x).norm
        ((integrable_of_c0 J.μ J.hC x).const_mul ε') fun y => ?_)
      rw [Real.norm_eq_abs, ZeroAtInftyContinuousMap.sub_apply]; exact hd y
    have h2 : |Kf J.μ (⇑(f - f')) x - (f - f') x| ≤ ε' * (Kf J.μ J.hC x + J.hC x) := by
      refine (abs_sub _ _).trans ?_
      have := hd x
      rw [ZeroAtInftyContinuousMap.sub_apply]; nlinarith
    calc J.rate x * |Kf J.μ (⇑(f - f')) x - (f - f') x| ≤ J.rate x * (ε' * (Kf J.μ J.hC x + J.hC x)) :=
          mul_le_mul_of_nonneg_left h2 (J.hrate x)
      _ = ε' * (J.rate x * (Kf J.μ J.hC x + J.hC x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (J.rate_Kh_h x) hε'.le
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  have hlt : ε' * B < ε := by
    simp only [ε']; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  refine max_lt (lt_of_le_of_lt hn1 ?_) (lt_of_le_of_lt hn2 ?_)
  · have : ε' * ‖J.hC‖ ≤ ε' * B := mul_le_mul_of_nonneg_left (by
      have := J.C₂'_nonneg; have := le_max_right J.C₁ 0; simp only [B]; nlinarith [norm_nonneg J.hC]) hε'.le
    linarith
  · have : ε' * (J.C₂' * ‖J.hC‖ + 2 * max J.C₁ 0) ≤ ε' * B := mul_le_mul_of_nonneg_left (by
      simp only [B]; nlinarith [norm_nonneg J.hC]) hε'.le
    linarith

end JData

end JumpFeller

end ModJGen

section ModJBp
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set
open scoped ZeroAtInfty BoundedContinuousFunction NNReal CompactlySupported

namespace JumpFeller

variable {E : Type*} [MetricSpace E] [LocallyCompactSpace E] [MeasurableSpace E] [BorelSpace E]

lemma exists_min_of_sublevel {F : E → ℝ} (hF : Continuous F) {x1 : E} {S : Set E} (hS : IsCompact S)
    (hsub : {x | F x ≤ F x1} ⊆ S) : ∃ x0, ∀ x, F x0 ≤ F x := by
  have hL : IsCompact {x | F x ≤ F x1} :=
    hS.of_isClosed_subset (isClosed_le hF continuous_const) hsub
  obtain ⟨x0, hx0L, hx0⟩ := hL.exists_isMinOn ⟨x1, show F x1 ≤ F x1 from le_rfl⟩ hF.continuousOn
  refine ⟨x0, fun x => ?_⟩
  by_cases hx : F x ≤ F x1
  · exact hx0 hx
  · push Not at hx
    exact (hx0 (show F x1 ≤ F x1 from le_rfl)).trans hx.le

namespace JData

variable (J : JData E)

lemma G_sub_PW' {p q : C₀(E, ℝ) × C₀(E, ℝ)} (hp : p ∈ J.G) (hq : q ∈ J.G) : p - q ∈ J.PW := by
  have : p - q ∈ J.Gsub := (J.Gsub).sub_mem hp hq
  exact J.G_sub_PW this

/-- surjectivity of `α - A` on the closure -/
theorem surj [Nonempty E] (φ : C₀(E, ℝ)) : ∃ p ∈ closure J.G, J.α • p.1 - p.2 = φ := by
  have hα := J.α_pos
  choose p hpG hpd using fun n : ℕ => J.range_dense φ (δ := 1 / ((n : ℝ) + 1)) (by positivity)
  have hcauchy : CauchySeq fun n => (p n).1 := by
    refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2 / (J.α * ((N : ℝ) + 1))) (fun n m N hn hm => ?_) ?_
    · rw [dist_eq_norm]
      have hd := J.PW_diss (J.G_sub_PW' (hpG n) (hpG m)) hα
      simp only [Prod.fst_sub, Prod.snd_sub] at hd
      have e : J.α • ((p n).1 - (p m).1) - ((p n).2 - (p m).2) =
          (J.α • (p n).1 - (p n).2 - φ) - (J.α • (p m).1 - (p m).2 - φ) := by
        ext x <;> simp only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.smul_apply,
          smul_eq_mul] <;> ring
      rw [e] at hd
      have h1 := hpd n; have h2 := hpd m
      have hN : (N : ℝ) ≤ n := by exact_mod_cast hn
      have hM : (N : ℝ) ≤ m := by exact_mod_cast hm
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have := (norm_sub_le _ _).trans_lt (add_lt_add h1 h2) |>.le
      rw [le_div_iff₀ (by positivity)]
      have h22 : 2 / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by ring
      have h3 : J.α * ‖(p n).1 - (p m).1‖ ≤ 2 / ((N : ℝ) + 1) := by linarith
      calc ‖(p n).1 - (p m).1‖ * (J.α * ((N : ℝ) + 1)) = (J.α * ‖(p n).1 - (p m).1‖) * ((N : ℝ) + 1) := by ring
        _ ≤ 2 / ((N : ℝ) + 1) * ((N : ℝ) + 1) := by gcongr
        _ = 2 := by field_simp
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 / J.α)
      simp only [mul_zero] at this
      refine this.congr fun N => ?_
      field_simp
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hr : Tendsto (fun n => J.α • (p n).1 - (p n).2) atTop (𝓝 φ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hpd n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun n => (p n).2) atTop (𝓝 (J.α • u - φ)) := by
    have := (hu.const_smul J.α).sub hr
    refine this.congr fun n => ?_
    abel
  refine ⟨(u, J.α • u - φ), ?_, by ext x; simp⟩
  exact mem_closure_of_tendsto (hu.prodMk_nhds h2) (Eventually.of_forall hpG)


lemma eta_int (x : E) (hr : 0 < J.rate x) : Integrable (fun y => J.η y) (J.μ x : Measure E) := by
  have hint := J.h35integrable x hr
  have hη := J.hη x
  have := (hint.mul_const (J.η x)).add (integrable_const (J.η x))
  refine this.congr (ae_of_all _ fun y => ?_)
  simp only [Pi.add_apply]; field_simp; ring

lemma one_sub_phi_le (k : ℕ) (x : E) : 1 - J.phi k x ≤ J.η x / ((k : ℝ) + 1) := by
  have hη := J.hη x
  by_cases h : J.η x ≤ (k : ℝ) + 1
  · rw [J.phi_one k x h, sub_self]; positivity
  · push Not at h
    have : 1 < J.η x / ((k : ℝ) + 1) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith [(J.phi_01 k x).1]

/-- comparison bounds for the resolvent of the cutoffs -/
lemma comp_bounds {p : C₀(E, ℝ) × C₀(E, ℝ)} (hp : p ∈ J.PW) (k : ℕ)
    (hφ : J.α • p.1 - p.2 = toC0 (J.phi k)) (x : E) :
    0 ≤ 1 - J.α * p.1 x ∧
      1 - J.α * p.1 x ≤ J.α / (((k : ℝ) + 1) * (J.α - J.C₃')) * J.η x := by
  have hα := J.α_pos
  have hα3 : 0 < J.α - J.C₃' := by have := J.α_gt3; linarith
  set u := p.1
  have hφx : ∀ y, J.α * u y - p.2 y = J.phi k y := fun y => by
    have := congrArg (fun f : C₀(E, ℝ) => f y) hφ
    simpa [toC0_apply] using this
  set q : E → ℝ := fun y => 1 - J.α * u y
  have hqc : Continuous q := continuous_const.sub (continuous_const.mul u.continuous)
  have hqint : ∀ y, Integrable q (J.μ y : Measure E) := fun y =>
    (integrable_const 1).sub ((integrable_of_c0 J.μ u y).const_mul J.α)
  have hKq : ∀ y, Kf J.μ q y = 1 - J.α * Kf J.μ u y := fun y => by
    unfold Kf
    rw [integral_sub (integrable_const 1) ((integrable_of_c0 J.μ u y).const_mul J.α), integral_const_mul]
    simp
  -- the basic identity
  have hid : ∀ y, J.α * q y - J.rate y * (Kf J.μ q y - q y) = J.α * (1 - J.phi k y) := fun y => by
    rw [hKq y, ← hφx y, hp y]; simp only [q]; ring
  constructor
  · -- lower bound
    by_contra hneg
    push Not at hneg
    obtain ⟨x0, hx0⟩ := exists_min_of_sublevel (F := q) hqc (x1 := x)
      (isCompact_ge_abs (J.α • u) one_pos) (fun y hy => by
        simp only [Set.mem_ofPred_eq, q] at hy
        show 1 ≤ |(J.α • u) y|
        rw [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul]
        exact le_trans (by linarith) (le_abs_self _))
    have hK : q x0 ≤ Kf J.μ q x0 := by
      unfold Kf
      have : ∫ _y, q x0 ∂(J.μ x0 : Measure E) ≤ ∫ y, q y ∂(J.μ x0 : Measure E) :=
        integral_mono (integrable_const _) (hqint x0) hx0
      simpa using this
    have := hid x0
    have hφ0 := (J.phi_01 k x0).2
    have hr := J.hrate x0
    have : 0 ≤ J.rate x0 * (Kf J.μ q x0 - q x0) := mul_nonneg hr (by linarith)
    have hq0 : q x0 < 0 := lt_of_le_of_lt (hx0 x) hneg
    nlinarith
  · -- upper bound
    set c := J.α / (((k : ℝ) + 1) * (J.α - J.C₃'))
    have hc : 0 < c := by positivity
    have hck : c * (J.α - J.C₃') = J.α / ((k : ℝ) + 1) := by
      simp only [c]; field_simp
    set z : E → ℝ := fun y => c * J.η y - q y
    have hzc : Continuous z := (continuous_const.mul J.η.continuous).sub hqc
    by_contra hneg
    push Not at hneg
    have hz1 : z x < 0 := by simp only [z]; linarith
    set Mη := (1 + J.α * ‖u‖) / c
    have hMη : 0 < Mη := by positivity
    obtain ⟨x0, hx0⟩ := exists_min_of_sublevel (F := z) hzc (x1 := x)
      (J.isCompact_eta_le Mη hMη) (fun y hy => by
        simp only [Set.mem_ofPred_eq] at hy ⊢
        have hzy : z y < 0 := lt_of_le_of_lt hy hz1
        simp only [z, q] at hzy
        have hu : -‖u‖ ≤ u y := by have := c0b u y; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (u y)]
        rw [le_div_iff₀ hc]
        nlinarith)
    have hz0 : z x0 < 0 := lt_of_le_of_lt (hx0 x) hz1
    have hη0 := J.hη x0
    have h1φ := J.one_sub_phi_le k x0
    have hidx := hid x0
    rcases eq_or_lt_of_le (J.hrate x0) with hr0 | hr0
    · -- zero rate: `q = 1 - φ`
      rw [← hr0] at hidx
      have hq : q x0 = 1 - J.phi k x0 := by
        have : J.α * q x0 = J.α * (1 - J.phi k x0) := by linarith
        exact mul_left_cancel₀ hα.ne' this
      have hC3n : 0 ≤ J.C₃' := le_max_right _ _
      have hc1 : 1 / ((k : ℝ) + 1) ≤ c := by
        simp only [c]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have : c * J.η x0 ≥ J.η x0 / ((k : ℝ) + 1) := by
        rw [ge_iff_le, div_eq_mul_one_div, mul_comm]
        exact mul_le_mul_of_nonneg_right hc1 hη0.le
      simp only [z] at hz0
      linarith
    · have hηi := J.eta_int x0 hr0
      have hzint : Integrable z (J.μ x0 : Measure E) := (hηi.const_mul c).sub (hqint x0)
      have hKz : z x0 ≤ Kf J.μ z x0 := by
        unfold Kf
        have : ∫ _y, z x0 ∂(J.μ x0 : Measure E) ≤ ∫ y, z y ∂(J.μ x0 : Measure E) :=
          integral_mono (integrable_const _) hzint hx0
        simpa using this
      have hKz' : Kf J.μ z x0 = c * Kf J.μ J.η x0 - Kf J.μ q x0 := by
        unfold Kf
        rw [integral_sub (hηi.const_mul c) (hqint x0), integral_const_mul]
      have hW4 := J.W4 x0 hr0
      have hC3 : J.C₃ * J.η x0 ≤ J.C₃' * J.η x0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hη0.le
      -- α z - rate (K z - z) ≥ 0
      have key : J.α * z x0 - J.rate x0 * (Kf J.μ z x0 - z x0) =
          c * (J.α * J.η x0 - J.rate x0 * (Kf J.μ J.η x0 - J.η x0)) - J.α * (1 - J.phi k x0) := by
        rw [hKz', ← hidx]; simp only [z]; ring
      have hpos : 0 ≤ c * (J.α * J.η x0 - J.rate x0 * (Kf J.μ J.η x0 - J.η x0)) - J.α * (1 - J.phi k x0) := by
        have e1 : c * (J.α * J.η x0 - J.rate x0 * (Kf J.μ J.η x0 - J.η x0)) ≥ c * ((J.α - J.C₃') * J.η x0) := by
          apply mul_le_mul_of_nonneg_left _ hc.le; nlinarith
        have e2 : c * ((J.α - J.C₃') * J.η x0) = J.α * (J.η x0 / ((k : ℝ) + 1)) := by
          rw [← mul_assoc, hck]; ring
        have e3 : J.α * (1 - J.phi k x0) ≤ J.α * (J.η x0 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left h1φ hα.le
        linarith
      have hrz : 0 ≤ J.rate x0 * (Kf J.μ z x0 - z x0) := mul_nonneg hr0.le (by linarith)
      nlinarith


theorem bp_one [Nonempty E] :
    (fun _ => ((1 : ℝ), (0 : ℝ))) ∈ {f : E → ℝ × ℝ | ∀ S : Set (E → ℝ × ℝ),
      (fun fg : C₀(E, ℝ) × C₀(E, ℝ) => fun x => (fg.1 x, fg.2 x)) '' closure J.G ⊆ S →
        (∀ (u : ℕ → E → ℝ × ℝ) (v : E → ℝ × ℝ),
          (∀ n, u n ∈ S) → (∃ M : ℝ, ∀ n x, ‖u n x‖ ≤ M) →
          (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) → v ∈ S) → f ∈ S} := by
  intro S hHS hS
  have hα := J.α_pos
  have hα3 : 0 < J.α - J.C₃' := by have := J.α_gt3; linarith
  choose p hpA hpφ using fun k : ℕ => J.surj (toC0 (J.phi k))
  have hpPW : ∀ k, p k ∈ J.PW := fun k => J.closureG_sub_PW (hpA k)
  set U : ℕ → E → ℝ × ℝ := fun k x => (J.α * (p k).1 x, J.α * (p k).2 x)
  have hUS : ∀ k, U k ∈ S := by
    intro k
    refine hHS ⟨J.α • p k, ?_, ?_⟩
    · have : p k ∈ (J.Acl : Set _) := hpA k
      exact (J.Acl).smul_mem J.α this
    · ext x <;> simp [U]
  have hφx : ∀ k y, J.α * (p k).1 y - (p k).2 y = J.phi k y := fun k y => by
    have := congrArg (fun f : C₀(E, ℝ) => f y) (hpφ k)
    simpa [toC0_apply] using this
  -- bounds
  have hu1 : ∀ k x, |J.α * (p k).1 x| ≤ 1 := by
    intro k x
    have hd := J.PW_diss (hpPW k) hα
    rw [hpφ k] at hd
    have hn : ‖toC0 (J.phi k)‖ ≤ 1 := c0nle _ zero_le_one fun y => by
      rw [toC0_apply, Real.norm_eq_abs, abs_of_nonneg (J.phi_01 k y).1]; exact (J.phi_01 k y).2
    rw [abs_mul, abs_of_pos hα]
    have := c0b (p k).1 x
    rw [Real.norm_eq_abs] at this
    nlinarith
  refine hS U _ hUS ⟨1 + 2 * J.α, fun k x => ?_⟩ (fun x => ?_)
  · rw [Prod.norm_def]
    have h1 := hu1 k x
    have h2 : |J.α * (p k).2 x| ≤ 2 * J.α := by
      have : (p k).2 x = J.α * (p k).1 x - J.phi k x := by linarith [hφx k x]
      rw [this, abs_mul, abs_of_pos hα]
      have hφ := J.phi_01 k x
      have : |J.α * (p k).1 x - J.phi k x| ≤ 2 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hφ.1]; linarith
      nlinarith
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs]; linarith
    · rw [Real.norm_eq_abs]; linarith
  · -- pointwise convergence
    have hb : ∀ k, |1 - J.α * (p k).1 x| ≤ J.α / (((k : ℝ) + 1) * (J.α - J.C₃')) * J.η x := by
      intro k
      obtain ⟨h0, h1⟩ := J.comp_bounds (hpPW k) k (hpφ k) x
      rw [abs_of_nonneg h0]; exact h1
    have hlim0 : Tendsto (fun k : ℕ => J.α / (((k : ℝ) + 1) * (J.α - J.C₃')) * J.η x) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (J.α / (J.α - J.C₃') * J.η x)
      rw [zero_mul] at this
      refine this.congr fun k => ?_
      field_simp
    have hA : Tendsto (fun k => J.α * (p k).1 x) atTop (𝓝 1) := by
      have : Tendsto (fun k => 1 - J.α * (p k).1 x) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k => by rw [Real.norm_eq_abs]; exact hb k) hlim0
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub this
      simpa using this
    have hφ1 : ∀ᶠ k : ℕ in atTop, J.phi k x = 1 := by
      obtain ⟨N, hN⟩ := exists_nat_ge (J.η x)
      filter_upwards [eventually_ge_atTop N] with k hk
      exact J.phi_one k x (by have : (N : ℝ) ≤ k := by exact_mod_cast hk
                              linarith)
    have hB : Tendsto (fun k => J.α * (p k).2 x) atTop (𝓝 0) := by
      have e : ∀ᶠ k : ℕ in atTop, J.α * (p k).2 x = J.α * (J.α * (p k).1 x - 1) := by
        filter_upwards [hφ1] with k hk
        rw [show (p k).2 x = J.α * (p k).1 x - J.phi k x by linarith [hφx k x], hk]
      rw [tendsto_congr' e]
      have := (hA.sub_const 1).const_mul J.α
      simpa using this
    exact Prod.tendsto_iff _ _ |>.2 ⟨hA, hB⟩

end JData

end JumpFeller

end ModJBp

section ModJFinal
open MeasureTheory Filter
open scoped Topology ZeroAtInfty

theorem solution
    (E : Type*) [MetricSpace E] [LocallyCompactSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (hnoncompact : ¬ IsCompact (Set.univ : Set E))
    (rate γ η : C(E, ℝ)) (μ : E → ProbabilityMeasure E)
    (hrate : ∀ x, 0 ≤ rate x)
    (htransition : ∀ B : Set E, MeasurableSet B →
      Measurable (fun x => (μ x : Measure E) B))
    (hweak : Continuous μ)
    (hγ : ∀ x, 0 < γ x) (hη : ∀ x, 0 < η x)
    (hγvanish : Tendsto (fun x => (γ x)⁻¹) (cocompact E) (𝓝 0))
    (hηvanish : Tendsto (fun x => (η x)⁻¹) (cocompact E) (𝓝 0))
    (h32 : ∃ C₁ : ℝ, ∀ x, rate x / γ x ≤ C₁)
    (h33 : ∀ K : Set E, IsCompact K →
      Tendsto (fun x => rate x * ((μ x : Measure E) K).toReal)
        (cocompact E) (𝓝 0))
    (h34 : ∃ C₂ : ℝ, ∀ x,
      rate x * (∫ y, (γ x - γ y) / γ y ∂(μ x : Measure E)) ≤ C₂)
    (h35integrable : ∀ x, 0 < rate x →
      Integrable (fun y => (η y - η x) / η x) (μ x : Measure E))
    (h35 : ∃ C₃ : ℝ, ∀ x,
      rate x * (∫ y, (η y - η x) / η x ∂(μ x : Measure E)) ≤ C₃) :
    let graph := EthierKurtz.weightedJumpGraph rate γ μ
    let A := closure graph
    let bpClosure := fun (H : Set (E → ℝ × ℝ)) =>
      {f | ∀ S : Set (E → ℝ × ℝ), H ⊆ S →
        (∀ (u : ℕ → E → ℝ × ℝ) (v : E → ℝ × ℝ),
          (∀ n, u n ∈ S) → (∃ M : ℝ, ∀ n x, ‖u n x‖ ≤ M) →
          (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) → v ∈ S) → f ∈ S}
    (∀ f g₁ g₂, (f, g₁) ∈ A → (f, g₂) ∈ A → g₁ = g₂) ∧
    (∃ T : ℝ → C₀(E, ℝ) →L[ℝ] C₀(E, ℝ),
      EthierKurtz.IsStronglyContinuousContractionSemigroup T ∧
      (∀ t : ℝ, 0 ≤ t → ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T t f x) ∧
      (∀ f g, Tendsto (fun t : ℝ => t⁻¹ • (T t f - f))
        (𝓝[>] (0 : ℝ)) (𝓝 g) ↔ (f, g) ∈ A) ∧
      (fun _ => (1, 0)) ∈ bpClosure
        ((fun fg : C₀(E, ℝ) × C₀(E, ℝ) => fun x => (fg.1 x, fg.2 x)) '' A)) ∧
    (∀ f : C₀(E, ℝ), HasCompactSupport (f : E → ℝ) →
      ∃ g, (f, g) ∈ graph) ∧
    closure {fg : C₀(E, ℝ) × C₀(E, ℝ) |
      fg ∈ graph ∧ HasCompactSupport (fg.1 : E → ℝ)} = A := by
  obtain ⟨C₁, hC₁⟩ := h32
  obtain ⟨C₂, hC₂⟩ := h34
  obtain ⟨C₃, hC₃⟩ := h35
  have hne : Nonempty E := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hnoncompact (by rw [Set.univ_eq_empty_iff.2 h]; exact isCompact_empty)
  let J : JumpFeller.JData E := ⟨rate, γ, η, μ, hrate, hweak, hγ, hη, hγvanish, hηvanish,
    C₁, hC₁, h33, C₂, hC₂, h35integrable, C₃, hC₃⟩
  have hG : EthierKurtz.weightedJumpGraph rate γ μ = J.G := rfl
  intro graph A bpClosure
  have hA : A = closure J.G := by simp only [A, graph, hG]
  obtain ⟨T, hT, hgen⟩ := J.exists_T
  refine ⟨?_, ⟨T, hT, J.T_pos hT hgen, ?_, ?_⟩, ?_, ?_⟩
  · intro f g₁ g₂ h1 h2
    rw [hA] at h1 h2
    have p1 := J.closureG_sub_PW h1
    have p2 := J.closureG_sub_PW h2
    ext x
    rw [p1 x, p2 x]
  · intro f g; rw [hA]; exact hgen f g
  · rw [hA]; exact J.bp_one
  · intro f hf; exact J.cc_graph f hf
  · rw [hA]
    apply le_antisymm
    · exact closure_mono (fun p hp => hp.1)
    · exact closure_minimal (J.G_sub_closure_cc.trans (closure_mono fun p hp => hp)) isClosed_closure

end ModJFinal

