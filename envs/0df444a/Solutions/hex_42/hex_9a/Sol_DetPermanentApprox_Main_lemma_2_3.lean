-- Prove2me | solution 1 for DetPermanentApprox.Main.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:14:28.205097+00:00
-- url     : https://prove2.me/submissions/db34c435-2a93-492a-9f71-c9bb6111ab23

import Mathlib
import Definitions.hex_08.hex_b2.Def_DetPermanentApprox_Main_Matchings

open scoped BigOperators
set_option linter.unusedSectionVars false

namespace DetPermanentApprox.Main.DUAL


variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem Z_eq_sum (G : Graph V E) (w : E → ℝ) :
    Z G w = ∑ M : Matching G, matchingWeight G w M := by
  classical
  unfold Z MaxEntOCRS.partitionFn MaxEntOCRS.mdWeight matchingWeight
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem matchingWeight_pos (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (M : Matching G) :
    0 < matchingWeight G w M :=
  Finset.prod_pos fun e _ => hw e

theorem matchingWeight_nonneg (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (M : Matching G) :
    0 ≤ matchingWeight G w M :=
  Finset.prod_nonneg fun e _ => hw e

/-- The empty matching. -/
def emptyMatching (G : Graph V E) : Matching G :=
  ⟨∅, by intro e he; simp at he⟩

theorem one_le_Z (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) : 1 ≤ Z G w := by
  rw [Z_eq_sum]
  have h := Finset.single_le_sum (f := fun M => matchingWeight G w M)
    (fun M _ => matchingWeight_nonneg G hw M) (Finset.mem_univ (emptyMatching G))
  simpa [matchingWeight, emptyMatching] using h

theorem Z_pos (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) : 0 < Z G w :=
  lt_of_lt_of_le one_pos (one_le_Z G hw)

/-- `θ_u + θ_v` for the edge `e = uv`. -/
def edgeSum (G : Graph V E) (θ : V → ℝ) (e : E) : ℝ := ∑ v ∈ (G.ends e).toFinset, θ v

theorem fieldWeights_eq (G : Graph V E) (w : E → ℝ) (θ : V → ℝ) :
    fieldWeights G w θ = fun e => w e * Real.exp (edgeSum G θ e) := rfl

theorem sum_incident_eq_covered (G : Graph V E) (M : Matching G) (v : V) :
    (∑ e ∈ M.val, if v ∈ G.ends e then (1 : ℝ) else 0) = covered G M v := by
  classical
  unfold covered Incident
  by_cases h : ∃ e ∈ M.val, v ∈ G.ends e
  · obtain ⟨e, he, hv⟩ := h
    rw [if_pos ⟨e, he, hv⟩, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have : M.val.filter (fun f => v ∈ G.ends f) = {e} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hvf⟩
        by_contra hne
        exact M.2 e he f hf (Ne.symm hne) v hv hvf
      · rintro rfl; exact ⟨he, hv⟩
    rw [this]; simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro e he
    rw [if_neg]
    exact fun hv => h ⟨e, he, hv⟩

theorem covered_nonneg (G : Graph V E) (M : Matching G) (v : V) : 0 ≤ covered G M v := by
  unfold covered; split_ifs <;> norm_num

theorem sum_edgeSum_eq (G : Graph V E) (θ : V → ℝ) (M : Matching G) :
    ∑ e ∈ M.val, edgeSum G θ e = ∑ v, θ v * covered G M v := by
  classical
  unfold edgeSum
  have : ∀ e, (∑ v ∈ (G.ends e).toFinset, θ v) = ∑ v, θ v * (if v ∈ G.ends e then 1 else 0) := by
    intro e
    rw [show (G.ends e).toFinset = Finset.univ.filter (fun v => v ∈ G.ends e) by ext; simp,
      Finset.sum_filter]
    simp [mul_ite]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, sum_incident_eq_covered]

theorem matchingWeight_field (G : Graph V E) (w : E → ℝ) (θ : V → ℝ) (M : Matching G) :
    matchingWeight G (fieldWeights G w θ) M =
      matchingWeight G w M * Real.exp (∑ v, θ v * covered G M v) := by
  unfold matchingWeight
  rw [fieldWeights_eq, Finset.prod_mul_distrib, ← Real.exp_sum, sum_edgeSum_eq]


theorem fieldWeights_pos (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ) (e : E) :
    0 < fieldWeights G w θ e := mul_pos (hw e) (Real.exp_pos _)

theorem gibbs_mem_simplex (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    gibbs G w ∈ OAI.MatchingEntropy.probabilitySimplex (Matching G) := by
  refine ⟨fun M => div_nonneg (matchingWeight_nonneg G hw M) (Z_pos G hw).le, ?_⟩
  unfold gibbs
  rw [← Finset.sum_div, ← Z_eq_sum]
  exact div_self (Z_pos G hw).ne'

theorem gibbs_pos (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (M : Matching G) :
    0 < gibbs G w M :=
  div_pos (matchingWeight_pos G hw M) (Z_pos G fun e => (hw e).le)

theorem log_gibbs_field (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    (M : Matching G) :
    Real.log (gibbs G (fieldWeights G w θ) M) =
      Real.log (matchingWeight G w M) + ∑ v, θ v * covered G M v -
        Real.log (Z G (fieldWeights G w θ)) := by
  unfold gibbs
  rw [Real.log_div (matchingWeight_pos G (fieldWeights_pos G hw θ) M).ne'
      (Z_pos G fun e => (fieldWeights_pos G hw θ e).le).ne',
    matchingWeight_field, Real.log_mul (matchingWeight_pos G hw M).ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- `∑_M ν(M) log μ_θ(M)` for a law with vertex marginals `t`. -/
theorem sum_mul_log_gibbs (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    {t : ℝ} {ν : Matching G → ℝ} (hν : ν ∈ matchingLaws G t) :
    ∑ M, ν M * Real.log (gibbs G (fieldWeights G w θ) M) =
      ∑ M, ν M * Real.log (matchingWeight G w M) + t * ∑ v, θ v -
        Real.log (Z G (fieldWeights G w θ)) := by
  obtain ⟨⟨_, hsum⟩, hmarg⟩ := hν
  simp_rw [log_gibbs_field G hw θ, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  congr 2
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← hmarg v, Finset.sum_mul]
  exact Finset.sum_congr rfl fun M _ => by ring

theorem negMulLog_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x ≤ -(x * Real.log y) + (y - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hy.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    unfold Real.negMulLog
    have : x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at this
    linarith

/-- Weak duality (2.1): `H(ν) + E_ν log A^M ≤ Φ_{A,t}(θ)` for every law with marginals `t`. -/
theorem freeEnergy_le_dual (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    {t : ℝ} {ν : Matching G → ℝ} (hν : ν ∈ matchingLaws G t) :
    freeEnergy G w ν ≤ dualObjective G w t θ := by
  have hlog := sum_mul_log_gibbs G hw θ hν
  obtain ⟨⟨hnn, hsum⟩, _⟩ := hν
  have hμ := gibbs_mem_simplex G (fun e => (fieldWeights_pos G hw θ e).le)
  have key : OAI.MatchingEntropy.entropy ν ≤
      -∑ M, ν M * Real.log (gibbs G (fieldWeights G w θ) M) := by
    unfold OAI.MatchingEntropy.entropy
    have := Finset.sum_le_sum fun M (_ : M ∈ Finset.univ) =>
      negMulLog_le (ν M) (gibbs G (fieldWeights G w θ) M) (hnn M) (gibbs_pos G (fieldWeights_pos G hw θ) M)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hμ.2, hsum, Finset.sum_neg_distrib] at this
    linarith
  unfold freeEnergy dualObjective
  linarith

/-- Gibbs law at `θ` attains `Φ(θ)` when it has marginals `t`. -/
theorem freeEnergy_gibbs (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    {t : ℝ} (hμ : gibbs G (fieldWeights G w θ) ∈ matchingLaws G t) :
    freeEnergy G w (gibbs G (fieldWeights G w θ)) = dualObjective G w t θ := by
  have hlog := sum_mul_log_gibbs G hw θ hμ
  unfold freeEnergy dualObjective OAI.MatchingEntropy.entropy Real.negMulLog
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [hlog]; ring

theorem matchingWeight_field_shift (G : Graph V E) (w : E → ℝ) (θ : V → ℝ) (v : V) (s : ℝ)
    (M : Matching G) :
    matchingWeight G (fieldWeights G w (θ + s • Pi.single v 1)) M =
      matchingWeight G (fieldWeights G w θ) M * Real.exp (s * covered G M v) := by
  rw [matchingWeight_field, matchingWeight_field, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- (2.4): the derivative of `Φ_{A,t}` in the direction `θ_v` is `P_μθ(v matched) - t`. -/
theorem hasDerivAt_dual_shift (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    (t : ℝ) (v : V) :
    HasDerivAt (fun s : ℝ => dualObjective G w t (θ + s • Pi.single v 1))
      ((∑ M, gibbs G (fieldWeights G w θ) M * covered G M v) - t) 0 := by
  set a : Matching G → ℝ := fun M => matchingWeight G (fieldWeights G w θ) M
  have hZ : ∀ s : ℝ, Z G (fieldWeights G w (θ + s • Pi.single v 1)) =
      ∑ M, a M * Real.exp (s * covered G M v) := by
    intro s; rw [Z_eq_sum]; exact Finset.sum_congr rfl fun M _ => matchingWeight_field_shift ..
  have hsumθ : ∀ s : ℝ, ∑ x, (θ + s • (Pi.single v 1 : V → ℝ)) x = ∑ x, θ x + s := by
    intro s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single v] <;> simp (config := {contextual := true})
  have hfun : (fun s : ℝ => dualObjective G w t (θ + s • Pi.single v 1)) =
      fun s => Real.log (∑ M, a M * Real.exp (s * covered G M v)) - t * (∑ x, θ x + s) := by
    funext s; unfold dualObjective; rw [hZ, hsumθ]
  rw [hfun]
  have hZ0 : (∑ M, a M * Real.exp ((0:ℝ) * covered G M v)) = Z G (fieldWeights G w θ) := by
    rw [Z_eq_sum]; simp [a]
  have hZpos : 0 < Z G (fieldWeights G w θ) := Z_pos G fun e => (fieldWeights_pos G hw θ e).le
  have hd : HasDerivAt (fun s : ℝ => ∑ M, a M * Real.exp (s * covered G M v))
      (∑ M, a M * covered G M v) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun M (s : ℝ) => a M * Real.exp (s * covered G M v))
      (A' := fun M => a M * covered G M v) (x := 0) (fun M _ => by
        have h1 := ((hasDerivAt_id (0:ℝ)).mul_const (covered G M v)).exp.const_mul (a M)
        simpa using h1)
    simpa using this
  have hl := (hd.log (by rw [hZ0]; exact hZpos.ne')).sub
    (((hasDerivAt_id (0:ℝ)).const_add (∑ x, θ x)).const_mul t)
  have hl' : HasDerivAt (fun s : ℝ => Real.log (∑ M, a M * Real.exp (s * covered G M v)) -
      t * (∑ x, θ x + s))
      ((∑ M, a M * covered G M v) / (∑ M, a M * Real.exp ((0:ℝ) * covered G M v)) - t * 1) 0 := hl
  refine hl'.congr_deriv ?_
  rw [hZ0]
  unfold gibbs
  simp only [mul_one]
  rw [Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun M _ => by simp [a]; ring

/-- At a minimizer of `Φ_{A,t}` every vertex is matched with probability `t` under `μ_θ`. -/
theorem marginal_of_isMinimizer (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) {t : ℝ}
    {θ : V → ℝ} (hθ : IsMinimizer (dualObjective G w t) θ) (v : V) :
    ∑ M, gibbs G (fieldWeights G w θ) M * covered G M v = t := by
  have hmin : IsLocalMin (fun s : ℝ => dualObjective G w t (θ + s • Pi.single v 1)) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    simpa using hθ (θ + s • Pi.single v 1)
  have := hmin.hasDerivAt_eq_zero (hasDerivAt_dual_shift G hw θ t v)
  linarith

theorem gibbs_mem_matchingLaws (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) {t : ℝ}
    {θ : V → ℝ} (hθ : IsMinimizer (dualObjective G w t) θ) :
    gibbs G (fieldWeights G w θ) ∈ matchingLaws G t :=
  ⟨gibbs_mem_simplex G fun e => (fieldWeights_pos G hw θ e).le,
    fun v => marginal_of_isMinimizer G hw hθ v⟩

/-- Strong duality at a minimizer: `sSup {H(ν)+E log A^M : ν ∈ V_t} = Φ(θ)`. -/
theorem interpolation_eq_of_isMinimizer (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) {t : ℝ}
    {θ : V → ℝ} (hθ : IsMinimizer (dualObjective G w t) θ) :
    interpolation G w t = dualObjective G w t θ := by
  unfold interpolation
  apply IsGreatest.csSup_eq
  refine ⟨⟨_, gibbs_mem_matchingLaws G hw hθ, freeEnergy_gibbs G hw θ (gibbs_mem_matchingLaws G hw hθ)⟩, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  exact freeEnergy_le_dual G hw θ hν

end DetPermanentApprox.Main.DUAL

namespace DetPermanentApprox.Main.DUAL

section Support
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

theorem supportWeights_pos (e : Support A) : 0 < supportWeights A e := e.2

theorem edgeSum_support (θ : Vertex n → ℝ) (e : Support A) :
    edgeSum (supportGraph A) θ e = θ (Sum.inl e.val.1) + θ (Sum.inr e.val.2) := by
  unfold edgeSum supportGraph
  simp [Sym2.toFinset, Sym2.toMultiset]

/-- The edge `(k, σ k)` of the support graph. -/
def pmEdge (σ : Equiv.Perm (Fin n)) (hσ : ∀ k, 0 < A k (σ k)) (k : Fin n) : Support A :=
  ⟨(k, σ k), hσ k⟩

theorem pmEdge_injective (σ : Equiv.Perm (Fin n)) (hσ : ∀ k, 0 < A k (σ k)) :
    Function.Injective (pmEdge A σ hσ) := by
  intro a b h
  have := congrArg (fun e : Support A => e.val.1) h
  simpa [pmEdge] using this

theorem isMatching_pm (σ : Equiv.Perm (Fin n)) (hσ : ∀ k, 0 < A k (σ k)) (S : Finset (Fin n)) :
    EdmondsMatching65.Polyhedron.IsMatching (supportGraph A) (S.image (pmEdge A σ hσ)) := by
  intro e he f hf hne v hve hvf
  simp only [Finset.mem_image] at he hf
  obtain ⟨a, _, rfl⟩ := he
  obtain ⟨b, _, rfl⟩ := hf
  have hab : a ≠ b := fun h => hne (by rw [h])
  simp only [supportGraph, pmEdge, Sym2.mem_iff] at hve hvf
  rcases hve with rfl | rfl <;> rcases hvf with h | h
  · exact hab (Sum.inl_injective h)
  · exact Sum.inl_ne_inr h
  · exact Sum.inr_ne_inl h
  · exact hab (σ.injective (Sum.inr_injective h))

theorem sum_theta_eq (σ : Equiv.Perm (Fin n)) (hσ : ∀ k, 0 < A k (σ k)) (θ : Vertex n → ℝ) :
    ∑ v, θ v = ∑ k, edgeSum (supportGraph A) θ (pmEdge A σ hσ k) := by
  simp only [edgeSum_support, pmEdge, Finset.sum_add_distrib, Fintype.sum_sum_type]
  congr 1
  exact (Equiv.sum_comp σ (fun j => θ (Sum.inr j))).symm

theorem posPart_sub_ge {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (x : ℝ) :
    min t (1 - t) * |x| ≤ max x 0 - t * x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx]
    nlinarith [min_le_right t (1 - t)]
  · rw [abs_of_neg hx, max_eq_right hx.le]
    nlinarith [min_le_left t (1 - t)]

/-- The constant `c_A`: `∑_e |log A_e|`. -/
noncomputable def logConst : ℝ := ∑ e : Support A, |Real.log (supportWeights A e)|

theorem logConst_nonneg : 0 ≤ logConst A := Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Coercivity (2.3): for each support edge `e₀ = uv`, `Φ_{A,t}(θ) ≥ min(t,1-t)|θ_u+θ_v| - c_A`. -/
theorem Phi_ge (hs : TotalSupport A) {t : ℝ} (ht : 0 < t) (ht1 : t < 1)
    (θ : Vertex n → ℝ) (e₀ : Support A) :
    min t (1 - t) * |edgeSum (supportGraph A) θ e₀| - logConst A ≤ Phi A t θ := by
  classical
  obtain ⟨σ, hσi, hσ⟩ := hs e₀.val.1 e₀.val.2 e₀.2
  set G := supportGraph A
  set w := supportWeights A
  set b : Fin n → ℝ := fun k => edgeSum G θ (pmEdge A σ hσ k)
  set S := Finset.univ.filter (fun k => 0 < b k)
  let Mp : Matching G := ⟨S.image (pmEdge A σ hσ), isMatching_pm A σ hσ S⟩
  have hw : ∀ e, 0 < w e := supportWeights_pos A
  have hZ : matchingWeight G (fieldWeights G w θ) Mp ≤ Z G (fieldWeights G w θ) := by
    rw [Z_eq_sum]
    exact Finset.single_le_sum (f := fun M => matchingWeight G (fieldWeights G w θ) M)
      (fun M _ => matchingWeight_nonneg G (fun e => (fieldWeights_pos G hw θ e).le) M)
      (Finset.mem_univ Mp)
  have hlogZ : Real.log (matchingWeight G (fieldWeights G w θ) Mp) ≤
      Real.log (Z G (fieldWeights G w θ)) :=
    Real.log_le_log (matchingWeight_pos G (fieldWeights_pos G hw θ) Mp) hZ
  have hmw : Real.log (matchingWeight G (fieldWeights G w θ) Mp) =
      ∑ k ∈ S, (Real.log (w (pmEdge A σ hσ k)) + b k) := by
    unfold matchingWeight
    rw [Real.log_prod (fun e _ => (fieldWeights_pos G hw θ e).ne')]
    change ∑ e ∈ S.image (pmEdge A σ hσ), _ = _
    rw [Finset.sum_image (fun x _ y _ h => pmEdge_injective A σ hσ h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fieldWeights_eq, Real.log_mul (hw _).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hlogs : -logConst A ≤ ∑ k ∈ S, Real.log (w (pmEdge A σ hσ k)) := by
    have h1 : ∑ k ∈ S, |Real.log (w (pmEdge A σ hσ k))| ≤ logConst A := by
      unfold logConst
      calc ∑ k ∈ S, |Real.log (w (pmEdge A σ hσ k))|
          ≤ ∑ k, |Real.log (w (pmEdge A σ hσ k))| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
        _ = ∑ e ∈ Finset.univ.image (pmEdge A σ hσ), |Real.log (w e)| :=
            (Finset.sum_image (s := Finset.univ) (g := pmEdge A σ hσ)
              (f := fun e => |Real.log (w e)|) (fun x _ y _ h => pmEdge_injective A σ hσ h)).symm
        _ ≤ ∑ e, |Real.log (w e)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
    have h2 : -∑ k ∈ S, |Real.log (w (pmEdge A σ hσ k))| ≤ ∑ k ∈ S, Real.log (w (pmEdge A σ hσ k)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun k _ => neg_abs_le _
    linarith
  have hpos : ∑ k ∈ S, b k = ∑ k, max (b k) 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => by
      split_ifs with h
      · exact (max_eq_left h.le).symm
      · exact (max_eq_right (not_lt.mp h)).symm
  have hsumθ := sum_theta_eq A σ hσ θ
  have he0 : pmEdge A σ hσ e₀.val.1 = e₀ := by
    apply Subtype.ext; simp [pmEdge, hσi]
  have hsingle : min t (1 - t) * |b e₀.val.1| ≤ ∑ k, min t (1 - t) * |b k| :=
    Finset.single_le_sum (f := fun k => min t (1 - t) * |b k|)
      (fun k _ => mul_nonneg (le_min ht.le (by linarith)) (abs_nonneg _)) (Finset.mem_univ _)
  have hterm : ∑ k, min t (1 - t) * |b k| ≤ ∑ k, (max (b k) 0 - t * b k) :=
    Finset.sum_le_sum fun k _ => posPart_sub_ge ht ht1 (b k)
  have hb0 : b e₀.val.1 = edgeSum G θ e₀ := by simp only [b, he0]
  rw [hb0] at hsingle
  unfold Phi dualObjective
  rw [hsumθ]
  rw [Finset.sum_add_distrib] at hmw
  rw [Finset.sum_sub_distrib] at hterm
  have hmul : ∑ k, t * b k = t * ∑ k, b k := (Finset.mul_sum _ _ _).symm
  have : Real.log (Z G (fieldWeights G w θ)) ≥ -logConst A + ∑ k, max (b k) 0 := by
    rw [← hpos]; linarith
  change min t (1 - t) * |edgeSum G θ e₀| - logConst A ≤
    Real.log (Z G (fieldWeights G w θ)) - t * ∑ k, b k
  linarith

end Support

end DetPermanentApprox.Main.DUAL

namespace DetPermanentApprox.Main.DUAL

section Exist
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- `θ ↦ (θ_u + θ_v)_{uv ∈ E}` as a linear map. -/
noncomputable def edgeMap : (Vertex n → ℝ) →ₗ[ℝ] (Support A → ℝ) where
  toFun θ e := edgeSum (supportGraph A) θ e
  map_add' θ θ' := by funext e; simp [edgeSum, Finset.sum_add_distrib]
  map_smul' c θ := by funext e; simp [edgeSum, Finset.mul_sum]

/-- A positive permanent yields a perfect matching of the support. -/
theorem exists_pm (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, 0 < A k (σ k) := by
  classical
  unfold Matrix.permanent at hp
  obtain ⟨σ, _, hσ⟩ : ∃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), 0 < ∏ i, A (σ i) i := by
    by_contra hcon
    push Not at hcon
    exact absurd hp (not_lt.mpr (Finset.sum_nonpos hcon))
  refine ⟨σ⁻¹, fun k => ?_⟩
  have hk : 0 < A (σ (σ⁻¹ k)) (σ⁻¹ k) := by
    by_contra h0
    have hz : A (σ (σ⁻¹ k)) (σ⁻¹ k) = 0 := le_antisymm (not_lt.mp h0) (hA _ _)
    have h0' := Finset.prod_eq_zero (s := Finset.univ) (f := fun i => A (σ i) i)
      (Finset.mem_univ (σ⁻¹ k)) hz
    rw [h0'] at hσ
    exact lt_irrefl _ hσ
  simpa using hk

theorem exists_minimizer (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (hs : TotalSupport A)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : ∃ θ, IsMinimizer (Phi A t) θ := by
  classical
  obtain ⟨σ, hσ⟩ := exists_pm A hA hp
  set G := supportGraph A
  set w := supportWeights A
  have hw : ∀ e, 0 < w e := supportWeights_pos A
  let g : (Support A → ℝ) → ℝ := fun b =>
    Real.log (Z G (fun e => w e * Real.exp (b e))) - t * ∑ k, b (pmEdge A σ hσ k)
  have hPhi : ∀ θ, Phi A t θ = g (edgeMap A θ) := by
    intro θ; simp only [Phi, dualObjective, g]; rw [sum_theta_eq A σ hσ θ]; rfl
  have hgc : Continuous g := by
    have hZc : Continuous fun b : Support A → ℝ => Z G (fun e => w e * Real.exp (b e)) := by
      have : (fun b : Support A → ℝ => Z G (fun e => w e * Real.exp (b e))) =
          fun b => ∑ M : Matching G, ∏ e ∈ M.val, (w e * Real.exp (b e)) := by
        funext b; rw [Z_eq_sum]; rfl
      rw [this]; fun_prop
    refine (hZc.log fun b => (Z_pos G fun e => (mul_pos (hw e) (Real.exp_pos _)).le).ne').sub ?_
    fun_prop
  set m := min t (1 - t) with hm_def
  have hm : 0 < m := lt_min ht (by linarith)
  set C := logConst A
  have hC : 0 ≤ C := logConst_nonneg A
  set R := |Phi A t 0| / m + C / m + 1 with hR_def
  have hR : 0 ≤ R := by positivity
  set K := (LinearMap.range (edgeMap A) : Set (Support A → ℝ)) ∩ Metric.closedBall 0 R
  have hK : IsCompact K :=
    (isCompact_closedBall 0 R).inter_left (LinearMap.range (edgeMap A)).closed_of_finiteDimensional
  have h0K : (0 : Support A → ℝ) ∈ K := ⟨(LinearMap.range _).zero_mem, by simp [hR]⟩
  obtain ⟨bstar, ⟨⟨θs, hθs⟩, _⟩, hmin⟩ := hK.exists_isMinOn ⟨0, h0K⟩ hgc.continuousOn
  rw [isMinOn_iff] at hmin
  refine ⟨θs, fun θ => ?_⟩
  rw [hPhi θs, hθs]
  by_cases hθ : ‖edgeMap A θ‖ ≤ R
  · rw [hPhi θ]; exact hmin _ ⟨⟨θ, rfl⟩, by simpa using hθ⟩
  · have : ∃ e, R < |edgeMap A θ e| := by
      by_contra hcon
      push Not at hcon
      exact hθ ((pi_norm_le_iff_of_nonneg hR).2 fun e => by simpa [Real.norm_eq_abs] using hcon e)
    obtain ⟨e₀, he₀⟩ := this
    change R < |edgeSum (supportGraph A) θ e₀| at he₀
    have h1 := Phi_ge A hs ht ht1 θ e₀
    have h2 : g bstar ≤ g 0 := hmin 0 h0K
    have h3 : g 0 = Phi A t 0 := by rw [hPhi]; simp
    have hmR : m * R = |Phi A t 0| + C + m := by rw [hR_def]; field_simp
    have h4 : m * R < m * |edgeSum (supportGraph A) θ e₀| := mul_lt_mul_of_pos_left he₀ hm
    have h5 := le_abs_self (Phi A t 0)
    rw [← hθs] at *
    linarith

end Exist

end DetPermanentApprox.Main.DUAL

open DetPermanentApprox.Main

theorem solution {n : ℕ} (_hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : 0 < A.permanent) (hs : TotalSupport A)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    (∃ θ : Vertex n → ℝ, IsMinimizer (Phi A t) θ) ∧
    (∀ θ : Vertex n → ℝ, IsMinimizer (Phi A t) θ →
      gibbs (supportGraph A) (fieldWeights (supportGraph A) (supportWeights A) θ) ∈
        matchingLaws (supportGraph A) t ∧ F A t = Phi A t θ) := by
  refine ⟨DUAL.exists_minimizer A hA hp hs ht ht1, fun θ hθ => ⟨?_, ?_⟩⟩
  · exact DUAL.gibbs_mem_matchingLaws _ (DUAL.supportWeights_pos A) hθ
  · exact DUAL.interpolation_eq_of_isMinimizer _ (DUAL.supportWeights_pos A) hθ
