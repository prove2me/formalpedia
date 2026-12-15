-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.no_entanglement_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:42.844938+00:00
-- url     : https://prove2.me/submissions/098d9885-82a0-49fb-887f-1fbb3dc2692c

import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
/-
The packing argument generalizes Mathlib's Besicovitch.card_le_of_separated.
That proof is copyright 2021 Sébastien Gouëzel, Apache License 2.0.
-/
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic

open Metric Set Module MeasureTheory
open scoped ENNReal Function

namespace RemotePreparation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem unit_ball_packing {r : ℝ} (hr : 0 < r) (s : Finset E)
    (hs : ∀ x ∈ s, ‖x‖ ≤ 1) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) :
    (s.card : ℝ) ≤ (1 + 2/r)^finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let d := r/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hR : 0 < 1+d := by linarith
  have disj : Set.Pairwise (s : Set E) (Disjoint on fun c => ball c d) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    dsimp [d]
    linarith [hsep x hx y hy hxy]
  have sub : (⋃ x ∈ s, ball x d) ⊆ ball (0:E) (1+d) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right]
    linarith [hs x hx]
  have vol := measure_mono (μ := μ) sub
  rw [measure_biUnion_finset disj fun c _ => measurableSet_ball] at vol
  simp only [μ.addHaar_ball_of_pos _ hd, μ.addHaar_ball_of_pos _ hR,
    Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at vol
  have cut := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0:E) zero_lt_one).ne'
    measure_ball_lt_top.ne).1 vol
  have realcut := ENNReal.toReal_le_of_le_ofReal (pow_nonneg hR.le _) cut
  have h : (s.card : ℝ) * d^finrank ℝ E ≤ (1+d)^finrank ℝ E := by
    simpa [ENNReal.toReal_mul, hd.le] using realcut
  have eq : 1 + 2/r = (1+d)/d := by dsimp [d]; field_simp; ring
  rw [eq, div_pow]
  exact (le_div_iff₀ (pow_pos hd _)).2 h

/-- Internal net, in the same norm and with the cardinality needed for the
ordered-pair union bound. Valid also in real dimension zero. -/
theorem unit_sphere_net {r : ℝ} (hr : 0 < r) :
    ∃ N : Finset E, (∀ z ∈ N, ‖z‖ = 1) ∧
      (∀ x : E, ‖x‖ = 1 → ∃ z ∈ N, ‖x-z‖ ≤ r) ∧
      (N.card : ℝ) ≤ (1 + 2/r)^finrank ℝ E := by
  classical
  let good (s : Finset E) := (∀ x ∈ s, ‖x‖ = 1) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y)
  let P (m : ℕ) := ∃ s : Finset E, good s ∧ s.card = m
  let b := ⌈(1+2/r)^finrank ℝ E⌉₊
  have bound (s : Finset E) (hs : good s) := unit_ball_packing hr s
    (fun x hx => (hs.1 x hx).le) hs.2
  have hb (s : Finset E) (hs : good s) : s.card ≤ b := by
    exact_mod_cast (bound s hs).trans (Nat.le_ceil _)
  have zero : P 0 := ⟨∅, by simp [good], by simp⟩
  obtain ⟨s, hs, hm⟩ := Nat.findGreatest_spec (Nat.zero_le b) zero
  refine ⟨s, hs.1, ?_, bound s hs⟩
  intro x hx
  by_contra! miss
  have hxout : x ∉ s := by intro h; simpa using (hr.trans (miss x h))
  have ins : good (insert x s) := by
    constructor
    · simpa using And.intro hx hs.1
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hus <;> rcases Finset.mem_insert.mp hv with rfl | hvs
      · exact False.elim (huv rfl)
      · simpa [dist_eq_norm] using (miss v hvs).le
      · rw [dist_comm, dist_eq_norm]; exact (miss u hus).le
      · exact hs.2 u hus v hvs huv
  have := Nat.le_findGreatest (P := P) (hb _ ins) (show P (insert x s).card from ⟨_, ins, rfl⟩)
  rw [Finset.card_insert_of_notMem hxout, hm] at this
  omega

end RemotePreparation


noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P54 Matrix Module
open scoped ComplexConjugate ComplexOrder InnerProductSpace

namespace ClassicalRemotePreparation

private def column {D : ℕ} (x : EuclideanSpace ℂ (Fin D)) : Matrix (Fin D) (Fin 1) ℂ :=
  fun i _ => x i

private lemma column_gram {D : ℕ} (x y : EuclideanSpace ℂ (Fin D)) (i j : Fin 1) :
    ((column x)ᴴ * column y) i j = inner ℂ x y := by
  simp [Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, column, mul_comm]

private lemma pure_column {D : ℕ} (x : EuclideanSpace ℂ (Fin D)) :
    pureDensity x = column x * (column x)ᴴ := by
  ext i j
  simp [pureDensity, column, Matrix.mul_apply, Fin.sum_univ_one]

private lemma prepare_channel {D : ℕ} (x : RSPVector (Fin D)) : IsChannel (conjSuperop (column x.val)) := by
  refine ⟨1, fun _ => column x.val, ?_, fun X => by simp [conjSuperop, krausApply]⟩
  simp only [IsKrausFamily, Fin.sum_univ_one]
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  simp [Matrix.one_apply, column_gram, inner_self_eq_norm_sq_to_K, x.property]

private lemma overlap_lower {D : ℕ} (x y : RSPVector (Fin D)) :
    1 - ‖x.val-y.val‖^2 ≤ (pureDensity x.val * pureDensity y.val).trace.re := by
  have eq : (pureDensity x.val * pureDensity y.val).trace =
      inner ℂ x.val y.val * inner ℂ y.val x.val := by
    let X := column x.val
    let Y := column y.val
    rw [pure_column, pure_column]
    change ((X * Xᴴ) * (Y * Yᴴ)).trace = _
    rw [Matrix.mul_assoc, trace_mul_comm X _, ← Matrix.mul_assoc Xᴴ, Matrix.mul_assoc (Xᴴ * Y)]
    rw [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply]
    rw [Matrix.mul_apply, Fin.sum_univ_one]
    exact congrArg₂ (· * ·) (column_gram _ _ _ _) (column_gram _ _ _ _)
  rw [eq, ← inner_conj_symm y.val x.val, Complex.mul_conj]
  have h := norm_sub_sq (𝕜 := ℂ) x.val y.val
  rw [x.property, y.property] at h
  simp only [Complex.ofReal_re, Complex.normSq_apply]
  change ‖x.val - y.val‖ ^ 2 = 1 ^ 2 - 2 * (inner ℂ x.val y.val).re + 1 ^ 2 at h
  nlinarith [sq_nonneg ((inner ℂ x.val y.val).re-1), sq_nonneg (inner ℂ x.val y.val).im]

theorem classical_code {D : ℕ} (hD : 0 < D) {eps : ℝ} (he : 0 < eps) :
    ∃ P : RSPCode (RSPVector (Fin D)) (Fin D), P.S = 1 ∧
      (P.K : ℝ) ≤ (1 + 2/Real.sqrt eps)^(2*D) ∧
      ∀ psi, 1-eps ≤ (pureDensity psi.val * P.output psi).trace.re := by
  classical
  obtain ⟨N,hn,hcover,hcard⟩ := RemotePreparation.unit_sphere_net
    (E := EuclideanSpace ℂ (Fin D)) (Real.sqrt_pos.mpr he)
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin] at hcard
  have cover (x : RSPVector (Fin D)) : ∃ z : N, ‖x.val-z.val‖ ≤ Real.sqrt eps := by
    obtain ⟨z,hz,hd⟩ := hcover x.val x.property
    exact ⟨⟨z,hz⟩,hd⟩
  choose pick hpick using cover
  let e := N.equivFin
  let msg (x : RSPVector (Fin D)) := e (pick x)
  let y (j : Fin N.card) : RSPVector (Fin D) := ⟨(e.symm j).val, hn _ (e.symm j).property⟩
  have hpos : 0 < N.card := by
    let b := EuclideanSpace.basisFun (Fin D) ℂ
    let i : Fin D := ⟨0,hD⟩
    exact Finset.card_pos.mpr ⟨_,(pick ⟨b i,b.norm_eq_one i⟩).property⟩
  let P : RSPCode (RSPVector (Fin D)) (Fin D) :=
    { S := 1, Spos := by decide, K := N.card, Kpos := hpos
      effect := fun x j => if j = msg x then 1 else 0
      povm := fun x => ⟨fun j => by by_cases h : j = msg x <;> simp [h, Matrix.PosSemidef.one, Matrix.PosSemidef.zero], by simp⟩
      decoder := fun j => conjSuperop (column (y j).val)
      channel := fun j => prepare_channel (y j) }
  refine ⟨P,rfl,?_,?_⟩
  · change (N.card : ℝ) ≤ _
    convert hcard using 1 <;> ring_nf
  · intro x
    have hb (j) : P.branch x j = if j = msg x then pureDensity (y j).val else 0 := by
      by_cases hj : j = msg x <;> simp [P, RSPCode.branch, hj, conjSuperop, pure_column]
    have ho : P.output x = pureDensity (y (msg x)).val := by simp [RSPCode.output, hb]
    rw [ho]
    apply le_trans _ (overlap_lower x (y (msg x)))
    have hd : ‖x.val - (y (msg x)).val‖ ≤ Real.sqrt eps := by simpa [y,msg] using hpick x
    nlinarith [sq_le_sq' (by linarith [norm_nonneg (x.val - (y (msg x)).val), Real.sqrt_nonneg eps]) hd, Real.sq_sqrt he.le]

end ClassicalRemotePreparation

theorem solution (D : ℕ) (hD : 0 < D) (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    ∃ P : RSPCode (RSPVector (Fin D)) (Fin D), P.S = 1 ∧
      Real.logb 2 P.K ≤ (4 + Real.logb 2 (1 / eps)) * D ∧
      ∀ psi : RSPVector (Fin D), 1 - eps ≤ (pureDensity psi.val * P.output psi).trace.re := by
  obtain ⟨P,hs,hb,hout⟩ := ClassicalRemotePreparation.classical_code hD heps
  refine ⟨P,hs,?_,hout⟩
  have hroot := Real.sqrt_pos.mpr heps
  have hr : Real.sqrt eps ≤ 1 := by nlinarith [Real.sq_sqrt heps.le]
  have hbase : (1 + 2 / Real.sqrt eps)^2 ≤ 16*(1/eps) := by
    calc
      _ ≤ (4 / Real.sqrt eps)^2 := by
        apply pow_le_pow_left₀ (by positivity)
        apply (le_div_iff₀ hroot).mpr
        field_simp
        nlinarith [sq_nonneg (Real.sqrt eps), Real.sq_sqrt heps.le]
      _ = _ := by rw [div_pow, Real.sq_sqrt heps.le]; ring
  rw [pow_mul] at hb
  have hc := hb.trans (pow_le_pow_left₀ (sq_nonneg _) hbase D)
  have hh := Real.logb_le_logb_of_le (by norm_num : 1 < (2:ℝ)) (by exact_mod_cast P.Kpos) hc
  rw [Real.logb_pow, Real.logb_mul (by norm_num) (by positivity),
    show Real.logb 2 16 = 4 by rw [show (16:ℝ) = 2^4 by norm_num, Real.logb_pow]; norm_num [Real.logb_self_eq_one]] at hh
  linarith

end
