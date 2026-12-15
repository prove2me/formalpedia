-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P54.pure_state_epsilon_net
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:05:42.812699+00:00
-- url     : https://prove2.me/submissions/a6f40de5-f412-47a4-9619-d9797a67f7ba

import Definitions.hex_f5.hex_bb.Def_QAlgorithms_Papers_Independent_Intakenext100_P54
/-
The packing argument generalizes Mathlib's Besicovitch.card_le_of_separated.
That proof is copyright 2021 Sébastien Gouëzel, Apache License 2.0.
-/
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.Matrix.Order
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

namespace PureNet

private def column {D : ℕ} (x : EuclideanSpace ℂ (Fin D)) : Matrix (Fin D) (Fin 1) ℂ :=
  fun i _ => x i

private lemma column_gram {D : ℕ} (x y : EuclideanSpace ℂ (Fin D)) (i j : Fin 1) :
    ((column x)ᴴ * column y) i j = inner ℂ x y := by
  simp [Matrix.mul_apply, PiLp.inner_apply, RCLike.inner_apply, column, mul_comm]

private lemma pure_column {D : ℕ} (x : EuclideanSpace ℂ (Fin D)) :
    pureDensity x = column x * (column x)ᴴ := by
  ext i j
  simp [pureDensity, column, Matrix.mul_apply]

open scoped MatrixOrder
open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)
private abbrev V (D : ℕ) := RSPVector (Fin D)
private def outer {D : ℕ} (x y : V D) := column x.val * (column y.val)ᴴ
private lemma mult {D : ℕ} (x y z t : V D) :
    outer x y * outer z t = inner ℂ y.val z.val • outer x t := by
  ext i j
  unfold outer
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (column y.val)ᴴ, ← Matrix.mul_assoc]
  simp [Matrix.mul_apply, column, PiLp.inner_apply, RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]
private lemma diag' {D : ℕ} (x : V D) : outer x x = pureDensity x.val := (pure_column _).symm
private lemma tr {D : ℕ} (x y : V D) : (outer x y).trace = inner ℂ y.val x.val := by
  rw [outer, trace_mul_comm, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply,column_gram]
private lemma inner_one {D : ℕ} (x : V D) : inner ℂ x.val x.val = 1 := by
  rw [inner_self_eq_norm_sq_to_K, x.property]; norm_num
private lemma sandwich {D : ℕ} (x y : V D) :
    outer x x * outer y y * outer x x = (‖inner ℂ x.val y.val‖^2 : ℝ) • outer x x := by
  rw [mult, smul_mul_assoc, mult, smul_smul, ← inner_conj_symm y.val x.val, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rfl

private lemma sqrt_real {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (ha : 0 ≤ A) :
    cfc Real.sqrt A = CFC.sqrt A := by rw [CFC.sqrt_eq_real_sqrt A ha, cfcₙ_eq_cfc]
private lemma sqrt_factor {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (ha : 0 ≤ A) {r : ℝ} (hr : 0 ≤ r) (h : A*A = r • A) :
    Real.sqrt r • CFC.sqrt A = A := by
  apply (CFC.sqrt_unique (a := A*A) (b := Real.sqrt r • CFC.sqrt A) ?_ (smul_nonneg (Real.sqrt_nonneg _) (CFC.sqrt_nonneg _))).symm.trans (CFC.sqrt_mul_self A ha)
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,Real.mul_self_sqrt hr,CFC.sqrt_mul_sqrt_self A ha,h]

/-- For pure states the trace norm equals twice the square root of the infidelity. -/
private lemma pair {D : ℕ} (x y : V D) :
    traceNorm (pureDensity x.val - pureDensity y.val) = 2 * Real.sqrt (1 - fidelity (pureDensity x.val) (pureDensity y.val)) ∧
    Real.sqrt (1 - fidelity (pureDensity x.val) (pureDensity y.val)) ≤ ‖x.val-y.val‖ := by
  let P := outer x x
  let Q := outer y y
  let t := ‖inner ℂ x.val y.val‖^2
  let M := P-Q
  let B := M*M
  have pp : P*P = P := by simp only [P,mult,inner_one,one_smul]
  have qq : Q*Q = Q := by simp only [Q,mult,inner_one,one_smul]
  have hp : 0 ≤ P := (posSemidef_self_mul_conjTranspose _).nonneg
  have hq : 0 ≤ Q := (posSemidef_self_mul_conjTranspose _).nonneg
  have tp : P.trace = 1 := (tr x x).trans (inner_one x)
  have tq : Q.trace = 1 := (tr y y).trans (inner_one y)
  have tpq : (P*Q).trace.re = t := by
    simp only [P,Q,mult,trace_smul,tr,smul_eq_mul, ← inner_conj_symm y.val x.val,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,t]
  have pq := sandwich x y
  change P*Q*P = t • P at pq
  have qp := sandwich y x
  rw [norm_inner_symm y.val x.val] at qp
  change Q*P*Q = t • Q at qp
  have ht : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) x.val y.val
    rw [x.property,y.property,one_mul] at h
    simpa [t] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hF : fidelity P Q = t := by
    rw [fidelity,rootFidelity,sqrt_real P hp,CFC.sqrt_unique pp hp,pq,sqrt_real _ (smul_nonneg ht hp)]
    have hroot : CFC.sqrt (t • P) = Real.sqrt t • P := by
      apply CFC.sqrt_unique _ (smul_nonneg (Real.sqrt_nonneg _) hp)
      rw [smul_mul_assoc,mul_smul_comm,smul_smul,Real.mul_self_sqrt ht,pp]
    simp [hroot,trace_smul,tp,Real.sq_sqrt ht]
  rw [← diag' x, ← diag' y]
  change traceNorm M = 2 * Real.sqrt (1-fidelity P Q) ∧ Real.sqrt (1-fidelity P Q) ≤ _
  rw [hF]
  constructor
  · have hm : Mᴴ = M := ((nonneg_iff_posSemidef.mp hp).isHermitian.sub (nonneg_iff_posSemidef.mp hq).isHermitian).eq
    have hb : 0 ≤ B := by change 0 ≤ M*M; nth_rw 1 [← hm]; exact (posSemidef_conjTranspose_mul_self _).nonneg
    -- The projector identities give M³ = (1-t)M, hence B² = (1-t)B.
    have bm : B*M = (1-t) • M := by
      change ((P-Q)*(P-Q))*(P-Q) = (1-t) • (P-Q)
      simp only [mul_sub,sub_mul,pp,qq,Matrix.mul_assoc P Q Q,Matrix.mul_assoc Q P P,pq,qp, sub_smul,one_smul,smul_sub]
      abel
    have bb : B*B = (1-t) • B := by change B*(M*M) = _; rw [← Matrix.mul_assoc,bm,smul_mul_assoc]
    have tb : B.trace.re = 2*(1-t) := by
      change ((P-Q)*(P-Q)).trace.re = _
      simp only [sub_mul,mul_sub,pp,qq,trace_sub,Complex.sub_re,tp,tq,Complex.one_re,trace_mul_comm Q P,tpq]
      ring
    rw [traceNorm,hm,sqrt_real B hb]
    have h := congrArg (fun X : Matrix (Fin D) (Fin D) ℂ => X.trace.re) (sqrt_factor hb (sub_nonneg.mpr ht1) bb)
    change (CFC.sqrt B).trace.re = _
    simp only [trace_smul,Complex.real_smul,Complex.re_ofReal_mul,tb] at h
    by_cases h0 : t = 1
    · have bz : B = 0 := by
        have hh : B*B = 0 := by simpa [h0] using bb
        simpa [hh] using (CFC.sqrt_mul_self B hb).symm
      simp [bz,h0]
    · have hs := Real.sqrt_pos.mpr (sub_pos.mpr (lt_of_le_of_ne ht1 h0))
      apply (mul_left_inj' hs.ne').mp
      nlinarith [Real.sq_sqrt (sub_nonneg.mpr ht1)]
  · apply Real.sqrt_le_iff.mpr
    refine ⟨norm_nonneg _,?_⟩
    have h := norm_sub_sq (𝕜 := ℂ) x.val y.val
    rw [x.property,y.property] at h
    change ‖x.val-y.val‖^2 = 1^2-2*(inner ℂ x.val y.val).re+1^2 at h
    dsimp [t]; rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg ((inner ℂ x.val y.val).re-1),sq_nonneg (inner ℂ x.val y.val).im]
end PureNet
open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)
theorem solution (D : ℕ) (_hD : 0 < D)
    (eps : ℝ) (heps : 0 < eps) (hepsOne : eps ≤ 1) :
    ∃ M : Finset (RSPVector (Fin D)), (M.card : ℝ) ≤ (5 / eps) ^ (2 * D) ∧
      ∀ phi : RSPVector (Fin D), ∃ psi ∈ M,
        traceNorm (pureDensity phi.val - pureDensity psi.val) ≤
          2 * Real.sqrt (1 - fidelity (pureDensity phi.val) (pureDensity psi.val)) ∧
        2 * Real.sqrt (1 - fidelity (pureDensity phi.val) (pureDensity psi.val)) ≤
          2 * ‖phi.val - psi.val‖ ∧ 2 * ‖phi.val - psi.val‖ ≤ eps := by
  classical
  obtain ⟨N,hn,hcover,hcard⟩ := RemotePreparation.unit_sphere_net
    (E := EuclideanSpace ℂ (Fin D)) (r := eps/2) (by positivity)
  let f (z : N) : RSPVector (Fin D) := ⟨z.val, hn _ z.property⟩
  let M := Finset.univ.image f
  refine ⟨M,?_,?_⟩
  · have hh : M.card ≤ N.card := by simpa [M] using (Finset.card_image_le (f := f) (s := Finset.univ))
    rw [finrank_real_of_complex,finrank_euclideanSpace_fin] at hcard
    refine (show (M.card:ℝ) ≤ N.card by exact_mod_cast hh).trans (hcard.trans ?_)
    apply pow_le_pow_left₀ (by positivity)
    field_simp
    linarith
  · intro x
    obtain ⟨z,hz,hd⟩ := hcover x.val x.property
    let y := f ⟨z,hz⟩
    obtain ⟨h₁,h₂⟩ := PureNet.pair x y
    refine ⟨y,Finset.mem_image_of_mem f (Finset.mem_univ _),h₁.le,by linarith,?_⟩
    change 2*‖x.val-z‖ ≤ eps
    linarith
end
