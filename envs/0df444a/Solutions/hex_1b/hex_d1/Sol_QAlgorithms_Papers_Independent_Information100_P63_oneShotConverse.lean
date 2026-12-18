-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P63.oneShotConverse
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T06:32:42.94284+00:00
-- url     : https://prove2.me/submissions/8b6bd648-d335-4bf4-88ef-bf47034b5a17

import Definitions.hex_25.hex_7e.Def_QAlgorithms_Papers_Independent_Information100_P63
noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder

open Filter MeasureTheory

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P63

attribute [local instance] Classical.propDecidable Classical.decEq

open Real Finset
namespace TestBound
set_option maxHeartbeats 1000000
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
open Matrix
variable {X : Mat I}

lemma sorted (hX : IsDensityMatrix X) : Antitone (eigen X) := by
  have he : eigen X = hX.1.isHermitian.eigenvalues₀ := by
    funext j; simp [eigen,ascEigenvalues,hX.1.isHermitian]
  rw [he]
  exact hX.1.isHermitian.eigenvalues₀_antitone

lemma eqeig (hX : IsDensityMatrix X) (i : I) :
    eigen X ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm i) = hX.1.isHermitian.eigenvalues i := by
  simp [eigen,ascEigenvalues,hX.1.isHermitian,Matrix.IsHermitian.eigenvalues]

lemma state (hX : IsDensityMatrix X) : (∀ i, 0 ≤ eigen X i) ∧ ∑ i, eigen X i = 1 := by
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [show eigen X (e i) = _ from eqeig hX i]
    exact hX.1.eigenvalues_nonneg _
  · rw [← e.sum_comp (eigen X)]
    have h := hX.2
    rw [hX.1.isHermitian.trace_eq_sum_eigenvalues] at h
    simp_rw [show ∀ i, eigen X (e i) = _ from eqeig hX]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    exact h

variable {Y : Mat I}
def excess (X : Mat I) (t : ℝ) := ∑ i, max (eigen X i - t) 0

lemma cut (hX : IsDensityMatrix X) (t : ℝ) :
    ∃ k ≤ Fintype.card I, ∀ i : Fin (Fintype.card I), i.val < k ↔ t < eigen X i := by
  let s := univ.filter fun i => eigen X i ≤ t
  by_cases hs : s.Nonempty
  · let j := s.min' hs
    refine ⟨j.val,j.isLt.le,fun i => ⟨fun hi => ?_,fun hi => ?_⟩⟩
    · by_contra! h
      exact (not_le.mpr hi) (Fin.le_def.mp (s.min'_le i (mem_filter.mpr ⟨mem_univ _,h⟩)))
    · by_contra! h
      have hj : eigen X j ≤ t := (mem_filter.mp (s.min'_mem hs)).2
      exact hi.not_ge ((sorted hX (Fin.le_def.mpr h)).trans hj)
  · refine ⟨_,le_rfl,fun i => ⟨fun _ => ?_,fun _ => i.isLt⟩⟩
    by_contra! h
    exact hs ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

lemma excessBound (hX : IsDensityMatrix X) {δ : ℝ} (h : defect X Y ≤ δ) (t : ℝ) :
    excess X t ≤ excess Y t + δ := by
  obtain ⟨k,hk,hk'⟩ := cut hX t
  have g : lorenz X k - lorenz Y k ≤ δ := by
    let f := fun j : Fin (Fintype.card I + 1) => lorenz X j.val - lorenz Y j.val
    exact (le_csSup (Set.finite_range f).bddAbove
      (Set.mem_range_self (⟨k,by omega⟩ : Fin (Fintype.card I + 1)))).trans h
  have b : excess X t - excess Y t ≤ lorenz X k - lorenz Y k := by
    unfold excess lorenz
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i.val < k
    · rw [if_pos hi,if_pos hi,max_eq_left (sub_nonneg.mpr ((hk' i).mp hi).le)]
      linarith [le_max_left (eigen Y i-t) 0]
    · rw [if_neg hi,if_neg hi,max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt (hk' i).mpr hi)))]
      linarith [le_max_right (eigen Y i-t) 0]
  linarith

lemma diagWeights (hX : IsDensityMatrix X) {Q : Mat I} (hQ : IsEffect Q) :
    ∃ w : Fin (Fintype.card I) → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      ∑ i, w i = Q.trace.re ∧ ∑ i, w i * eigen X i = effectProb Q X := by
  let U : Mat I := hX.1.isHermitian.eigenvectorUnitary
  have leftU : Uᴴ * U = 1 := hX.1.isHermitian.eigenvectorUnitary.property.1
  have rightU : U * Uᴴ = 1 := hX.1.isHermitian.eigenvectorUnitary.property.2
  let B := Uᴴ * Q * U
  have hb : IsEffect B := by
    have g := hQ.2.conjTranspose_mul_mul_same U
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,leftU] at g
    exact ⟨hQ.1.conjTranspose_mul_mul_same _,g⟩
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I)
  refine ⟨fun i => (B (e i) (e i)).re,fun i => ?_,?_,?_⟩
  · have a := Complex.re_le_re (hb.1.diag_nonneg (i := e i))
    have b := Complex.re_le_re (hb.2.diag_nonneg (i := e i))
    simp at a b
    exact ⟨a,by linarith⟩
  · have tr : B.trace = Q.trace := by unfold B; rw [trace_mul_cycle,rightU,Matrix.one_mul]
    rw [← tr,trace,Complex.re_sum]
    exact e.sum_comp (fun i => (B i i).re)
  · have sp : X = U * diagonal (fun i => (hX.1.isHermitian.eigenvalues i:ℂ)) * Uᴴ := by
      have hs := hX.1.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      exact hs
    rw [← e.symm.sum_comp (fun i => (B (e i) (e i)).re * eigen X i)]
    have tr : effectProb Q X =
        (B * diagonal (fun i => (hX.1.isHermitian.eigenvalues i:ℂ))).trace.re := by
      unfold effectProb B
      conv_lhs => rw [sp, ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
    rw [tr,trace,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [e.apply_symm_apply,show eigen X (e.symm i) = _ from eqeig hX i]
    simp [Matrix.mul_diagonal]

lemma makeTest (hY : IsDensityMatrix Y) (w : Fin (Fintype.card I) → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ Q : Mat I, IsEffect Q ∧ Q.trace.re = ∑ i, w i ∧
      effectProb Q Y = ∑ i, w i * eigen Y i := by
  let U : Mat I := hY.1.isHermitian.eigenvectorUnitary
  have leftU : Uᴴ * U = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have rightU : U * Uᴴ = 1 := hY.1.isHermitian.eigenvectorUnitary.property.2
  let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I)) :
      Fin (Fintype.card I) ≃ I).symm
  let B := diagonal (fun i => (w (e i) : ℂ))
  have hb : B.PosSemidef := PosSemidef.diagonal (fun i => Complex.zero_le_real.mpr (hw _).1)
  have hc : (1-B).PosSemidef := by
    unfold B
    rw [← diagonal_one,diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    exact sub_nonneg.mpr (by simpa using Complex.real_le_real.mpr (hw (e i)).2)
  refine ⟨U * B * Uᴴ,⟨hb.mul_mul_conjTranspose_same _,?_⟩,?_,?_⟩
  · have g := hc.mul_mul_conjTranspose_same U
    rwa [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,rightU] at g
  · rw [trace_mul_cycle,leftU,Matrix.one_mul,trace_diagonal,Complex.re_sum]
    simpa using e.sum_comp w
  · have sp : Y = U * diagonal (fun i => (hY.1.isHermitian.eigenvalues i:ℂ)) * Uᴴ := by
      have hs := hY.1.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hs
      exact hs
    rw [← e.sum_comp (fun i => w i * eigen Y i)]
    unfold effectProb
    conv_lhs => rw [sp,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U*B) Uᴴ,
      leftU,Matrix.mul_one,trace_mul_cycle,← Matrix.mul_assoc,leftU,Matrix.one_mul]
    unfold B
    rw [diagonal_mul_diagonal,trace_diagonal,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show eigen Y (e i) = _ from eqeig hY i]
    simp

lemma threshold (hY : IsDensityMatrix Y) (hd : 0 < Fintype.card I)
    (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ Fintype.card I) :
    ∃ t : ℝ, ∃ Q : Mat I, IsEffect Q ∧ Q.trace.re = r ∧ effectProb Q Y = t*r + excess Y t := by
  let j : Fin (Fintype.card I) := ⟨min ⌊r⌋₊ (Fintype.card I - 1),by omega⟩
  have hj : (j.val : ℝ) ≤ r := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hr)
  have hj' : r ≤ j.val + (1 : ℝ) := by
    by_cases h : ⌊r⌋₊ ≤ Fintype.card I - 1
    · simpa [j,min_eq_left h] using (Nat.lt_floor_add_one r).le
    · have he : j.val + 1 = Fintype.card I := by dsimp [j]; omega
      rw [← Nat.cast_succ,show j.val.succ = Fintype.card I from he]; exact hu
  let w := fun i : Fin (Fintype.card I) =>
    (if i < j then (1:ℝ) else 0) + if i = j then r - j.val else 0
  have hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := by
    intro i
    unfold w
    split_ifs <;> grind
  have sw : ∑ i, w i = r := by
    unfold w
    rw [sum_add_distrib,← sum_filter,show univ.filter (fun i => i < j) = Iio j by ext; simp]
    simp [Fin.card_Iio]
  obtain ⟨Q,hQ,ht,he⟩ := makeTest hY w hw
  refine ⟨eigen Y j,Q,hQ,ht.trans sw,?_⟩
  rw [he,← sw,mul_sum,excess,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy i j with h|h|h
  · simp [w,h,h.ne,max_eq_left (sub_nonneg.mpr (sorted hY h.le))]
  · subst i; simp [w,mul_comm]
  · simp [w,h.not_gt,h.ne',max_eq_right (sub_nonpos.mpr (sorted hY h.le))]

lemma upper (hX : IsDensityMatrix X) {Q : Mat I} (hQ : IsEffect Q) (t : ℝ) :
    effectProb Q X ≤ t*Q.trace.re + excess X t := by
  obtain ⟨w,hw,ht,he⟩ := diagWeights hX hQ
  rw [← he,← ht,mul_sum,excess,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases le_total (eigen X i) t with h|h
  · linarith [mul_le_mul_of_nonneg_left h (hw i).1,le_max_right (eigen X i-t) 0]
  · linarith [mul_le_of_le_one_left (sub_nonneg.mpr h) (hw i).2,le_max_left (eigen X i-t) 0]

lemma probTrace (hX : IsDensityMatrix X) {Q : Mat I} (hQ : IsEffect Q) :
    effectProb Q X ≤ Q.trace.re := by
  obtain ⟨w,hw,ht,he⟩ := diagWeights hX hQ
  obtain ⟨hn,hs⟩ := state hX
  rw [← he,← ht]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i).1
    ((single_le_sum (fun j _ => hn j) (mem_univ i)).trans_eq hs)

lemma channelPSD {N : Superop J I} (h : IsChannel N) {Z : Mat J} (hz : IsDensityMatrix Z) :
    IsDensityMatrix (N Z) := by
  obtain ⟨m,E,he,hf⟩ := h
  rw [hf,krausApply]
  refine ⟨posSemidef_sum _ fun i _ => hz.1.mul_mul_conjTranspose_same _,?_⟩
  rw [trace_sum]
  simp_rw [trace_mul_cycle (E _) Z]
  rw [← trace_sum,← Finset.sum_mul,show ∑ i, (E i)ᴴ * E i = 1 from he,Matrix.one_mul,hz.2]

lemma povm {M : ℕ} (C : Code J I M) (i : Fin M) : IsEffect (C.measurement i) := by
  refine ⟨C.positiveMeasurement _,?_⟩
  rw [← C.complete,← sum_erase_add univ C.measurement (mem_univ i),add_sub_cancel_right]
  exact posSemidef_sum _ fun j _ => C.positiveMeasurement j

lemma againstMixed (Q : Mat I) :
    effectProb Q mixed = Q.trace.re / (Fintype.card I:ℝ) := by
  rw [effectProb,mixed,Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul]
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

lemma testDiv (hY : IsDensityMatrix Y) {M : ℕ} (hM : 0 < M) (hd : 0 < Fintype.card I)
    {z : ℝ} (hz : z < 1) {Q : Mat I} (hQ : IsEffect Q)
    (ht : Q.trace.re = (Fintype.card I : ℝ) / M) (hu : 1-z ≤ effectProb Q Y) :
    logTwo M ≤ testingDivergence z Y mixed := by
  let S := {b | ∃ T : Mat I, IsEffect T ∧ 1-z ≤ effectProb T Y ∧ b = effectProb T mixed}
  have d : (0:ℝ) < Fintype.card I := by exact_mod_cast hd
  have low : ∀ b ∈ S, (1-z) / (Fintype.card I:ℝ) ≤ b := by
    rintro _ ⟨T,hT,hs,rfl⟩
    rw [againstMixed]
    exact div_le_div_of_nonneg_right (hs.trans (probTrace hY hT)) d.le
  have high : (M:ℝ)⁻¹ ∈ S := by
    refine ⟨Q,hQ,hu,?_⟩
    rw [againstMixed,ht]
    field_simp
  have hpos : 0 < sInf S := lt_of_lt_of_le (div_pos (sub_pos.mpr hz) d)
    (le_csInf ⟨_,high⟩ low)
  have hi := log_le_log hpos (csInf_le (show BddBelow S from ⟨_,low⟩) high)
  rw [log_inv] at hi
  change log M / log 2 ≤ -(log (sInf S) / log 2)
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) (log_pos (by norm_num)).le
end TestBound
open TestBound

theorem solution (A D : ℕ) (hA : 0 < A) (hD : 0 < D)
    (N : Superop (Fin A) (Fin D)) (hN : IsChannel N)
    (Y : Mat (Fin D)) (hY : IsDensityMatrix Y) (e delta : ℝ)
    (he : 0 ≤ e) (heone : e < 1) (hdelta : 0 ≤ delta) (hdeltaone : delta < 1-e)
    (hdefect : ∀ X : Mat (Fin A), IsDensityMatrix X → defect (N X) Y ≤ delta)
    (M : ℕ) (C : Code (Fin A) (Fin D) M) (herror : averageError N C ≤ e) :
    logTwo M ≤ testingDivergence (e+delta) Y mixed := by
  have hm := C.positive
  have mp : (0:ℝ) < M := by exact_mod_cast hm
  have md : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hd : 0 < Fintype.card (Fin D) := by simpa
  let r := (Fintype.card (Fin D):ℝ) / M
  obtain ⟨t,Q,hQ,ht,heq⟩ := threshold hY hd r (by unfold r; positivity)
    (div_le_self (by positivity) md)
  have h (i : Fin M) : effectProb (C.measurement i) (N (C.word i)) ≤
      t * (C.measurement i).trace.re + (excess Y t + delta) := by
    have hz := channelPSD hN (C.state i)
    exact (upper hz (povm C i) t).trans (by
      linarith [excessBound hz (hdefect _ (C.state i)) t])
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,← mul_sum,← Complex.re_sum,← Matrix.trace_sum,C.complete,
    Matrix.trace_one,Complex.natCast_re,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  apply testDiv hY hm hd (by linarith) hQ ht
  rw [heq]
  unfold averageError at herror
  rw [← div_eq_inv_mul] at herror
  have hlow : 1-e ≤ (∑ i, effectProb (C.measurement i) (N (C.word i))) / M := by linarith only [herror]
  have lb := (le_div_iff₀ mp).mp hlow
  unfold r
  field_simp
  simp only [Fintype.card_fin] at hs ⊢
  linarith only [lb,hs]

end
