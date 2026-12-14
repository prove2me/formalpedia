-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.bose_channel_preserves
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:54:09.676617+00:00
-- url     : https://prove2.me/submissions/c59772b5-5055-4cf3-9c4f-92122a86a5cd

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Extend50.P47
open QAlgorithms.Papers.Independent.Information100.P60 (Mat)
open scoped ComplexConjugate ComplexOrder Matrix MatrixOrder

variable {G A B : Type*}

section

variable [Fintype G] [Group G]
variable [Fintype A] [DecidableEq A]
variable [Fintype B]

private lemma average_projector (U : G →* Matrix.unitaryGroup A ℂ) :
    let P := symmetryControlAverage (fun g => (U g : Mat A))
    Pᴴ = P ∧ P * P = P := by
  let W : G → Mat A := fun g => U g
  let P := symmetryControlAverage W
  have hinv (g : G) : (W g)ᴴ = W g⁻¹ := by
    unfold W
    rw [map_inv]
    rfl
  have hmul (g h : G) : W g * W h = W (g * h) := by
    unfold W
    rw [map_mul]
    rfl
  have fixed (g : G) : W g * P = P := by
    unfold P symmetryControlAverage
    rw [Matrix.mul_smul, Matrix.mul_sum]
    simp_rw [hmul]
    exact congrArg ((Fintype.card G : ℂ)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) W)
  change Pᴴ = P ∧ P * P = P
  constructor
  · unfold P symmetryControlAverage
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    simp_rw [hinv]
    have h : ∑ g, W g⁻¹ = ∑ g, W g := Equiv.sum_comp (Equiv.inv G) W
    rw [h]
    simp
  · change ((Fintype.card G : ℂ)⁻¹ • ∑ g, W g) * P = P
    rw [Matrix.smul_mul, Matrix.sum_mul]
    simp_rw [fixed]
    have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hc, one_smul]

private lemma channel_density {N : Superop A B} (hN : IsChannel N)
    {X : Mat A} (hX : IsDensityMatrix X) : IsDensityMatrix (N X) := by
  obtain ⟨m, E, hE, h⟩ := hN
  rw [h, krausApply]
  constructor
  · exact Matrix.posSemidef_sum _ fun k _ => hX.1.mul_mul_conjTranspose_same (E k)
  · unfold IsKrausFamily at hE
    rw [Matrix.trace_sum]
    simp_rw [Matrix.trace_mul_cycle (E _) X]
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, hE, Matrix.one_mul, hX.2]

private lemma adjoint_kraus {N : Superop A B} {m : ℕ} (E : Fin m → Matrix B A ℂ)
    (h : ∀ X, N X = krausApply E X) (Y : Mat B) :
    hsChannelAdjoint N Y = ∑ k, (E k)ᴴ * (Y * E k) := by
  have entry (M : Matrix B A ℂ) (i j : A) (a b : B) :
      (M * Matrix.single i j (1 : ℂ) * Mᴴ) a b = M a i * conj (M b j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl, zero_mul]
    · simp
  ext i j
  simp only [hsChannelAdjoint, Matrix.of_apply, h, krausApply, Matrix.sum_apply, entry]
  simp only [map_sum, Finset.sum_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  simp [mul_assoc, mul_comm, mul_left_comm]

private lemma adjoint_trace {N : Superop A B} (hN : IsChannel N) (X : Mat A) (Y : Mat B) :
    (hsChannelAdjoint N Y * X).trace = (Y * N X).trace := by
  obtain ⟨m, E, _, h⟩ := hN
  rw [adjoint_kraus E h, Matrix.sum_mul, Matrix.trace_sum, h, krausApply,
    Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma psd_pair {X Y : Mat A} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace ∧ ((X * Y).trace = 0 → X * Y = 0) := by
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  obtain ⟨D, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  simp only [Matrix.star_eq_conjTranspose]
  have ht : (Cᴴ * C * (Dᴴ * D)).trace = ((C * Dᴴ)ᴴ * (C * Dᴴ)).trace := by
    rw [← Matrix.mul_assoc _ Dᴴ, Matrix.trace_mul_cycle, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [ht]
  refine ⟨(Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg, fun hz => ?_⟩
  have hzero := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz
  rw [← Matrix.mul_assoc _ Dᴴ, Matrix.mul_assoc Cᴴ C Dᴴ, hzero, Matrix.mul_zero,
    Matrix.zero_mul]

end

variable [Fintype G] [Group G] [DecidableEq G]
variable [Fintype A] [DecidableEq A] [Nonempty A]
variable [Fintype B] [DecidableEq B] [Nonempty B]

theorem solution [Nonempty A] [Nonempty B] (U : G →* Matrix.unitaryGroup A ℂ)
    (V : G →* Matrix.unitaryGroup B ℂ) (N : Superop A B)
    (hN : BoseChannel (symmetryControlAverage (fun g => (U g : Mat A)))
      (symmetryControlAverage (fun g => (V g : Mat B))) N)
    (rho : Mat A) (hrho : Bose (symmetryControlAverage (fun g => (U g : Mat A))) rho) :
    Bose (symmetryControlAverage (fun g => (V g : Mat B))) (N rho) := by
  let P := symmetryControlAverage (fun g => (U g : Mat A))
  let Q := symmetryControlAverage (fun g => (V g : Mat B))
  change BoseChannel P Q N at hN
  change Bose P rho at hrho
  change Bose Q (N rho)
  have hP : P * P = P := (average_projector U).2
  obtain ⟨hQh, hQ⟩ : Qᴴ = Q ∧ Q * Q = Q := average_projector V
  have hd := channel_density hN.1 hrho.1
  refine ⟨hd, ?_⟩
  have hleft : P * rho = rho := by
    calc
      P * rho = P * (P * rho * P) := congrArg (P * ·) hrho.2
      _ = P * rho * P := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP]
      _ = rho := hrho.2.symm
  have hacc := (psd_pair hN.2 hrho.1.1).1
  rw [Matrix.sub_mul, Matrix.trace_sub, adjoint_trace hN.1, hleft, hrho.1.2] at hacc
  have hc : (1 - Q).PosSemidef := by
    have hp := Matrix.posSemidef_conjTranspose_mul_self (1 - Q)
    rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQh, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hQ, sub_self, sub_zero] at hp
  obtain ⟨hn, hz⟩ := psd_pair hc hd.1
  have hs : (1 - Q) * N rho = 0 := by
    apply hz
    refine le_antisymm ?_ hn
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hd.2]
    exact sub_nonpos.mpr (sub_nonneg.mp hacc)
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hs
  have hs' := congrArg Matrix.conjTranspose hs
  rw [Matrix.conjTranspose_mul, hQh, hd.1.isHermitian.eq] at hs'
  rw [← hs, ← hs']

end
