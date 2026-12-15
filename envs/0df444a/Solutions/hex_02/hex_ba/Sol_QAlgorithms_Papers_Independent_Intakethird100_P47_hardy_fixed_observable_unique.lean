-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P47.hardy_fixed_observable_unique
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:26:42.944117+00:00
-- url     : https://prove2.me/submissions/bdc5e7a6-fcdf-4495-b921-e9fa5b383048

import Definitions.hex_01.hex_d8.Def_QAlgorithms_Papers_Independent_Intakethird100_P47

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P47
open scoped ComplexConjugate
open scoped BigOperators

lemma inner_coord (x y : EuclideanSpace ℂ (Bool × Bool)) :
    inner ℂ x y = conj (x (false,false)) * y (false,false) + conj (x (false,true)) * y (false,true)
      + conj (x (true,false)) * y (true,false) + conj (x (true,true)) * y (true,true) := by
  simp [PiLp.inner_apply, Fintype.sum_prod_type]
  ring

lemma hn (d : HardyParameters) (P : Bool) :
    conj (d.alpha P) * d.alpha P + conj (d.beta P) * d.beta P = 1 := by
  have h := d.normalized P
  have : ((‖d.alpha P‖ ^ 2 + ‖d.beta P‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
  simpa [Complex.mul_conj', mul_comm, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self] using this

section
variable (d : HardyParameters)

@[simp] lemma lk_p0 (P) : localKet d P true false false = d.alpha P := by simp [localKet, ket]
@[simp] lemma lk_p1 (P) : localKet d P true false true = d.beta P := by simp [localKet, ket]
@[simp] lemma lk_m0 (P) : localKet d P true true false = conj (d.beta P) := by simp [localKet, ket]
@[simp] lemma lk_m1 (P) : localKet d P true true true = - conj (d.alpha P) := by simp [localKet, ket]
@[simp] lemma lk_z0 (P a) : localKet d P false a false = if a = false then 1 else 0 := by
  cases a <;> simp [localKet, ket]
@[simp] lemma lk_z1 (P a) : localKet d P false a true = if a = true then 1 else 0 := by
  cases a <;> simp [localKet, ket]

noncomputable def Psi : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 (fun p : Bool × Bool =>
    match p with
    | (false, false) => d.alpha false * d.alpha true * conj (d.beta false) * conj (d.beta true)
    | (false, true) => - (d.alpha false * d.alpha true * conj (d.beta false) * conj (d.alpha true))
    | (true, false) => - (d.alpha false * d.alpha true * conj (d.alpha false) * conj (d.beta true))
    | (true, true) => -(1 - conj (d.alpha false) * d.alpha false * (conj (d.alpha true) * d.alpha true)))

@[simp] lemma Psi00 : Psi d (false,false) = d.alpha false * d.alpha true * conj (d.beta false) * conj (d.beta true) := rfl
@[simp] lemma Psi01 : Psi d (false,true) = - (d.alpha false * d.alpha true * conj (d.beta false) * conj (d.alpha true)) := rfl
@[simp] lemma Psi10 : Psi d (true,false) = - (d.alpha false * d.alpha true * conj (d.alpha false) * conj (d.beta true)) := rfl
@[simp] lemma Psi11 : Psi d (true,true) = -(1 - conj (d.alpha false) * d.alpha false * (conj (d.alpha true) * d.alpha true)) := rfl

lemma phi0_c : ∀ x y, hardyPhi d 0 (x, y) = localKet d false true true x * localKet d true true true y := by
  intro x y; rfl
lemma phi1_c : ∀ x y, hardyPhi d 1 (x, y) = localKet d false false false x * localKet d true true false y := by
  intro x y; rfl
lemma phi2_c : ∀ x y, hardyPhi d 2 (x, y) = localKet d false true false x * localKet d true false false y := by
  intro x y; rfl
lemma phi3_c : ∀ x y, hardyPhi d 3 (x, y) = localKet d false false false x * localKet d true false false y := by
  intro x y; rfl
end
section
variable (d : HardyParameters)

lemma alpha_ne (P) : d.alpha P ≠ 0 := by
  intro h; have := d.alpha_pos P; rw [h] at this; simp at this

lemma beta_ne (P) : d.beta P ≠ 0 := by
  intro h
  have h1 := d.normalized P
  have h2 := d.alpha_lt_one P
  rw [h] at h1
  simp at h1
  rcases h1 with h1 | h1 <;> linarith [norm_nonneg (d.alpha P)]

lemma inner_phi0 (v : EuclideanSpace ℂ (Bool × Bool)) : inner ℂ (hardyPhi d 0) v =
    d.beta false * d.beta true * v (false,false) - d.beta false * d.alpha true * v (false,true)
    - d.alpha false * d.beta true * v (true,false) + d.alpha false * d.alpha true * v (true,true) := by
  rw [inner_coord]; simp [phi0_c]; ring
lemma inner_phi1 (v : EuclideanSpace ℂ (Bool × Bool)) : inner ℂ (hardyPhi d 1) v =
    conj (d.alpha true) * v (false,false) + conj (d.beta true) * v (false,true) := by
  rw [inner_coord]; simp [phi1_c]
lemma inner_phi2 (v : EuclideanSpace ℂ (Bool × Bool)) : inner ℂ (hardyPhi d 2) v =
    conj (d.alpha false) * v (false,false) + conj (d.beta false) * v (true,false) := by
  rw [inner_coord]; simp [phi2_c]
lemma inner_phi3 (v : EuclideanSpace ℂ (Bool × Bool)) : inner ℂ (hardyPhi d 3) v = v (false,false) := by
  rw [inner_coord]; simp [phi3_c]
end
section
variable (d : HardyParameters)

lemma Psi00_ne : Psi d (false,false) ≠ 0 := by
  have := alpha_ne d false; have := alpha_ne d true
  have h3 := beta_ne d false; have h4 := beta_ne d true
  simp [*]

lemma perp_char (v : EuclideanSpace ℂ (Bool × Bool))
    (h0 : inner ℂ (hardyPhi d 0) v = 0) (h1 : inner ℂ (hardyPhi d 1) v = 0)
    (h2 : inner ℂ (hardyPhi d 2) v = 0) : ∃ c : ℂ, ∀ p, v p = c * Psi d p := by
  rw [inner_phi0] at h0; rw [inner_phi1] at h1; rw [inner_phi2] at h2
  have hne := Psi00_ne d
  have hA := hn d false
  have hB := hn d true
  refine ⟨v (false,false) / Psi d (false,false), ?_⟩
  rintro ⟨x, y⟩
  cases x <;> cases y
  · rw [div_mul_cancel₀ _ hne]
  · rw [div_mul_eq_mul_div, eq_div_iff hne]
    simp
    linear_combination (d.alpha false * d.alpha true * conj (d.beta false)) * h1
  · rw [div_mul_eq_mul_div, eq_div_iff hne]
    simp
    linear_combination (d.alpha false * d.alpha true * conj (d.beta true)) * h2
  · rw [div_mul_eq_mul_div, eq_div_iff hne]
    simp
    linear_combination (conj (d.beta false) * conj (d.beta true)) * h0
      + (conj (d.beta false) * d.beta false * d.alpha true) * h1
      + (conj (d.beta true) * d.beta true * d.alpha false) * h2
      - (v (false,false) * (conj (d.alpha true) * d.alpha true + conj (d.beta true) * d.beta true)) * hA
      - v (false,false) * hB

lemma Psi_perp0 : inner ℂ (hardyPhi d 0) (Psi d) = 0 := by
  rw [inner_phi0]; simp
  have hA := hn d false
  have hB := hn d true
  linear_combination (d.alpha false * d.alpha true * (conj (d.alpha true) * d.alpha true + conj (d.beta true) * d.beta true)) * hA + (d.alpha false * d.alpha true) * hB

lemma Psi_perp1 : inner ℂ (hardyPhi d 1) (Psi d) = 0 := by
  rw [inner_phi1]; simp; ring

lemma Psi_perp2 : inner ℂ (hardyPhi d 2) (Psi d) = 0 := by
  rw [inner_phi2]; simp; ring

lemma Psi_phi3 : inner ℂ (hardyPhi d 3) (Psi d) ≠ 0 := by
  rw [inner_phi3]; exact Psi00_ne d
end
section gs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma inner_one_of_norm {u : E} (h : ‖u‖ = 1) : inner ℂ u u = 1 := by
  rw [inner_self_eq_norm_sq_to_K, h]; simp

lemma norm_of_inner_one {u : E} (h : inner ℂ u u = 1) : ‖u‖ = 1 := by
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h
  have : ‖u‖ ^ 2 = 1 := Complex.ofReal_eq_one.mp h2
  have h0 := norm_nonneg u
  nlinarith

lemma sq_of_inner {x : E} {z : ℂ} (h : inner ℂ x x = z) : ‖x‖ ^ 2 = z.re := by
  rw [inner_self_eq_norm_sq_to_K] at h
  have h2 : ((‖x‖ ^ 2 : ℝ) : ℂ) = z := by push_cast; exact h
  rw [← h2, Complex.ofReal_re]

/-- three-vector Gram-Schmidt step: residual and its norm -/
lemma res3 (u0 u1 u2 v : E)
    (h00 : inner ℂ u0 u0 = 1) (h11 : inner ℂ u1 u1 = 1) (h22 : inner ℂ u2 u2 = 1)
    (h01 : inner ℂ u0 u1 = 0) (h02 : inner ℂ u0 u2 = 0) (h12 : inner ℂ u1 u2 = 0) :
    let r := v - (inner ℂ u0 v • u0 + (inner ℂ u1 v • u1 + inner ℂ u2 v • u2))
    inner ℂ u0 r = 0 ∧ inner ℂ u1 r = 0 ∧ inner ℂ u2 r = 0 ∧
    inner ℂ r r = inner ℂ v v - (conj (inner ℂ u0 v) * inner ℂ u0 v + conj (inner ℂ u1 v) * inner ℂ u1 v
      + conj (inner ℂ u2 v) * inner ℂ u2 v) := by
  intro r
  have h10 : inner ℂ u1 u0 = 0 := by rw [← inner_conj_symm, h01]; simp
  have h20 : inner ℂ u2 u0 = 0 := by rw [← inner_conj_symm, h02]; simp
  have h21 : inner ℂ u2 u1 = 0 := by rw [← inner_conj_symm, h12]; simp
  have e0 : inner ℂ u0 r = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, h00, h01, h02]; ring
  have e1 : inner ℂ u1 r = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, h11, h10, h12]; ring
  have e2 : inner ℂ u2 r = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, h22, h20, h21]; ring
  refine ⟨e0, e1, e2, ?_⟩
  have f0 : inner ℂ r u0 = 0 := by rw [← inner_conj_symm, e0]; simp
  have f1 : inner ℂ r u1 = 0 := by rw [← inner_conj_symm, e1]; simp
  have f2 : inner ℂ r u2 = 0 := by rw [← inner_conj_symm, e2]; simp
  have : inner ℂ r r = inner ℂ r v := by
    calc inner ℂ r r = inner ℂ r (v - (inner ℂ u0 v • u0 + (inner ℂ u1 v • u1 + inner ℂ u2 v • u2))) := rfl
      _ = inner ℂ r v := by
        rw [inner_sub_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, f0, f1, f2]; ring
  rw [this]
  simp only [r, inner_sub_left, inner_add_left, inner_smul_left]
  ring
end gs
section gs2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma res1 (u0 v : E) (h00 : inner ℂ u0 u0 = 1) :
    let r := v - inner ℂ u0 v • u0
    inner ℂ u0 r = 0 ∧ inner ℂ r r = inner ℂ v v - conj (inner ℂ u0 v) * inner ℂ u0 v := by
  intro r
  have e0 : inner ℂ u0 r = 0 := by
    simp only [r, inner_sub_right, inner_smul_right, h00]; ring
  refine ⟨e0, ?_⟩
  have f0 : inner ℂ r u0 = 0 := by rw [← inner_conj_symm, e0]; simp
  have : inner ℂ r r = inner ℂ r v := by
    calc inner ℂ r r = inner ℂ r (v - inner ℂ u0 v • u0) := rfl
      _ = inner ℂ r v := by
        rw [inner_sub_right, inner_smul_right, f0]; ring
  rw [this]
  simp only [r, inner_sub_left, inner_smul_left]

lemma res2 (u0 u1 v : E)
    (h00 : inner ℂ u0 u0 = 1) (h11 : inner ℂ u1 u1 = 1) (h01 : inner ℂ u0 u1 = 0) :
    let r := v - (inner ℂ u0 v • u0 + inner ℂ u1 v • u1)
    inner ℂ u0 r = 0 ∧ inner ℂ u1 r = 0 ∧
    inner ℂ r r = inner ℂ v v - (conj (inner ℂ u0 v) * inner ℂ u0 v + conj (inner ℂ u1 v) * inner ℂ u1 v) := by
  intro r
  have h10 : inner ℂ u1 u0 = 0 := by rw [← inner_conj_symm, h01]; simp
  have e0 : inner ℂ u0 r = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, h00, h01]; ring
  have e1 : inner ℂ u1 r = 0 := by
    simp only [r, inner_sub_right, inner_add_right, inner_smul_right, h11, h10]; ring
  refine ⟨e0, e1, ?_⟩
  have f0 : inner ℂ r u0 = 0 := by rw [← inner_conj_symm, e0]; simp
  have f1 : inner ℂ r u1 = 0 := by rw [← inner_conj_symm, e1]; simp
  have : inner ℂ r r = inner ℂ r v := by
    calc inner ℂ r r = inner ℂ r (v - (inner ℂ u0 v • u0 + inner ℂ u1 v • u1)) := rfl
      _ = inner ℂ r v := by
        rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, f0, f1]; ring
  rw [this]
  simp only [r, inner_sub_left, inner_add_left, inner_smul_left]

/-- scaling a residual by the inverse square root of its squared norm gives a unit vector -/
lemma unit_smul (r : E) (D : ℝ) (hD : 0 < D) (hr : ‖r‖ ^ 2 = D) :
    ‖((Real.sqrt D : ℝ) : ℂ)⁻¹ • r‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have : ‖r‖ = Real.sqrt D := by rw [← hr, Real.sqrt_sq (norm_nonneg _)]
  rw [this]
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hD).ne'
end gs2
section chain
abbrev E4 := EuclideanSpace ℂ (Bool × Bool)

lemma gsStep1 (u v : E4) : gsStep [u] v =
    ((Real.sqrt (1 - ‖inner ℂ u v‖ ^ 2) : ℝ) : ℂ)⁻¹ • (v - inner ℂ u v • u) := by
  simp [gsStep, gsDenominatorSq, gsResidual]

lemma gsStep2 (u0 u1 v : E4) : gsStep [u0, u1] v =
    ((Real.sqrt (1 - (‖inner ℂ u0 v‖ ^ 2 + ‖inner ℂ u1 v‖ ^ 2)) : ℝ) : ℂ)⁻¹ •
      (v - (inner ℂ u0 v • u0 + inner ℂ u1 v • u1)) := by
  simp [gsStep, gsDenominatorSq, gsResidual]

lemma gsStep3 (u0 u1 u2 v : E4) : gsStep [u0, u1, u2] v =
    ((Real.sqrt (1 - (‖inner ℂ u0 v‖ ^ 2 + (‖inner ℂ u1 v‖ ^ 2 + ‖inner ℂ u2 v‖ ^ 2))) : ℝ) : ℂ)⁻¹ •
      (v - (inner ℂ u0 v • u0 + (inner ℂ u1 v • u1 + inner ℂ u2 v • u2))) := by
  simp [gsStep, gsDenominatorSq, gsResidual]

lemma cc_norm (z : ℂ) : conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']; push_cast; ring

lemma chain (p0 p1 p2 p3 w1 w2 w3 : E4) (n0 : ‖p0‖ = 1) (n1 : ‖p1‖ = 1) (n2 : ‖p2‖ = 1)
    (n3 : ‖p3‖ = 1)
    (a10 : inner ℂ w1 p0 = 0) (a11 : inner ℂ w1 p1 ≠ 0)
    (a20 : inner ℂ w2 p0 = 0) (a21 : inner ℂ w2 p1 = 0) (a22 : inner ℂ w2 p2 ≠ 0)
    (a30 : inner ℂ w3 p0 = 0) (a31 : inner ℂ w3 p1 = 0) (a32 : inner ℂ w3 p2 = 0)
    (a33 : inner ℂ w3 p3 ≠ 0) :
    let v1 := gsStep [p0] p1
    let v2 := gsStep [p0, v1] p2
    let v3 := gsStep [p0, v1, v2] p3
    ‖v1‖ = 1 ∧ ‖v2‖ = 1 ∧ ‖v3‖ = 1 ∧ 0 < gsDenominatorSq [p0] p1 ∧
    0 < gsDenominatorSq [p0, v1] p2 ∧ 0 < gsDenominatorSq [p0, v1, v2] p3 ∧
    inner ℂ p0 v3 = 0 ∧ inner ℂ p1 v3 = 0 ∧ inner ℂ p2 v3 = 0 := by
  intro v1 v2 v3
  have h00 := inner_one_of_norm n0
  have h33 := inner_one_of_norm n3
  -- step 1
  obtain ⟨e1a, e1b⟩ := res1 p0 p1 h00
  set c0 := inner ℂ p0 p1 with hc0
  set r1 := p1 - c0 • p0 with hr1
  have hr1n : ‖r1‖ ^ 2 = 1 - ‖c0‖ ^ 2 := by
    have := sq_of_inner e1b
    rw [this, inner_one_of_norm n1, cc_norm]; simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.add_re]
  have hwr1 : inner ℂ w1 r1 ≠ 0 := by
    rw [hr1, inner_sub_right, inner_smul_right, a10]; simpa using a11
  have hr1pos : 0 < ‖r1‖ ^ 2 := by
    have : r1 ≠ 0 := fun h => hwr1 (by rw [h]; simp)
    positivity
  have D1pos : 0 < 1 - ‖c0‖ ^ 2 := by rw [← hr1n]; exact hr1pos
  have hv1 : v1 = ((Real.sqrt (1 - ‖c0‖ ^ 2) : ℝ) : ℂ)⁻¹ • r1 := gsStep1 p0 p1
  have nv1 : ‖v1‖ = 1 := by rw [hv1]; exact unit_smul r1 _ D1pos hr1n
  have s1ne : ((Real.sqrt (1 - ‖c0‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr D1pos).ne'
  have hv1p0 : inner ℂ p0 v1 = 0 := by rw [hv1, inner_smul_right, e1a]; simp
  have hw2v1 : inner ℂ w2 v1 = 0 := by
    rw [hv1, inner_smul_right, hr1, inner_sub_right, inner_smul_right, a20, a21]; simp
  have hw3v1 : inner ℂ w3 v1 = 0 := by
    rw [hv1, inner_smul_right, hr1, inner_sub_right, inner_smul_right, a30, a31]; simp
  have hp1 : p1 = ((Real.sqrt (1 - ‖c0‖ ^ 2) : ℝ) : ℂ) • v1 + c0 • p0 := by
    rw [hv1, smul_smul, mul_inv_cancel₀ s1ne, one_smul, hr1]; abel
  -- step 2
  have h11 := inner_one_of_norm nv1
  have h01 : inner ℂ p0 v1 = 0 := hv1p0
  obtain ⟨e2a, e2b, e2c⟩ := res2 p0 v1 p2 h00 h11 h01
  set c1 := inner ℂ p0 p2 with hc1
  set c2 := inner ℂ v1 p2 with hc2
  set r2 := p2 - (c1 • p0 + c2 • v1) with hr2
  have hr2n : ‖r2‖ ^ 2 = 1 - (‖c1‖ ^ 2 + ‖c2‖ ^ 2) := by
    have := sq_of_inner e2c
    rw [this, inner_one_of_norm n2, cc_norm, cc_norm]; simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.add_re]
  have hwr2 : inner ℂ w2 r2 ≠ 0 := by
    rw [hr2, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right, a20, hw2v1]
    simpa using a22
  have hr2pos : 0 < ‖r2‖ ^ 2 := by
    have : r2 ≠ 0 := fun h => hwr2 (by rw [h]; simp)
    positivity
  have D2pos : 0 < 1 - (‖c1‖ ^ 2 + ‖c2‖ ^ 2) := by rw [← hr2n]; exact hr2pos
  have hv2 : v2 = ((Real.sqrt (1 - (‖c1‖ ^ 2 + ‖c2‖ ^ 2)) : ℝ) : ℂ)⁻¹ • r2 := gsStep2 p0 v1 p2
  have nv2 : ‖v2‖ = 1 := by rw [hv2]; exact unit_smul r2 _ D2pos hr2n
  have s2ne : ((Real.sqrt (1 - (‖c1‖ ^ 2 + ‖c2‖ ^ 2)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr D2pos).ne'
  have hv2p0 : inner ℂ p0 v2 = 0 := by rw [hv2, inner_smul_right, e2a]; simp
  have hv2v1 : inner ℂ v1 v2 = 0 := by rw [hv2, inner_smul_right, e2b]; simp
  have hw3v2 : inner ℂ w3 v2 = 0 := by
    rw [hv2, inner_smul_right, hr2, inner_sub_right, inner_add_right, inner_smul_right,
      inner_smul_right, a30, hw3v1, a32]; simp
  have hp2 : p2 = ((Real.sqrt (1 - (‖c1‖ ^ 2 + ‖c2‖ ^ 2)) : ℝ) : ℂ) • v2 + (c1 • p0 + c2 • v1) := by
    rw [hv2, smul_smul, mul_inv_cancel₀ s2ne, one_smul, hr2]; abel
  -- step 3
  have h22 := inner_one_of_norm nv2
  obtain ⟨e3a, e3b, e3c, e3d⟩ := res3 p0 v1 v2 p3 h00 h11 h22 h01 hv2p0 hv2v1
  set d0 := inner ℂ p0 p3 with hd0
  set d1 := inner ℂ v1 p3 with hd1
  set d2 := inner ℂ v2 p3 with hd2
  set r3 := p3 - (d0 • p0 + (d1 • v1 + d2 • v2)) with hr3
  have hr3n : ‖r3‖ ^ 2 = 1 - (‖d0‖ ^ 2 + (‖d1‖ ^ 2 + ‖d2‖ ^ 2)) := by
    have := sq_of_inner e3d
    rw [this, h33, cc_norm, cc_norm, cc_norm]; simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.add_re]; ring
  have hwr3 : inner ℂ w3 r3 ≠ 0 := by
    rw [hr3, inner_sub_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, a30, hw3v1, hw3v2]
    simpa using a33
  have hr3pos : 0 < ‖r3‖ ^ 2 := by
    have : r3 ≠ 0 := fun h => hwr3 (by rw [h]; simp)
    positivity
  have D3pos : 0 < 1 - (‖d0‖ ^ 2 + (‖d1‖ ^ 2 + ‖d2‖ ^ 2)) := by rw [← hr3n]; exact hr3pos
  have hv3 : v3 = ((Real.sqrt (1 - (‖d0‖ ^ 2 + (‖d1‖ ^ 2 + ‖d2‖ ^ 2))) : ℝ) : ℂ)⁻¹ • r3 :=
    gsStep3 p0 v1 v2 p3
  have nv3 : ‖v3‖ = 1 := by rw [hv3]; exact unit_smul r3 _ D3pos hr3n
  have hv3p0 : inner ℂ p0 v3 = 0 := by rw [hv3, inner_smul_right, e3a]; simp
  have hv3v1 : inner ℂ v1 v3 = 0 := by rw [hv3, inner_smul_right, e3b]; simp
  have hv3v2 : inner ℂ v2 v3 = 0 := by rw [hv3, inner_smul_right, e3c]; simp
  refine ⟨nv1, nv2, nv3, ?_, ?_, ?_, hv3p0, ?_, ?_⟩
  · simp only [gsDenominatorSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith
  · simp only [gsDenominatorSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith
  · simp only [gsDenominatorSq, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; linarith
  · rw [hp1, inner_add_left, inner_smul_left, inner_smul_left, hv3v1, hv3p0]; simp
  · rw [hp2, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
      hv3v2, hv3v1, hv3p0]; simp
end chain
section gsd
variable (d : HardyParameters)

lemma phi_unit (i : Fin 4) : ‖hardyPhi d i‖ = 1 := by
  apply norm_of_inner_one
  have hA := hn d false
  have hB := hn d true
  fin_cases i
  · rw [inner_coord]; simp [phi0_c]
    linear_combination (conj (d.alpha true) * d.alpha true + conj (d.beta true) * d.beta true) * hA + hB
  · rw [inner_coord]; simp [phi1_c]
    linear_combination hB
  · rw [inner_coord]; simp [phi2_c]
    linear_combination hA
  · rw [inner_coord]; simp [phi3_c]

noncomputable def w1 : E4 := tensorVec (localKet d false true true) (localKet d true true false)
noncomputable def w2 : E4 := tensorVec (localKet d false true false) (localKet d true true true)

lemma w1_0 : inner ℂ (w1 d) (hardyPhi d 0) = 0 := by
  rw [inner_coord]; simp [phi0_c, w1, tensorVec]
  have hB := hn d true
  linear_combination (d.beta false * d.beta true * d.alpha true * 0) * hB
lemma w1_1 : inner ℂ (w1 d) (hardyPhi d 1) = d.beta false := by
  have hB := hn d true
  rw [inner_coord]; simp [phi1_c, w1, tensorVec]
  linear_combination (d.beta false) * hB
lemma w2_0 : inner ℂ (w2 d) (hardyPhi d 0) = 0 := by
  rw [inner_coord]; simp [phi0_c, w2, tensorVec]; ring
lemma w2_1 : inner ℂ (w2 d) (hardyPhi d 1) = 0 := by
  rw [inner_coord]; simp [phi1_c, w2, tensorVec]; ring
lemma w2_2 : inner ℂ (w2 d) (hardyPhi d 2) = d.beta true := by
  have hA := hn d false
  rw [inner_coord]; simp [phi2_c, w2, tensorVec]
  linear_combination (d.beta true) * hA
end gsd
section gsd2
variable (d : HardyParameters)

lemma hardy_chain :
    (∀ i : Fin 4, ‖hardyGS d i‖ = 1) ∧
    (∀ i : Fin 3, 0 < gsDenominatorSq ((List.ofFn (hardyGS d)).take (i.val + 1)) (hardyPhi d i.succ)) ∧
    inner ℂ (hardyPhi d 0) (psiH d) = 0 ∧ inner ℂ (hardyPhi d 1) (psiH d) = 0 ∧
    inner ℂ (hardyPhi d 2) (psiH d) = 0 := by
  have hb := beta_ne d
  obtain ⟨n1, n2, n3, D1, D2, D3, i0, i1, i2⟩ := chain (hardyPhi d 0) (hardyPhi d 1) (hardyPhi d 2)
    (hardyPhi d 3) (w1 d) (w2 d) (Psi d) (phi_unit d 0) (phi_unit d 1) (phi_unit d 2) (phi_unit d 3)
    (w1_0 d) (by rw [w1_1]; exact hb false) (w2_0 d) (w2_1 d) (by rw [w2_2]; exact hb true)
    (by rw [← inner_conj_symm, Psi_perp0]; simp) (by rw [← inner_conj_symm, Psi_perp1]; simp)
    (by rw [← inner_conj_symm, Psi_perp2]; simp)
    (fun h => Psi_phi3 d (by rw [← inner_conj_symm, h]; simp))
  have g0 : hardyGS d 0 = hardyPhi d 0 := rfl
  have g1 : hardyGS d 1 = gsStep [hardyPhi d 0] (hardyPhi d 1) := rfl
  have g2 : hardyGS d 2 = gsStep [hardyPhi d 0, gsStep [hardyPhi d 0] (hardyPhi d 1)] (hardyPhi d 2) := rfl
  have g3 : hardyGS d 3 = gsStep [hardyPhi d 0, gsStep [hardyPhi d 0] (hardyPhi d 1),
        gsStep [hardyPhi d 0, gsStep [hardyPhi d 0] (hardyPhi d 1)] (hardyPhi d 2)] (hardyPhi d 3) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact g0 ▸ phi_unit d 0
    · exact g1 ▸ n1
    · exact g2 ▸ n2
    · exact g3 ▸ n3
  · intro i; fin_cases i
    · simpa [List.ofFn_succ, g0] using D1
    · simpa [List.ofFn_succ, g0, g1] using D2
    · simpa [List.ofFn_succ, g0, g1, g2] using D3
  · have hp : psiH d = hardyGS d 3 := rfl
    rw [hp, g3]; exact ⟨i0, i1, i2⟩
end gsd2
section fin
variable (d : HardyParameters)

lemma effectProb_pure (u ψ : E4) :
    effectProb (pureDensity u) (pureDensity ψ) = ‖inner ℂ u ψ‖ ^ 2 := by
  have h : (pureDensity u * pureDensity ψ).trace = inner ℂ u ψ * conj (inner ℂ u ψ) := by
    simp [Matrix.trace, Matrix.mul_apply, pureDensity, Fintype.sum_prod_type, inner_coord]
    ring
  rw [effectProb, h, Complex.mul_conj']
  simp [← Complex.ofReal_pow]

lemma Psi_inner : inner ℂ (Psi d) (Psi d) =
    1 - (conj (d.alpha false) * d.alpha false) * (conj (d.alpha true) * d.alpha true) := by
  rw [inner_coord]
  simp
  have hA := hn d false
  have hB := hn d true
  linear_combination (conj (d.alpha false) * d.alpha false * (conj (d.alpha false) * d.alpha false) *
      0 + (d.alpha false * conj (d.alpha false)) * (d.alpha true * conj (d.alpha true)) *
      (conj (d.alpha true) * d.alpha true + conj (d.beta true) * d.beta true)) * hA
    + (d.alpha false * conj (d.alpha false)) * (d.alpha true * conj (d.alpha true)) * hB

lemma Psi_normsq : ‖Psi d‖ ^ 2 = 1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 := by
  have h : inner ℂ (Psi d) (Psi d) = ((1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 : ℝ) : ℂ) := by
    rw [Psi_inner, cc_norm, cc_norm]; push_cast; ring
  exact (sq_of_inner h).trans (Complex.ofReal_re _)

lemma psiH_eq : ∃ c : ℂ, (∀ p, psiH d p = c * Psi d p) ∧
    ‖c‖ ^ 2 * (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) = 1 := by
  obtain ⟨_, _, h0, h1, h2⟩ := hardy_chain d
  obtain ⟨c, hc⟩ := perp_char d (psiH d) h0 h1 h2
  refine ⟨c, hc, ?_⟩
  have hu : ‖psiH d‖ = 1 := (hardy_chain d).1 3
  have : psiH d = c • Psi d := by ext p; simp [hc p]
  rw [this, norm_smul] at hu
  have h2 : (‖c‖ * ‖Psi d‖) ^ 2 = 1 := by rw [hu]; norm_num
  rw [mul_pow, Psi_normsq] at h2
  exact h2

lemma q_formula :
    hardyBehavior d (pureDensity (psiH d)) false false false false =
    (‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 * (1 - ‖d.alpha false‖ ^ 2) * (1 - ‖d.alpha true‖ ^ 2))
      / (1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2) := by
  obtain ⟨c, hc, hcn⟩ := psiH_eq d
  have hD : 1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 ≠ 0 := by
    intro h; rw [h] at hcn; simp at hcn
  have e : hardyBehavior d (pureDensity (psiH d)) false false false false = ‖psiH d (false, false)‖ ^ 2 := by
    show effectProb (pureDensity (hardyPhi d 3)) (pureDensity (psiH d)) = _
    rw [effectProb_pure, inner_phi3]
  rw [e, hc, norm_mul, mul_pow, eq_div_iff hD]
  have hb : ∀ P, ‖d.beta P‖ ^ 2 = 1 - ‖d.alpha P‖ ^ 2 := fun P => by
    have := d.normalized P; linarith
  simp only [Psi00, norm_mul, Complex.norm_conj, mul_pow, hb]
  linear_combination (‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 * (1 - ‖d.alpha false‖ ^ 2) * (1 - ‖d.alpha true‖ ^ 2)) * hcn
end fin
open Matrix
open scoped ComplexOrder

section rho
variable (d : HardyParameters)

lemma ker_of_effect (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hρ : ρ.PosSemidef) (φ : E4)
    (h : effectProb (pureDensity φ) ρ = 0) : ρ *ᵥ (WithLp.ofLp φ) = 0 := by
  have ht : (pureDensity φ * ρ).trace = star (WithLp.ofLp φ) ⬝ᵥ (ρ *ᵥ WithLp.ofLp φ) := by
    simp [Matrix.trace, Matrix.mul_apply, pureDensity, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Finset.mul_sum]
    ring
  have hnn := hρ.dotProduct_mulVec_nonneg (WithLp.ofLp φ)
  rw [← ht] at hnn
  have hre : (pureDensity φ * ρ).trace.re = 0 := h
  have him : (pureDensity φ * ρ).trace.im = 0 := by
    have := (Complex.nonneg_iff.mp hnn).2
    exact this.symm
  have hz : (pureDensity φ * ρ).trace = 0 := Complex.ext hre him
  rw [ht] at hz
  exact (hρ.dotProduct_mulVec_zero_iff _).mp hz

lemma col_perp (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ) (hH : ρ.IsHermitian) (φ : E4)
    (h : ρ *ᵥ (WithLp.ofLp φ) = 0) (j : Bool × Bool) :
    inner ℂ φ (WithLp.toLp 2 (fun k => ρ k j) : E4) = 0 := by
  have hj := congrFun h j
  have e : inner ℂ φ (WithLp.toLp 2 (fun k => ρ k j) : E4) =
      conj ((ρ *ᵥ (WithLp.ofLp φ)) j) := by
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, PiLp.inner_apply, WithLp.ofLp_toLp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : ρ k j = conj (ρ j k) := (hH.apply k j).symm
    rw [this]
    simp [mul_comm]
  rw [e, hj]; simp
end rho

section main
variable (d : HardyParameters)

lemma rho_main (ρ : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hρ : IsDensityMatrix ρ) (hH : HardyConditions (hardyBehavior d ρ)) :
    ρ = pureDensity (psiH d) := by
  obtain ⟨hps, htr⟩ := hρ
  obtain ⟨_, h10, h01, h11⟩ := hH
  have k0 : ρ *ᵥ WithLp.ofLp (hardyPhi d 0) = 0 := ker_of_effect ρ hps _ h11
  have k1 : ρ *ᵥ WithLp.ofLp (hardyPhi d 1) = 0 := ker_of_effect ρ hps _ h01
  have k2 : ρ *ᵥ WithLp.ofLp (hardyPhi d 2) = 0 := ker_of_effect ρ hps _ h10
  have hc : ∀ j, ∃ c : ℂ, ∀ k, ρ k j = c * Psi d k := fun j =>
    perp_char d (WithLp.toLp 2 (fun k => ρ k j)) (col_perp ρ hps.1 _ k0 j) (col_perp ρ hps.1 _ k1 j)
      (col_perp ρ hps.1 _ k2 j)
  choose c hc using hc
  have hne := Psi00_ne d
  have herm : ∀ k j, ρ k j = conj (ρ j k) := fun k j => (hps.1.apply k j).symm
  set κ := conj (c (false, false)) / Psi d (false, false) with hκ
  have hρκ : ∀ k j, ρ k j = κ * (Psi d k * conj (Psi d j)) := by
    intro k j
    have e1 : c j * Psi d (false, false) = conj (c (false, false)) * conj (Psi d j) := by
      have : c j * Psi d (false, false) = conj (c (false, false) * Psi d j) := by
        calc c j * Psi d (false, false) = ρ (false, false) j := (hc j (false, false)).symm
          _ = conj (ρ j (false, false)) := herm _ _
          _ = _ := by rw [hc (false, false) j]
      rw [this, map_mul]
    have e2 : c j = κ * conj (Psi d j) := by
      rw [hκ, div_mul_eq_mul_div, eq_div_iff hne]; exact e1
    rw [hc j k, e2]; ring
  obtain ⟨c0, hc0, hcn⟩ := psiH_eq d
  have hD : 1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 ≠ 0 := by
    intro h; rw [h] at hcn; simp at hcn
  have hDC : ((1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD
  have htr' : κ * ((1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h1 : inner ℂ (Psi d) (Psi d) = ((1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 : ℝ) : ℂ) := by
      rw [Psi_inner, cc_norm, cc_norm]; push_cast; ring
    rw [← h1, inner_coord]
    have : ρ.trace = 1 := htr
    rw [← this]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fintype.sum_bool, hρκ]
    ring
  have hm : ((‖c0‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast hcn
  have hκm : κ = ((‖c0‖ ^ 2 : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hDC; rw [htr', hm]
  ext k j
  rw [hρκ, hκm, pureDensity]
  simp only [Matrix.of_apply, hc0, map_mul]
  rw [← cc_norm c0]
  ring
end main
section goal
variable (d : HardyParameters)

lemma mem_perp_iff (x : E4) : x ∈ (hardySpan d)ᗮ ↔
    inner ℂ (hardyPhi d 0) x = 0 ∧ inner ℂ (hardyPhi d 1) x = 0 ∧ inner ℂ (hardyPhi d 2) x = 0 := by
  rw [Submodule.mem_orthogonal']
  have sw : ∀ u : E4, inner ℂ x u = 0 ↔ inner ℂ u x = 0 := fun u => ⟨fun h => by rw [← inner_conj_symm, h]; simp, fun h => by rw [← inner_conj_symm, h]; simp⟩
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · exact (sw _).mp (h _ (Submodule.subset_span ⟨(0 : Fin 3), rfl⟩))
    · exact (sw _).mp (h _ (Submodule.subset_span ⟨(1 : Fin 3), rfl⟩))
    · exact (sw _).mp (h _ (Submodule.subset_span ⟨(2 : Fin 3), rfl⟩))
  · rintro ⟨h0, h1, h2⟩
    have : hardySpan d ≤ LinearMap.ker (innerSL ℂ x).toLinearMap := by
      unfold hardySpan
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
      fin_cases i
      · exact (sw _).mpr h0
      · exact (sw _).mpr h1
      · exact (sw _).mpr h2
    intro u hu
    have := this hu
    simpa using this

lemma perp_eq : (hardySpan d)ᗮ = ℂ ∙ Psi d := by
  ext x
  rw [mem_perp_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨c, hc⟩ := perp_char d x h0 h1 h2
    exact ⟨c, by ext p; simp [hc p]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [inner_smul_right, Psi_perp0]; simp
    · rw [inner_smul_right, Psi_perp1]; simp
    · rw [inner_smul_right, Psi_perp2]; simp

lemma Psi_ne : Psi d ≠ 0 := by
  intro h
  apply Psi00_ne d
  rw [h]; rfl

lemma finrank_perp : Module.finrank ℂ ((hardySpan d)ᗮ) = 1 := by
  rw [perp_eq]
  exact finrank_span_singleton (Psi_ne d)

lemma pure_density (ψ : E4) (h : ‖ψ‖ = 1) : IsDensityMatrix (pureDensity ψ) := by
  refine ⟨?_, ?_⟩
  · have := Matrix.posSemidef_vecMulVec_self_star (WithLp.ofLp ψ)
    have e : pureDensity ψ = Matrix.vecMulVec (WithLp.ofLp ψ) (star (WithLp.ofLp ψ)) := by
      ext a b; simp [pureDensity, Matrix.vecMulVec]
    rw [e]; exact this
  · have : (pureDensity ψ).trace = inner ℂ ψ ψ := by
      rw [inner_coord]
      simp [Matrix.trace, pureDensity, Fintype.sum_prod_type]
      ring
    rw [this]; exact inner_one_of_norm h

lemma hardy_cond : HardyConditions (hardyBehavior d (pureDensity (psiH d))) := by
  obtain ⟨_, _, h0, h1, h2⟩ := hardy_chain d
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [q_formula]
    obtain ⟨c, _, hcn⟩ := psiH_eq d
    have ha1 := d.alpha_lt_one false
    have ha2 := d.alpha_lt_one true
    have hp1 := d.alpha_pos false
    have hp2 := d.alpha_pos true
    have hx1 : ‖d.alpha false‖ ^ 2 < 1 := by nlinarith
    have hy1 : ‖d.alpha true‖ ^ 2 < 1 := by nlinarith
    have hD : 0 < 1 - ‖d.alpha false‖ ^ 2 * ‖d.alpha true‖ ^ 2 := by
      by_contra h; have h := not_lt.mp h; nlinarith [sq_nonneg ‖c‖]
    apply div_pos _ hD
    have := mul_pos (pow_pos hp1 2) (pow_pos hp2 2)
    have := mul_pos (sub_pos.mpr hx1) (sub_pos.mpr hy1)
    nlinarith [mul_pos (mul_pos (pow_pos hp1 2) (pow_pos hp2 2)) (sub_pos.mpr hx1)]
  · show effectProb (pureDensity (hardyPhi d 2)) (pureDensity (psiH d)) = 0
    rw [effectProb_pure, h2]; simp
  · show effectProb (pureDensity (hardyPhi d 1)) (pureDensity (psiH d)) = 0
    rw [effectProb_pure, h1]; simp
  · show effectProb (pureDensity (hardyPhi d 0)) (pureDensity (psiH d)) = 0
    rw [effectProb_pure, h0]; simp

lemma not_product : ¬ ∃ u v : EuclideanSpace ℂ Bool, psiH d = tensorVec u v := by
  rintro ⟨u, v, h⟩
  obtain ⟨c, hc, hcn⟩ := psiH_eq d
  have hcne : c ≠ 0 := by
    rintro rfl; simp at hcn
  have e : psiH d (false, false) * psiH d (true, true) = psiH d (false, true) * psiH d (true, false) := by
    rw [h]; simp [tensorVec]; ring
  rw [hc, hc, hc, hc] at e
  simp only [Psi00, Psi01, Psi10, Psi11] at e
  have : c ^ 2 * (d.alpha false * d.alpha true * conj (d.beta false) * conj (d.beta true)) = 0 := by
    linear_combination (-1 : ℂ) * e
  have hne := Psi00_ne d
  simp only [Psi00] at hne
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hcne (pow_eq_zero_iff (two_ne_zero) |>.mp h1)
  · exact hne h1
end goal

theorem solution (d : HardyParameters) :
    Module.finrank ℂ ((hardySpan d)ᗮ) = 1 ∧
    (∀ i : Fin 4, IsState (hardyGS d i)) ∧
    (∀ i : Fin 3, 0 < gsDenominatorSq
      ((List.ofFn (hardyGS d)).take (i.val + 1)) (hardyPhi d i.succ)) ∧
    IsDensityMatrix (pureDensity (psiH d)) ∧
    HardyConditions (hardyBehavior d (pureDensity (psiH d))) ∧
    (¬ ∃ u v : EuclideanSpace ℂ Bool, psiH d = tensorVec u v) ∧
    (∀ rho : Matrix (Bool × Bool) (Bool × Bool) ℂ,
      IsDensityMatrix rho → HardyConditions (hardyBehavior d rho) →
        rho = pureDensity (psiH d)) :=
  ⟨finrank_perp d, (hardy_chain d).1, (hardy_chain d).2.1, pure_density _ ((hardy_chain d).1 3),
    hardy_cond d, not_product d, fun rho h1 h2 => rho_main d rho h1 h2⟩
