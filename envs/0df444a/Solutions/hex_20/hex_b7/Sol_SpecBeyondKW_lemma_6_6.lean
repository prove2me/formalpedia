-- Prove2me | solution 1 for SpecBeyondKW.lemma_6_6
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T19:27:00.477993+00:00
-- url     : https://prove2.me/submissions/917d1e16-a7f5-47f7-9c4d-d19cd2c781b9

import Mathlib
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Definitions.hex_7f.hex_f9.Def_SpecBeyondKW_Bures

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder
open SpecBeyondKW MixedCloning.Optimal

/- Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1, Lemma 6.6,
pp. 50–52. Prove2Me statement by Iris Ye.
Reuses and adapts our accepted proofs of Lemma 6.8
(e99d86f7-a5fc-47df-8efe-ec2a5d5dc701), Lemma 6.9
(672f069c-e62f-4480-bea1-27f18bf7fbf9) and Lemma 5.4
(9dfac720-ff76-4ee8-a0da-27925849a8a1).
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under
Alexander Richard Towell's direction. -/

namespace KB

/-- The root multiset retains the algebraic multiplicities of all eigenvalues. -/
theorem trace_cfc_roots {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = (A.charpoly.roots.map fun z => (f z.re : ℂ)).sum := by
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, h.eigenvectorUnitary.property.1, one_mul,
    Matrix.trace_diagonal, Finset.sum_eq_multiset_sum,
    h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp [Function.comp_def]

theorem sqrt_exchange {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (cfc Real.sqrt (M * Mᴴ)).trace = (cfc Real.sqrt (Mᴴ * M)).trace := by
  rw [trace_cfc_roots (isHermitian_mul_conjTranspose_self M),
    trace_cfc_roots (isHermitian_conjTranspose_mul_self M), Matrix.charpoly_mul_comm]

end KB

/- Expected increment: exhibit a positive transport matrix on the support of a
   possibly singular positive semidefinite matrix under kernel containment. -/

namespace KB
open scoped MatrixOrder

private theorem kernel_factor {d : ℕ} {ρ σ P : Matrix (Fin d) (Fin d) ℂ}
    (hk : ∀ x : Fin d → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0)
    (hp : σ * P = σ) : ρ * P = ρ := by
  ext i j
  let x : Fin d → ℂ := Pi.single j 1
  have hx := hk (P *ᵥ x - x) (by rw [mulVec_sub, mulVec_mulVec, hp, sub_self])
  rw [mulVec_sub, mulVec_mulVec] at hx
  have hc := sub_eq_zero.mp hx
  unfold x at hc
  rw [mulVec_single_one, mulVec_single_one] at hc
  exact congrFun hc i

private theorem support_psd {d : ℕ} {M P : Matrix (Fin d) (Fin d) ℂ}
    (h : M.PosSemidef) (hp : P * (M * M) = M * M) : P*M = M := by
  have hz : (P-1)*M * ((P-1)*M)ᴴ = 0 := by
    rw [conjTranspose_mul, h.isHermitian.eq, ← mul_assoc, mul_assoc (P-1) M M,
      sub_mul, hp, one_mul, sub_self, zero_mul]
  have : (P-1)*M = 0 := Matrix.self_mul_conjTranspose_eq_zero.mp hz
  rwa [sub_mul, one_mul, sub_eq_zero] at this

private theorem support_inv {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ)
    (hs : S.PosSemidef) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ, U.IsHermitian ∧ S*U = U*S ∧ S*U*S = S := by
  have hfin : (spectrum ℝ S).Finite := by
    rw [hs.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  let f := fun x : ℝ => x⁻¹
  have hself := hs.isHermitian.isSelfAdjoint
  have hid : cfc (fun x : ℝ => x) S = S := cfc_id ℝ S hself
  have hL : cfc (fun x : ℝ => x * f x) S = S * cfc f S := by
    rw [cfc_mul (fun x => x) f S (hfin.continuousOn _) (hfin.continuousOn _), hid]
  have hR : cfc (fun x : ℝ => f x * x) S = cfc f S * S := by
    rw [cfc_mul f (fun x => x) S (hfin.continuousOn _) (hfin.continuousOn _), hid]
  refine ⟨cfc f S, cfc_predicate f S, ?_, ?_⟩
  · rw [← hL, ← hR]
    exact cfc_congr (fun x _ => mul_comm ..)
  · calc
      S * cfc f S * S = cfc (fun x : ℝ => x * f x) S * cfc (fun x : ℝ => x) S := by
        rw [hL, hid]
      _ = cfc (fun x : ℝ => x * f x * x) S :=
        (cfc_mul _ _ S (hfin.continuousOn _) (hfin.continuousOn _)).symm
      _ = cfc (fun x : ℝ => x) S := cfc_congr fun x _ => mul_inv_mul_cancel x
      _ = S := hid

theorem transport {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hk : ∀ x : Fin d → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0) :
    ∃ T : Matrix (Fin d) (Fin d) ℂ, T.PosSemidef ∧ T * σ * T = ρ := by
  let S := CFC.sqrt σ
  have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs2 : S*S = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  obtain ⟨U, hu, hcomm, hsu⟩ := support_inv S hs
  let P := S*U
  have hp : P.IsHermitian := by
    change (S*U)ᴴ = S*U
    rw [conjTranspose_mul, hu.eq, hs.isHermitian.eq, hcomm]
  have hsp : S*P = S := by
    unfold P
    rw [hcomm, ← mul_assoc, hsu]
  have hσp : σ*P = σ := by
    calc
      σ*P = S*S*P := by rw [hs2]
      _ = S*S := by rw [mul_assoc, hsp]
      _ = σ := hs2
  have hρp := kernel_factor hk hσp
  have hpρ : P*ρ = ρ := by
    have h := congrArg Matrix.conjTranspose hρp
    rwa [conjTranspose_mul, hp.eq, hρ.isHermitian.eq] at h
  have husu : U * σ * U = P := by
    calc
      U * σ * U = U * (S*S) * U := by rw [hs2]
      _ = S * U := by rw [← mul_assoc, ← hcomm, hsu]
      _ = P := rfl
  let F := CFC.sqrt (S*ρ*S)
  have hq : (S*ρ*S).PosSemidef := by
    simpa only [hs.isHermitian.eq] using hρ.mul_mul_conjTranspose_same S
  have hf : F.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hf2 : F*F = S*ρ*S := CFC.sqrt_mul_sqrt_self _ hq.nonneg
  have hpf : P*F = F := by
    apply support_psd hf
    have hps : P*S = S := hsu
    rw [hf2, ← mul_assoc P, ← mul_assoc P, hps]
  refine ⟨U*F*U, ?_, ?_⟩
  · simpa only [hu.eq] using hf.mul_mul_conjTranspose_same U
  calc
    U*F*U * σ * (U*F*U) = U * (F * ((U*σ*U)*F)) * U := by simp only [mul_assoc]
    _ = U * (S*ρ*S) * U := by rw [husu, hpf, hf2]
    _ = (U*S)*ρ*(S*U) := by simp only [mul_assoc]
    _ = P*ρ*P := by rw [← hcomm]
    _ = ρ := by rw [hpρ, hρp]

end KB

namespace KB

open scoped MatrixOrder

variable {d : ℕ} {ρ σ T H : Matrix (Fin d) (Fin d) ℂ}

private theorem root_cfc (hρ : ρ.PosSemidef) :
    cfc Real.sqrt ρ = CFC.sqrt ρ := by
  rw [CFC.sqrt_eq_real_sqrt _ hρ.nonneg, cfcₙ_eq_cfc]

/-- The positive transport realizes the root fidelity also on a proper support. -/
theorem transport_fidelity (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ht : T.PosSemidef) (he : T * σ * T = ρ) :
    (cfc Real.sqrt (cfc Real.sqrt ρ * σ * cfc Real.sqrt ρ)).trace = (σ * T).trace := by
  let R := CFC.sqrt ρ
  let S := CFC.sqrt σ
  have hr : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hr2 : R * R = ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hs2 : S * S = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have hsts : (S * T * S).PosSemidef := by
    simpa only [hs.isHermitian.eq] using ht.mul_mul_conjTranspose_same S
  have hprod : S * ρ * S = (S * T * S) * (S * T * S) := by
    calc
      S * ρ * S = S * (T * (S * S) * T) * S := by rw [hs2, he]
      _ = _ := by simp only [mul_assoc]
  have hflip := sqrt_exchange (R * S)
  rw [conjTranspose_mul, hr.isHermitian.eq, hs.isHermitian.eq,
    ← mul_assoc (R * S) S R, mul_assoc R S S, hs2, ← mul_assoc (S * R) R S,
    mul_assoc S R R, hr2] at hflip
  have hsr : (S * ρ * S).PosSemidef := by
    simpa only [hs.isHermitian.eq] using hρ.mul_mul_conjTranspose_same S
  rw [root_cfc hρ]
  change (cfc Real.sqrt (R * σ * R)).trace = _
  rw [hflip, root_cfc hsr, hprod, CFC.sqrt_mul_self _ hsts.nonneg,
    trace_mul_cycle, hs2]

private theorem prod_nonneg {B : Matrix (Fin d) (Fin d) ℂ}
    (hσ : σ.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (σ * B).trace.re := by
  let S := CFC.sqrt σ
  have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs2 : S * S = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have hn := (hb.mul_mul_conjTranspose_same S).trace_nonneg
  rw [hs.isHermitian.eq, trace_mul_cycle, hs2] at hn
  exact (Complex.nonneg_iff.mp hn).1

/-- With H = T − I the transport cost is a quadratic form, and the extra
term in the variational lower bound is the trace of σ times H T H. -/
theorem transport_cost (hσ : σ.PosSemidef) (ht : T.PosSemidef)
    (he : T * σ * T = ρ) (hdef : H = T - 1) :
    ρ.trace.re + σ.trace.re - 2 * (σ * T).trace.re = (σ * (H * H)).trace.re ∧
    0 ≤ (σ * (H * H)).trace.re ∧
    (σ * (H * H)).trace.re ≤ ((ρ - σ) * H).trace.re := by
  have hh : H.IsHermitian := hdef.symm ▸ ht.isHermitian.sub isHermitian_one
  have hp : (H * H).PosSemidef := by
    simpa only [hh.eq] using posSemidef_conjTranspose_mul_self H
  refine ⟨?_, prod_nonneg hσ hp, ?_⟩
  · have htr : ρ.trace = (σ * (T * T)).trace := by
      rw [← he, mul_assoc, trace_mul_comm T, mul_assoc]
    have hid : σ * (H * H) = σ * (T * T) + σ - σ * T - σ * T := by
      rw [hdef]
      noncomm_ring
    rw [htr, hid, trace_sub, trace_sub, trace_add, Complex.sub_re, Complex.sub_re,
      Complex.add_re]
    ring
  · have htr : (ρ * H).trace = (σ * (T * H * T)).trace := by
      rw [← he, mul_assoc T σ, mul_assoc T, trace_mul_comm T]
      simp only [mul_assoc]
    have hid : σ * (T * H * T) - σ * H = σ * (H * H) + σ * (H * T * H) := by
      rw [hdef]
      noncomm_ring
    have hp' : (H * T * H).PosSemidef := by
      simpa only [hh.eq] using ht.mul_mul_conjTranspose_same H
    rw [sub_mul, trace_sub, htr, ← trace_sub, hid, trace_add, Complex.add_re]
    exact le_add_of_nonneg_right (prod_nonneg hσ hp')

end KB

namespace KB

/-- The scalar quadratic bound stays valid at the singular coefficient
provided that the corresponding entry of the error vanishes. -/
private lemma dual_scalar (s : ℝ) (e h : ℂ) (hs : 0 ≤ s) (hz : s = 0 → e = 0) :
    2 * (e * h).re ≤ 2 / s * ‖e‖ ^ 2 + s / 2 * ‖h‖ ^ 2 := by
  rcases hs.eq_or_lt with hs | hs
  · simp [hz hs.symm, ← hs]
  have hnorm : (e * h).re ≤ ‖e‖ * ‖h‖ := by
    rw [← norm_mul]
    exact Complex.re_le_norm _
  calc
    _ ≤ 2 * (‖e‖ * ‖h‖) := by linarith
    _ ≤ _ := by
      field_simp
      nlinarith only [sq_nonneg (2 * ‖e‖ - s * ‖h‖)]

private lemma dual_cross {d : ℕ} (E Y : Matrix (Fin d) (Fin d) ℂ) :
    (E * Y).trace.re = ∑ i, ∑ j, (E i j * Y j i).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]

/-- Cyclic symmetry in the two entries replaces the row weight by the
mean of the row and column weights. -/
private lemma dual_cost {d : ℕ} (s : Fin d → ℝ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    (diagonal (fun i => (s i : ℂ)) * (Y * Y)).trace.re =
      ∑ i, ∑ j, (s i + s j) / 2 * (Y i j * Y j i).re := by
  have expand : (diagonal (fun i => (s i : ℂ)) * (Y * Y)).trace.re =
      ∑ i, ∑ j, s i * (Y i j * Y j i).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
  have swap : (∑ i, ∑ j, s j * (Y i j * Y j i).re) =
      ∑ i, ∑ j, s i * (Y i j * Y j i).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (Y j i)]
  rw [expand]
  simp_rw [add_div, add_mul, div_mul_eq_mul_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [swap]
  ring

private lemma dual_diagonal {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i, 0 ≤ s i)
    (E Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y.IsHermitian)
    (hz : ∀ i j, s j = 0 → E i j = 0) :
    2 * (E * Y).trace.re - (diagonal (fun i => (s i : ℂ)) * (Y * Y)).trace.re ≤
      ∑ i, ∑ j, 2 / (s i + s j) * ‖E i j‖ ^ 2 := by
  rw [sub_le_iff_le_add, dual_cross, dual_cost, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hc : Y i j = conj (Y j i) := by
    change Y i j = Yᴴ i j
    rw [hY.eq]
  have hsq : (Y i j * Y j i).re = ‖Y j i‖ ^ 2 := by
    rw [hc, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq]
  exact dual_scalar _ _ _ (add_nonneg (hs i) (hs j)) fun he => hz i j (by linarith [hs i,hs j])

/-- Test the Bures chi-square expression against any Hermitian observable.
The kernel inclusion is used only at eigenvalues equal to zero. -/
theorem dual_basis {d : ℕ} (ρ σ H : Matrix (Fin d) (Fin d) ℂ)
    (hk : ∀ x : Fin d → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0) (hH : H.IsHermitian)
    (v : Fin d → Fin d → ℂ) (ho : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (s : Fin d → ℝ) (hs : ∀ i, 0 ≤ s i)
    (heig : ∀ i, σ *ᵥ v i = (s i : ℂ) • v i) :
    2 * ((ρ - σ) * H).trace.re - (σ * (H * H)).trace.re ≤
      ∑ i, ∑ j, 2 / (s i + s j) * ‖braket (v i) (ρ - σ) (v j)‖ ^ 2 := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => v j i
  let D := diagonal (fun i => (s i : ℂ))
  have hu : Uᴴ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact ho i j
  have hv : U * Uᴴ = 1 := mul_eq_one_comm.mp hu
  have hcol : σ * U = U * D := by
    ext i j
    rw [show D = diagonal (fun i => (s i : ℂ)) from rfl, Matrix.mul_diagonal, mul_comm]
    exact congrFun (heig j) i
  have hzero : ∀ i j, s j = 0 → (Uᴴ * (ρ - σ) * U) i j = 0 := by
    intro i j hj
    let x : Fin d → ℂ := fun k => U k j
    have hσx : σ *ᵥ x = 0 := by
      funext k
      change (σ * U) k j = 0
      rw [hcol]
      simp [D, Matrix.mul_diagonal, hj]
    have hρx := hk x hσx
    have hdiff : (ρ - σ) *ᵥ x = 0 := by
      rw [Matrix.sub_mulVec, hσx, hρx, sub_zero]
    rw [Matrix.mul_assoc]
    change (Uᴴ *ᵥ ((ρ - σ) *ᵥ x)) i = 0
    rw [hdiff, Matrix.mulVec_zero]
    rfl
  let rotate := fun A : Matrix (Fin d) (Fin d) ℂ => Uᴴ * A * U
  have hmul (A B : Matrix (Fin d) (Fin d) ℂ) :
      rotate (A * B) = rotate A * rotate B := by
    have mid : U * (Uᴴ * B * U) = B * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul]
    unfold rotate
    rw [Matrix.mul_assoc (Uᴴ * A) U, mid]
    simp only [Matrix.mul_assoc]
  have htr (A : Matrix (Fin d) (Fin d) ℂ) : (rotate A).trace = A.trace := by
    unfold rotate
    rw [Matrix.trace_mul_cycle, hv, Matrix.one_mul]
  have hD : rotate σ = D := by
    unfold rotate
    rw [Matrix.mul_assoc, hcol, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hh : (rotate H).IsHermitian := by
    change (Uᴴ * H * U)ᴴ = Uᴴ * H * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  rw [← htr ((ρ - σ) * H), ← htr (σ * (H * H)), hmul, hmul, hmul, hD]
  have helem (i j : Fin d) :
      (Uᴴ * (ρ - σ) * U) i j = braket (v i) (ρ - σ) (v j) := by
    rw [mul_assoc]
    rfl
  unfold rotate
  simpa only [helem] using dual_diagonal s hs _ _ hh hzero

end KB

namespace KWMeet

/-- Match the sorted Fin indexing of spec with Mathlib's eigenvector indices. -/
private noncomputable def orderIndex (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem ordered {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A.IsHermitian) (i : Fin d) :
    spec A i = h.eigenvalues (orderIndex d i) := by
  rw [spec, dif_pos h]
  simp [Matrix.IsHermitian.eigenvalues, orderIndex]

theorem basis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    ∃ u : Fin d → Fin d → ℂ, IsOrderedEigenbasis A u := by
  let e := orderIndex d
  refine ⟨fun i => h.eigenvectorBasis (e i), ?_, ?_⟩
  · intro i j
    have hu := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M (e i) (e j))
      h.eigenvectorUnitary.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
      h.eigenvectorUnitary_apply, dotProduct] using hu
  · intro i
    rw [ordered h]
    exact h.mulVec_eigenvectorBasis (e i)

theorem antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    Antitone (spec A) := by
  rw [spec, dif_pos h]
  exact fun _ _ hij => h.eigenvalues₀_antitone hij

end KWMeet

namespace KWFan

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

private lemma conj_pair {d : ℕ} (v w : Fin d → ℂ) :
    star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
  simp [dotProduct, star_sum, star_mul]

private lemma conj_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem self_re {d : ℕ} (w : Fin d → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, conj_sq, Complex.ofReal_re]

theorem reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) (i : Fin d) :
    w i = ∑ j, u j i * (star (u j) ⬝ᵥ w) := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => u j i
  have hU : Uᴴ * U = 1 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hu a b
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hw : U *ᵥ (Uᴴ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  exact congrFun hw.symm i

private lemma vec_reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) (i : Fin d) :
    (A *ᵥ w) i = ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) := by
  calc
    _ = ∑ t, A i t * ∑ j, u j t * (star (u j) ⬝ᵥ w) :=
      Finset.sum_congr rfl fun t _ => congrArg (A i t * ·) (reconstruct hu w t)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma diagonal_form {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (a : Fin d → ℝ)
    (ha : ∀ j, A *ᵥ u j = (a j : ℂ) • u j) (w : Fin d → ℂ) :
    expect A w = ∑ j, a j * ‖star (u j) ⬝ᵥ w‖ ^ 2 := by
  have h : star w ⬝ᵥ (A *ᵥ w) =
      ∑ j, (a j : ℂ) * (star w ⬝ᵥ u j) * (star (u j) ⬝ᵥ w) := by
    calc
      _ = ∑ i, star (w i) * ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) :=
        Finset.sum_congr rfl fun i _ =>
          congrArg (star (w i) * ·) (vec_reconstruct hu A w i)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha]
        generalize (star (u j) ⬝ᵥ w) = c
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [expect, h, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conj_pair, mul_assoc, conj_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem expansion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u : Fin d → Fin d → ℂ}
    (hu : IsOrderedEigenbasis A u) (w : Fin d → ℂ) :
    expect A w = ∑ j, spec A j * ‖star (u j) ⬝ᵥ w‖ ^ 2 :=
  diagonal_form hu.1 A (spec A) hu.2 w

theorem parseval {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) :
    (∑ j, ‖star (u j) ⬝ᵥ w‖ ^ 2) = ∑ j, ‖w j‖ ^ 2 := by
  have h := diagonal_form hu 1 (fun _ => 1) (by intro j; simp) w
  simpa only [expect, Matrix.one_mulVec, self_re, one_mul] using h.symm

end KWFan

namespace KWCompress

variable {d : ℕ} {v : Fin d → Fin d → ℂ} {k : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}

lemma projHerm (v : Fin d → Fin d → ℂ) (k : ℕ) : (topProj v k)ᴴ = topProj v k := by
  rw [topProj, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  simp [Matrix.conjTranspose_apply, MixedCloning.Optimal.pure, mul_comm]

lemma projApply (v : Fin d → Fin d → ℂ) (k : ℕ) (x : Fin d → ℂ) :
    topProj v k *ᵥ x = ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k),
      (star (v j) ⬝ᵥ x) • v j := by
  rw [topProj, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext i
  simp only [MixedCloning.Optimal.pure, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma on_basis (hv : IsOrderedEigenbasis B v) (j : Fin d) (hj : j.val < k) :
    topProj v k *ᵥ v j = v j := by
  rw [projApply, Finset.sum_eq_single_of_mem j (by simp [hj]), hv.1, if_pos rfl, one_smul]
  intro a _ ha
  rw [hv.1, if_neg ha, zero_smul]

lemma twice (hv : IsOrderedEigenbasis B v) (x : Fin d → ℂ) :
    topProj v k *ᵥ (topProj v k *ᵥ x) = topProj v k *ᵥ x := by
  rw [projApply v k x, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Matrix.mulVec_smul, on_basis hv _ (Finset.mem_filter.mp hj).2]

end KWCompress

namespace KWCompress

variable {d n : ℕ} {k : ℕ} {v u : Fin d → Fin d → ℂ}
variable {A B : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}


lemma low_ray (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (i : Fin d) (x : Fin d → ℂ) (hx : IsUnitVec x)
    (ho : ∀ j : Fin d, j < i → star (u j) ⬝ᵥ x = 0) :
    expect A x ≤ spec A i := by
  have h1 : (∑ j, ‖star (u j) ⬝ᵥ x‖ ^ 2) = 1 := (KWFan.parseval hu.1 x).trans hx
  rw [KWFan.expansion hu]
  calc
    _ ≤ ∑ j, spec A i * ‖star (u j) ⬝ᵥ x‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases le_or_gt i j with h|h
      · exact mul_le_mul_of_nonneg_right (KWMeet.antitone hA h) (sq_nonneg _)
      · simp [ho j h]
    _ = _ := by rw [← Finset.mul_sum, h1, mul_one]


lemma subtract (A B : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℂ) :
    expect (B - A) x = expect B x - expect A x := by
  rw [expect, expect, expect, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]


lemma unit (hu : IsOrderedEigenbasis A u) (i : Fin d) : IsUnitVec (u i) := by
  rw [IsUnitVec, ← KWFan.self_re, hu.1, if_pos rfl, Complex.one_re]

lemma eigen_expect (hu : IsOrderedEigenbasis A u) (i : Fin d) :
    expect A (u i) = spec A i := by
  simp only [expect, hu.2, dotProduct_smul, hu.1, if_true, smul_eq_mul, mul_one, Complex.ofReal_re]


end KWCompress

namespace KWTail

/-- The complementary spectral projector, retaining the vector at m. -/
def P {d : ℕ} (v : Fin d → Fin d → ℂ) (m : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  1 - topProj v m.val

variable {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → Fin d → ℂ}

lemma herm (v : Fin d → Fin d → ℂ) (m : Fin d) : (P v m)ᴴ = P v m := by
  rw [P, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, KWCompress.projHerm]

lemma twice (hv : IsOrderedEigenbasis B v) (m : Fin d) (x : Fin d → ℂ) :
    P v m *ᵥ (P v m *ᵥ x) = P v m *ᵥ x := by
  simp only [P, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    KWCompress.twice hv, sub_self, sub_zero]

lemma on_basis (hv : IsOrderedEigenbasis B v) (m i : Fin d) :
    P v m *ᵥ v i = if m ≤ i then v i else 0 := by
  rw [P, Matrix.sub_mulVec, Matrix.one_mulVec]
  split
  next h =>
    have hz : topProj v m.val *ᵥ v i = 0 := by
      rw [KWCompress.projApply]
      apply Finset.sum_eq_zero
      intro a ha
      have hal : a < m := (Finset.mem_filter.mp ha).2
      rw [hv.1, if_neg (hal.trans_le h).ne, zero_smul]
    rw [hz, sub_zero]
  next h =>
    rw [KWCompress.on_basis hv i (Fin.lt_def.mp (lt_of_not_ge h)), sub_self]

lemma coeff (hv : IsOrderedEigenbasis B v) (m i : Fin d) (x : Fin d → ℂ) :
    star (v i) ⬝ᵥ (P v m *ᵥ x) = if m ≤ i then star (v i) ⬝ᵥ x else 0 := by
  have he := congrArg star (on_basis hv m i)
  rw [Matrix.star_mulVec, herm] at he
  rw [Matrix.dotProduct_mulVec, he]
  split <;> simp

end KWTail

namespace KWCol

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

private lemma move_left {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian)
    (x y : Fin d → ℂ) :
    star x ⬝ᵥ (H *ᵥ y) = star (H *ᵥ x) ⬝ᵥ y := by
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : star (H i j) = H j i := congrFun (congrFun hH.eq j) i
  rw [he, mul_assoc]

theorem bound {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} {u : Fin d → Fin d → ℂ}
    (hH : H.IsHermitian) (hu : IsOrderedEigenbasis H u) (R : ℝ)
    (h : ∀ i, (spec H i)^2 ≤ R) (w : Fin d → ℂ) (hw : IsUnitVec w) :
    (∑ j, ‖(H *ᵥ w) j‖ ^ 2) ≤ R := by
  have hpair (i : Fin d) :
      star (u i) ⬝ᵥ (H *ᵥ w) = (spec H i : ℂ) * (star (u i) ⬝ᵥ w) := by
    rw [move_left hH, hu.2]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← KWFan.parseval hu.1]
  calc
    _ ≤ ∑ i, R * ‖star (u i) ⬝ᵥ w‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hpair i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
    _ = R := by
      rw [← Finset.mul_sum, KWFan.parseval hu.1, show (∑ j, ‖w j‖ ^ 2) = 1 from hw, mul_one]

theorem braket_sym {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.IsHermitian)
    (x y : Fin d → ℂ) : ‖braket x E y‖ = ‖braket y E x‖ := by
  have h : star (braket x E y) = braket y E x := by
    unfold braket
    rw [move_left hE y x]
    simp [dotProduct, star_sum, star_mul]
  rw [← h, norm_star]

/-- The shell is a column tail and its reflected row. Counting the
    nonnegative diagonal entry twice gives the stated upper bound. -/
theorem shell {d : ℕ} {E : Matrix (Fin d) (Fin d) ℂ} (hE : E.IsHermitian)
    (v : Fin d → Fin d → ℂ) (m : Fin d) :
    (∑ i, ∑ j, (if min i j = m then ‖braket (v i) E (v j)‖ ^ 2 else 0)) ≤
    2 * ∑ i, (if m ≤ i then ‖braket (v i) E (v m)‖ ^ 2 else 0) := by
  let t (i : Fin d) : ℝ := if m ≤ i then ‖braket (v i) E (v m)‖ ^ 2 else 0
  let F (i j : Fin d) : ℝ := if j = m then t i else 0
  have hF (i j : Fin d) : 0 ≤ F i j := by
    simp only [F,t]
    split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
  have hc (i j : Fin d) :
      (if min i j = m then ‖braket (v i) E (v j)‖ ^ 2 else 0) ≤ F i j + F j i := by
    by_cases hm : min i j = m
    · rw [if_pos hm]
      rcases le_total i j with hij | hji
      · rw [min_eq_left hij] at hm
        subst i
        rw [braket_sym hE (v m) (v j)]
        have hx : F j m = ‖braket (v j) E (v m)‖ ^ 2 := by simp [F,t,hij]
        exact hx.ge.trans (le_add_of_nonneg_left (hF m j))
      · rw [min_eq_right hji] at hm
        subst j
        have hx : F i m = ‖braket (v i) E (v m)‖ ^ 2 := by simp [F,t,hji]
        exact hx.ge.trans (le_add_of_nonneg_right (hF m i))
    · rw [if_neg hm]
      exact add_nonneg (hF i j) (hF j i)
  have hrow : (∑ i, ∑ j, F i j) = ∑ i, t i := by simp [F]
  have hcol : (∑ i, ∑ j, F j i) = ∑ i, t i := by rw [Finset.sum_comm]; exact hrow
  calc
    _ ≤ ∑ i, ∑ j, (F i j + F j i) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hc i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, hrow, hcol, two_mul]
      rfl

end KWCol

namespace KWBand

open KWTail

variable {d n : ℕ} {v : Fin d → Fin d → ℂ}
variable {A B E : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}

lemma scalar {a b x t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hb : b ≤ x)
    (h : |b-a| ≤ C * Real.sqrt (t * (a+t))) :
    (a-b)^2 ≤ (C * Real.sqrt (C^2+2))^2 * t * (max x 0 + t) := by
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg ht (add_nonneg ha ht))] at hsq
  rw [mul_pow, Real.sq_sqrt (show 0 ≤ C^2 + 2 by positivity)]
  have h1 : 0 ≤ C^2 * t * (max x 0 - b) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) ht) (sub_nonneg.mpr (hb.trans (le_max_left _ _)))
  have h2 : 0 ≤ C^4 * t * max x 0 :=
    mul_nonneg (mul_nonneg (by positivity) ht) (le_max_right _ _)
  linarith only [hsq, h1, h2, sq_nonneg (a-b-C^2*t)]

lemma herm (hE : E.IsHermitian) (v : Fin d → Fin d → ℂ) (m : Fin d) :
    (P v m * E * P v m).IsHermitian := by
  change (P v m * E * P v m)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, KWTail.herm, hE.eq, Matrix.mul_assoc]

lemma fixed (hv : IsOrderedEigenbasis B v) (m : Fin d) {x : Fin d → ℂ}
    {b : ℝ} (hb : b ≠ 0)
    (hx : (P v m * E * P v m) *ᵥ x = (b : ℂ) • x) :
    P v m *ᵥ x = x := by
  have he : P v m *ᵥ ((b : ℂ) • x) = (b : ℂ) • x := by
    rw [← hx, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact KWTail.twice hv _ _
  rw [Matrix.mulVec_smul] at he
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  exact (smul_right_injective _ hb') he

lemma on_tail {m : Fin d} {x : Fin d → ℂ} (hx : P v m *ᵥ x = x) :
    expect (P v m * E * P v m) x = expect E x := by
  have h : star x ᵥ* P v m = star x := by
    simpa only [Matrix.star_mulVec, KWTail.herm] using congrArg star hx
  rw [expect, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.dotProduct_mulVec, h]
  rfl

theorem spectrum (hA : A.PosSemidef) (hB : B.IsHermitian) (hrel : RelErr C n A B)
    (hv : IsOrderedEigenbasis B v) (m : Fin d) {u : Fin d → Fin d → ℂ}
    (hu : IsOrderedEigenbasis (P v m * (A - B) * P v m) u) (i : Fin d) :
    (spec (P v m * (A - B) * P v m) i)^2 ≤
      (C * Real.sqrt (C^2+2))^2 * (d/n : ℝ) * (max (spec B m) 0 + d/n) := by
  by_cases h : spec (P v m * (A - B) * P v m) i = 0
  · rw [h, zero_pow (by decide : 2 ≠ 0)]
    have := le_max_right (spec B m) 0
    positivity
  have fix := fixed hv m h (hu.2 i)
  have hu1 := KWCompress.unit hu i
  have hb : expect B (u i) ≤ spec B m := by
    apply KWCompress.low_ray hB hv m (u i) hu1
    intro j hj
    have e := KWTail.coeff hv m j (u i)
    rwa [fix, if_neg hj.not_ge] at e
  have ha : 0 ≤ expect A (u i) :=
    (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (u i))).1
  have h' := hrel (u i) hu1
  rw [KWCompress.subtract] at h'
  rw [← KWCompress.eigen_expect hu i, on_tail fix, KWCompress.subtract]
  exact scalar ha (by positivity) hb h'

end KWBand

theorem Six.band (C : ℝ) (d n : ℕ) (_hn : 0 < n) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (hρhat : ρhat.IsHermitian) (hrel : RelErr C n ρ ρhat)
    (v : Fin d → Fin d → ℂ) (hv : IsOrderedEigenbasis ρhat v) (m : Fin d) :
    ∑ i, ∑ j, (if min i j = m then ‖braket (v i) (ρ - ρhat) (v j)‖ ^ 2 else 0) ≤
      2 * (C * Real.sqrt (C ^ 2 + 2)) ^ 2 * (d / n : ℝ) * (max (spec ρhat m) 0 + d / n) := by
  -- The argument only needs nonnegativity of d/n.
  clear _hn
  let E := ρ - ρhat
  let H := KWTail.P v m * E * KWTail.P v m
  let R := (C * Real.sqrt (C^2+2))^2 * (d/n : ℝ) * (max (spec ρhat m) 0 + d/n)
  have hE : E.IsHermitian := hρ.1.isHermitian.sub hρhat
  have hH : H.IsHermitian := KWBand.herm hE v m
  obtain ⟨u,hu⟩ := KWMeet.basis hH
  have hs : ∀ i, (spec H i)^2 ≤ R := KWBand.spectrum hρ.1 hρhat hrel hv m hu
  have hcol := KWCol.bound hH hu R hs (v m) (KWCompress.unit hv m)
  have he : ∑ i, (if m ≤ i then ‖braket (v i) E (v m)‖ ^ 2 else 0) =
      ∑ j, ‖(H *ᵥ v m) j‖ ^ 2 := by
    rw [← KWFan.parseval hv.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show H = KWTail.P v m * E * KWTail.P v m from rfl,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      KWTail.on_basis hv m m, if_pos le_rfl, KWTail.coeff hv]
    split <;> simp [braket]
  calc
    _ ≤ 2 * ∑ i, (if m ≤ i then ‖braket (v i) E (v m)‖ ^ 2 else 0) := KWCol.shell hE v m
    _ ≤ 2 * R := mul_le_mul_of_nonneg_left (he.le.trans hcol) (by norm_num)
    _ = _ := by unfold R; ring

namespace KWMeet

open Matrix
open scoped Matrix

/-- The constraints are complex linear in the column being chosen.
Omitting the row at i leaves fewer equations than coordinates. -/
theorem meet {d : ℕ} (u v : Fin d → Fin d → ℂ) (i : Fin d) :
    ∃ w : Fin d → ℂ, (∑ j, ‖w j‖ ^ 2) = 1 ∧
      (∀ j : Fin d, i < j → star (u j) ⬝ᵥ w = 0) ∧
      (∀ j : Fin d, j < i → star (v j) ⬝ᵥ w = 0) := by
  classical
  let R : Matrix {j : Fin d // j ≠ i} (Fin d) ℂ :=
    Matrix.of fun j => star (if i < j.val then u j.val else v j.val)
  let T := R.mulVecLin
  have hcard : Fintype.card {j : Fin d // j ≠ i} < Fintype.card (Fin d) := by
    rw [Fintype.card_subtype]
    change _ < (Finset.univ : Finset (Fin d)).card
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    exact (Finset.mem_filter.mp (h (Finset.mem_univ i))).2 rfl
  have hk : ∃ z : Fin d → ℂ, z ≠ 0 ∧ T z = 0 := by
    by_contra! h
    have hi : Function.Injective T := by
      intro a b e
      by_contra hn
      apply h (a-b) (sub_ne_zero.mpr hn)
      rw [map_sub, e, sub_self]
    have hle := T.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi] at hle
    exact hcard.not_ge hle
  obtain ⟨z,hz,hT⟩ := hk
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  let s : ℝ := ∑ j, ‖z j‖ ^ 2
  have hs : 0 < s := Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.mpr hk) _⟩
  let c : ℂ := ((Real.sqrt s)⁻¹ : ℝ)
  have hc : ‖c‖ ^ 2 = s⁻¹ := by
    rw [show c = (((Real.sqrt s)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs.le]
  have hw : T (c • z) = 0 := by rw [map_smul, hT, smul_zero]
  refine ⟨c • z, ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, hc]
    exact inv_mul_cancel₀ hs.ne'
  · intro j hj
    have h := congrFun hw ⟨j,hj.ne'⟩
    change star (if i < j then u j else v j) ⬝ᵥ (c • z) = 0 at h
    rwa [if_pos hj] at h
  · intro j hj
    have h := congrFun hw ⟨j,hj.ne⟩
    change star (if i < j then u j else v j) ⬝ᵥ (c • z) = 0 at h
    rwa [if_neg hj.not_gt] at h

end KWMeet

namespace KWCompress

variable {d n : ℕ} {k : ℕ} {v u : Fin d → Fin d → ℂ}
variable {A B : Matrix (Fin d) (Fin d) ℂ} {C : ℝ}

lemma high_ray (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (i : Fin d) (x : Fin d → ℂ) (hx : IsUnitVec x)
    (ho : ∀ j : Fin d, i < j → star (u j) ⬝ᵥ x = 0) :
    spec A i ≤ expect A x := by
  have h1 : (∑ j, ‖star (u j) ⬝ᵥ x‖ ^ 2) = 1 := (KWFan.parseval hu.1 x).trans hx
  rw [KWFan.expansion hu]
  calc
    _ = ∑ j, spec A i * ‖star (u j) ⬝ᵥ x‖ ^ 2 := by rw [← Finset.mul_sum, h1, mul_one]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rcases le_or_gt j i with h|h
      · exact mul_le_mul_of_nonneg_right (KWMeet.antitone hA h) (sq_nonneg _)
      · simp [ho j h]

end KWCompress

namespace Six

theorem expect_shift {d : ℕ} (B : Matrix (Fin d) (Fin d) ℂ) (n : ℕ)
    (w : Fin d → ℂ) (hw : IsUnitVec w) :
    expect (rhoTilde n B) w = expect B w + 2 * (d / n : ℝ) := by
  have h : (star w ⬝ᵥ w).re = 1 := (KWFan.self_re w).trans hw
  rw [rhoTilde, expect, expect, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h, mul_one,
    mul_div_assoc]

theorem shift_herm {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hb : B.IsHermitian) (n : ℕ) :
    (rhoTilde n B).IsHermitian := by
  change (rhoTilde n B)ᴴ = _
  simp only [rhoTilde, Matrix.conjTranspose_add, hb.eq, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

theorem shift {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hb : B.IsHermitian) (n : ℕ) (i : Fin d) :
    spec (rhoTilde n B) i = spec B i + 2 * (d / n : ℝ) := by
  have ht := shift_herm hb n
  obtain ⟨u,hu⟩ := KWMeet.basis hb
  obtain ⟨v,hv⟩ := KWMeet.basis ht
  apply le_antisymm
  · obtain ⟨w,hw,hv',hu'⟩ := KWMeet.meet v u i
    have h := KWCompress.high_ray ht hv i w hw hv'
    rw [expect_shift B n w hw] at h
    exact h.trans (add_le_add_left (KWCompress.low_ray hb hu i w hw hu') _)
  · obtain ⟨w,hw,hu',hv'⟩ := KWMeet.meet u v i
    have h := KWCompress.low_ray ht hv i w hw hv'
    rw [expect_shift B n w hw] at h
    exact (add_le_add_left (KWCompress.high_ray hb hu i w hw hu') _).trans h

theorem shift_basis {d : ℕ} {B : Matrix (Fin d) (Fin d) ℂ} (hb : B.IsHermitian) (n : ℕ)
    {v : Fin d → Fin d → ℂ} (hv : IsOrderedEigenbasis B v) :
    IsOrderedEigenbasis (rhoTilde n B) v := by
  refine ⟨hv.1, fun i => ?_⟩
  rw [shift hb, rhoTilde, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    hv.2, Complex.ofReal_add, add_smul, mul_div_assoc]

end Six

namespace Six
variable {d : ℕ}

theorem bures_basis {R Z : Matrix (Fin d) (Fin d) ℂ}
    (hR : R.PosSemidef) (hZ : Z.PosSemidef)
    (hk : ∀ x : Fin d → ℂ, Z *ᵥ x = 0 → R *ᵥ x = 0)
    (v : Fin d → Fin d → ℂ) (ho : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (s : Fin d → ℝ) (hs : ∀ i, 0 ≤ s i)
    (heig : ∀ i, Z *ᵥ v i = (s i : ℂ) • v i) :
    buresDist R Z ^ 2 ≤ ∑ i, ∑ j, 2 / (s i + s j) * ‖braket (v i) (R - Z) (v j)‖ ^ 2 := by
  obtain ⟨T, ht, he⟩ := KB.transport R Z hR hZ hk
  let H := T - 1
  have hh : H.IsHermitian := ht.isHermitian.sub isHermitian_one
  obtain ⟨hcost, hn, hle⟩ := KB.transport_cost hZ ht he (show H = T - 1 from rfl)
  rw [buresDist, rtr, rtr, QAlgorithms.rootFidelity,
    KB.transport_fidelity hR hZ ht he, hcost, Real.sq_sqrt hn]
  exact le_trans (by linarith only [hle]) (KB.dual_basis R Z H hk hh v ho s hs heig)

theorem lower {B : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → Fin d → ℂ}
    (hv : IsOrderedEigenbasis B v) (t : ℝ)
    (hp : (B + (t : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef) (i : Fin d) :
    -t ≤ spec B i := by
  have h := (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg (v i))).1
  rw [add_mulVec, Matrix.smul_mulVec, one_mulVec, hv.2, dotProduct_add,
    dotProduct_smul, dotProduct_smul, hv.1, if_pos rfl, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at h
  linarith

theorem dimpos (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    0 < d := by
  by_contra! h
  have hd : d = 0 := Nat.eq_zero_of_le_zero h
  subst d
  have ht := hρ.2
  simp [Matrix.trace] at ht

theorem final_cost {L b : ℝ} {d n k : ℕ} (hL : 0 ≤ L)
    (hc : b ^ 2 ≤ (8 * L + 16) * k * (d / n : ℝ)) :
    b ≤ Real.sqrt (8 * L + 16) * Real.sqrt (k * d / n) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply le_trans (Real.le_sqrt_of_sq_le ?_) le_rfl
  convert hc using 1
  ring
end Six

/- Expected increment: establish the exact compressed PSD pair, compatibility
   of kernels, spectrum on the original basis, and entry formula. -/

namespace Six

open scoped MatrixOrder

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → Fin d → ℂ}

private lemma pure_vec (x w : Fin d → ℂ) :
    MixedCloning.Optimal.pure x *ᵥ w = (star x ⬝ᵥ w) • x := by
  funext i
  simp only [MixedCloning.Optimal.pure, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

private lemma head_psd (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ)
    (k : ℕ) (hpos : ∀ i, 0 < spec A i) : (topPart A v k).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef, topPart]
  refine Finset.sum_nonneg fun i _ => ?_
  have h : (MixedCloning.Optimal.pure (v i)).PosSemidef := by
    let W : Matrix (Fin d) Unit ℂ := Matrix.of fun a _ => v i a
    have hw : MixedCloning.Optimal.pure (v i) = W * Wᴴ := by
      ext a b
      simp [MixedCloning.Optimal.pure, Matrix.mul_apply, W]
    rw [hw]
    exact Matrix.posSemidef_self_mul_conjTranspose W
  have hx : 0 ≤ (spec A i : ℂ) := by exact_mod_cast (hpos i).le
  exact (h.smul hx).nonneg

private lemma head_eval (hv : IsOrderedEigenbasis B v) (C : Matrix (Fin d) (Fin d) ℂ)
    (k : ℕ) (i : Fin d) :
    topPart C v k *ᵥ v i = ((if i.val < k then spec C i else 0 : ℝ) : ℂ) • v i := by
  rw [topPart, Matrix.sum_mulVec]
  by_cases hi : i.val < k
  · rw [if_pos hi, Finset.sum_eq_single_of_mem i (by simp [hi]), Matrix.smul_mulVec,
      pure_vec, hv.1, if_pos rfl, one_smul]
    intro j _ hj
    rw [Matrix.smul_mulVec, pure_vec, hv.1, if_neg hj, zero_smul, smul_zero]
  · rw [if_neg hi, Complex.ofReal_zero, zero_smul]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi (Finset.mem_filter.mp hj).2
    rw [Matrix.smul_mulVec, pure_vec, hv.1, if_neg hji, zero_smul, smul_zero]

private lemma proj_eval (hv : IsOrderedEigenbasis B v) (k : ℕ) (i : Fin d) :
    topProj v k *ᵥ v i = if i.val < k then v i else 0 := by
  split
  · exact KWCompress.on_basis hv i ‹_›
  next hi =>
    rw [KWCompress.projApply]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := by rintro rfl; exact hi (Finset.mem_filter.mp hj).2
    rw [hv.1, if_neg hji, zero_smul]

private lemma kernel_proj {Z : Matrix (Fin d) (Fin d) ℂ} (hZ : Z.PosSemidef)
    (k : ℕ) (s : Fin d → ℝ) (hs : ∀ i : Fin d, i.val < k → 0 < s i)
    (hev : ∀ i, Z *ᵥ v i = (s i : ℂ) • v i)
    (x : Fin d → ℂ) (hx : Z *ᵥ x = 0) : topProj v k *ᵥ x = 0 := by
  rw [KWCompress.projApply]
  apply Finset.sum_eq_zero
  intro i hi
  have he := congrArg star (hev i)
  rw [Matrix.star_mulVec, hZ.isHermitian.eq, star_smul, Complex.star_def,
    Complex.conj_ofReal] at he
  have hz : star (v i) ⬝ᵥ (Z *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  rw [Matrix.dotProduct_mulVec, he, smul_dotProduct, smul_eq_mul] at hz
  have hsi : (s i : ℂ) ≠ 0 := by exact_mod_cast (hs i (Finset.mem_filter.mp hi).2).ne'
  rw [(mul_eq_zero.mp hz).resolve_left hsi, zero_smul]

private lemma head_entry (hv : IsOrderedEigenbasis B v) (k : ℕ) (i j : Fin d) :
    braket (v i) (topProj v k * A * topProj v k) (v j) =
    if i.val < k ∧ j.val < k then braket (v i) A (v j) else 0 := by
  have he := congrArg star (proj_eval hv k i)
  rw [Matrix.star_mulVec, KWCompress.projHerm] at he
  rw [braket, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, proj_eval hv,
    Matrix.dotProduct_mulVec, he]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k <;> simp [hi,hj,braket]

theorem compressed (hA : A.PosSemidef) (hv : IsOrderedEigenbasis B v) (n k : ℕ)
    (hshift : ∀ i, spec (rhoTilde n B) i = spec B i + 2 * (d / n : ℝ))
    (hpos : ∀ i, 0 < spec B i + 2 * (d / n : ℝ)) :
    let P := topProj v k
    let R := P * A * P
    let Z := topPart (rhoTilde n B) v k
    let s := fun i : Fin d => if i.val < k then spec B i + 2 * (d / n : ℝ) else 0
    R.PosSemidef ∧ Z.PosSemidef ∧ (∀ x, Z *ᵥ x = 0 → R *ᵥ x = 0) ∧
    (∀ i, Z *ᵥ v i = (s i : ℂ) • v i) ∧
    ∀ i j : Fin d, braket (v i) (R-Z) (v j) =
      if i.val < k ∧ j.val < k then
        braket (v i) (A-B) (v j) - (if i=j then ((2 * (d/n : ℝ)) : ℂ) else 0)
      else 0 := by
  let P := topProj v k
  let R := P * A * P
  let Z := topPart (rhoTilde n B) v k
  let s := fun i : Fin d => if i.val < k then spec B i + 2 * (d / n : ℝ) else 0
  have hr : R.PosSemidef := by
    simpa only [KWCompress.projHerm] using hA.mul_mul_conjTranspose_same (topProj v k)
  have hz : Z.PosSemidef := head_psd _ _ _ (fun i => by rw [hshift]; exact hpos i)
  have he (i : Fin d) : Z *ᵥ v i = (s i : ℂ) • v i := by
    unfold Z s
    rw [head_eval hv, hshift]
  refine ⟨hr,hz,?_,he,?_⟩
  · intro x hx
    have hs : ∀ i : Fin d, i.val < k → 0 < s i := by
      intro i hi
      simpa only [s, if_pos hi] using hpos i
    have hker := kernel_proj hz k s hs he x hx
    rw [← Matrix.mulVec_mulVec, hker, Matrix.mulVec_zero]
  · intro i j
    have hR : star (v i) ⬝ᵥ (R *ᵥ v j) = if i.val < k ∧ j.val < k then
        braket (v i) A (v j) else 0 := head_entry hv k i j
    change braket (v i) (R-Z) (v j) = _
    rw [braket, Matrix.sub_mulVec, dotProduct_sub, hR, he, dotProduct_smul, hv.1]
    by_cases hij : i = j
    · subst j
      by_cases hi : i.val < k
      · simp [braket, hi, s, Matrix.sub_mulVec, dotProduct_sub, hv.2, dotProduct_smul,
          hv.1, Complex.ofReal_add]
        ring
      · simp [hi, s]
    · simp [braket, hij, Matrix.sub_mulVec, dotProduct_sub, hv.2, dotProduct_smul, hv.1]

end Six

namespace Six

private lemma shifted_entry (z : ℂ) (v t : ℝ) (ht : 0 < t) (hv : t ≤ v) :
    2 / (v + v) * ‖z - ((2 * t : ℝ) : ℂ)‖ ^ 2 ≤ 4 / v * ‖z‖ ^ 2 + 16 * t := by
  have vp : 0 < v := ht.trans_le hv
  have h := norm_sub_le z ((2 * t : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  have hn : ‖z - ((2 * t : ℝ) : ℂ)‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 8 * t ^ 2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    nlinarith only [sq_nonneg (‖z‖ - 2 * t)]
  calc
    _ ≤ 2 / v * (2 * ‖z‖ ^ 2 + 8 * t ^ 2) :=
      mul_le_mul (div_le_div_of_nonneg_left (by norm_num) vp (by linarith)) hn
        (sq_nonneg _) (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hv ht.le]

private lemma group_entries {d : ℕ} (W A : Fin d → ℝ) (F : Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, (W (min i j) * F i j + if i = j then A i else 0)) =
    ∑ m, (W m * (∑ i, ∑ j, if min i j = m then F i j else 0) + A m) := by
  simp only [Finset.sum_add_distrib]
  congr 1
  · symm
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_ite]
  · simp

private lemma sum_prefix {d k : ℕ} (hk : k ≤ d) (c : ℝ) :
    (∑ m : Fin d, if m.val < k then c else 0) = (k : ℝ) * c := by
  let e : Fin k ↪ Fin d := ⟨Fin.castLE hk, fun _ _ h => Fin.ext (congrArg (fun j : Fin d => j.val) h)⟩
  have hf : (Finset.univ.filter fun m : Fin d => m.val < k) = Finset.univ.map e := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [← Finset.sum_filter, hf]
  simp

/-- Group errors by the smaller index and pay for the deterministic
shift once for each of the first k diagonal entries. -/
theorem weight {d k : ℕ} (x : Fin d → ℝ) (E : Fin d → Fin d → ℂ) (t L : ℝ)
    (ht : 0 < t) (hL : 0 ≤ L) (hx : ∀ i, -t ≤ x i) (hk : k ≤ d)
    (he : ∀ m, ∑ i, ∑ j, (if min i j = m then ‖E i j‖ ^ 2 else 0) ≤
      2 * L * t * (max (x m) 0 + t)) :
    let s := fun i : Fin d => if i.val < k then x i + 2 * t else 0
    (∑ i, ∑ j, 2 / (s i + s j) *
      ‖(if i.val < k ∧ j.val < k then E i j - (if i = j then ((2*t : ℝ) : ℂ) else 0)
        else 0)‖ ^ 2) ≤ (8 * L + 16) * k * t := by
  intro s
  let D := fun i => x i + 2 * t
  let W := fun i : Fin d => if i.val < k then 4 / D i else 0
  let A := fun i : Fin d => if i.val < k then 16 * t else 0
  have hlo (i : Fin d) : t ≤ D i := by unfold D; linarith [hx i]
  have hp (i : Fin d) : 0 < D i := ht.trans_le (hlo i)
  have hW (i : Fin d) : 0 ≤ W i := by
    unfold W
    have := hp i
    split <;> positivity
  have hA (i : Fin d) : 0 ≤ A i := by unfold A; split <;> positivity
  calc
    _ ≤ ∑ i, ∑ j, (W (min i j) * ‖E i j‖ ^ 2 + if i = j then A i else 0) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i.val < k ∧ j.val < k
      · obtain ⟨hi, hj⟩ := hij
        have hm : (min i j).val < k := by
          rcases min_choice i j with h | h <;> rw [h] <;> assumption
        by_cases h : i = j
        · subst j
          simp only [s, W, A, min_self, hi, and_self, if_true]
          exact shifted_entry (E i i) (D i) t ht (hlo i)
        · have hD : D (min i j) ≤ D i + D j := by
            rcases min_choice i j with h | h <;> rw [h] <;> linarith [hp i, hp j]
          simp only [s, W, hi, hj, hm, and_self, if_true, if_neg h, sub_zero, add_zero]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (hp _) hD).trans
            (div_le_div_of_nonneg_right (by norm_num) (hp _).le)
      · simp only [if_neg hij, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
        exact add_nonneg (mul_nonneg (hW _) (sq_nonneg _))
          (by split; exact hA i; exact le_rfl)
    _ = ∑ m, (W m * (∑ i, ∑ j, if min i j = m then ‖E i j‖ ^ 2 else 0) + A m) :=
      group_entries W A (fun i j => ‖E i j‖ ^ 2)
    _ ≤ ∑ m : Fin d, if m.val < k then (8 * L + 16) * t else 0 := by
      refine Finset.sum_le_sum fun m _ => ?_
      by_cases hm : m.val < k
      · have hmax : max (x m) 0 + t ≤ D m := by
          rw [← le_sub_iff_add_le, max_le_iff]
          unfold D
          constructor <;> linarith [hx m]
        have est := (he m).trans (mul_le_mul_of_nonneg_left hmax (by positivity))
        have vp := hp m
        simp only [W, A, if_pos hm]
        calc
          _ ≤ 4 / D m * (2 * L * t * D m) + 16 * t :=
            add_le_add (mul_le_mul_of_nonneg_left est (by positivity)) le_rfl
          _ = _ := by field_simp; ring
      · simp [W, A, hm]
    _ = _ := by rw [sum_prefix hk]; ring

end Six

theorem solution (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d n k : ℕ) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ),
      0 < n → QAlgorithms.IsDensityMatrix ρ → ρhat.IsHermitian →
      (ρhat + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef →
      RelErr C n ρ ρhat → IsOrderedEigenbasis ρhat v → k ≤ d →
      buresDist (topProj v k * ρ * topProj v k) (topPart (rhoTilde n ρhat) v k) ≤
        K * Real.sqrt (k * d / n) := by
  clear hC
  classical
  let L := (C * Real.sqrt (C ^ 2 + 2)) ^ 2
  have hL : 0 ≤ L := sq_nonneg _
  have hK : 0 < Real.sqrt (8 * L + 16) := by positivity
  refine ⟨Real.sqrt (8 * L + 16), hK, ?_⟩
  intro d n k ρ B v hn hρ hb hp hrel hv hk
  let t := (d / n : ℝ)
  have hd := Six.dimpos ρ hρ
  have ht : 0 < t := by unfold t; positivity
  have hx := Six.lower hv t hp
  have hpos (i : Fin d) : 0 < spec B i + 2 * t := by linarith only [ht, hx i]
  obtain ⟨hr, hz, hker, hev, hentry⟩ :=
    Six.compressed hρ.1 hv n k (Six.shift hb n) hpos
  let s := fun i : Fin d => if i.val < k then spec B i + 2 * t else 0
  have hs (i : Fin d) : 0 ≤ s i := by
    unfold s
    split
    · exact (hpos i).le
    · exact le_rfl
  have hcost := Six.bures_basis hr hz hker v hv.1 s hs hev
  simp only [hentry] at hcost
  have hw := Six.weight (spec B) (fun i j => braket (v i) (ρ - B) (v j)) t L ht hL hx hk
    (Six.band C d n hn ρ B hρ hb hrel v hv)
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hw
  exact Six.final_cost hL (hcost.trans hw)
