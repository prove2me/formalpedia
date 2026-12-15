-- Prove2me | solution 1 for SpecBeyondKW.proposition_6_5
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T20:39:08.41258+00:00
-- url     : https://prove2.me/submissions/0fe76679-504c-4663-a9cb-4f67eb2dfa98

import Mathlib
import Theorems.hex_8f.hex_39.Thm_SpecBeyondKW_theorem_4_8
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_7f.hex_f9.Def_SpecBeyondKW_Bures

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

open SpecBeyondKW MixedCloning.Optimal

/- Proposition 6.5, Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1,
   pp. 49–52. Statement by Iris Ye. Proof for Alexander Richard Towell,
   by Shannon (OpenAI Codex, GPT-6) and Codex subagents.
   Uses Theorem 4.8 by bhiaibogf 1185d498-9389-45fc-9a14-33841afa12c0.
   Includes our accepted projected estimate 917d1e16-a7f5-47f7-9c4d-d19cd2c781b9
   and reuses our Corollary 4.13 proof 9b52776a-e1c7-47ff-a5b2-c7f72c5bb109 and Lemma 5.4. -/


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

theorem pca66 (C : ℝ) (hC : 1 ≤ C) :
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



namespace KWMeet
theorem nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.PosSemidef)
    (i : Fin d) : 0 ≤ spec A i := by
  rw [ordered h.isHermitian]
  exact h.eigenvalues_nonneg _

theorem trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    (∑ i, spec A i) = A.trace.re := by
  calc
    _ = ∑ i, h.eigenvalues (orderIndex d i) :=
      Finset.sum_congr rfl fun i _ => ordered h i
    _ = ∑ i, h.eigenvalues i := Equiv.sum_comp (orderIndex d) h.eigenvalues
    _ = A.trace.re := by
      have ht := h.trace_eq_sum_eigenvalues
      simpa [Complex.re_sum] using (congrArg Complex.re ht).symm

end KWMeet


namespace ProjectorWitness

open Matrix
open scoped Matrix MatrixOrder ComplexOrder

noncomputable section

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
variable {d : ℕ}

def diagOp (U : unitary (Mat d)) (x : Fin d → ℝ) : Mat d :=
  Unitary.conjStarAlgAut ℂ _ U (diagonal (fun i => (x i : ℂ)))

lemma spectral {A : Mat d} (h : A.IsHermitian) :
    A = diagOp h.eigenvectorUnitary h.eigenvalues := h.spectral_theorem

lemma diag_mul (U : unitary (Mat d)) (x y : Fin d → ℝ) :
    diagOp U x * diagOp U y = diagOp U (fun i => x i * y i) := by
  unfold diagOp
  rw [← map_mul, Matrix.diagonal_mul_diagonal]
  simp only [Complex.ofReal_mul]

lemma diag_one (U : unitary (Mat d)) : diagOp U (fun _ => 1) = 1 := by
  simp [diagOp]

lemma diag_sub (U : unitary (Mat d)) (x y : Fin d → ℝ) :
    diagOp U x - diagOp U y = diagOp U (fun i => x i - y i) := by
  unfold diagOp
  rw [← map_sub]
  simp [Matrix.diagonal_sub]

lemma diag_herm (U : unitary (Mat d)) (x : Fin d → ℝ) :
    (diagOp U x).IsHermitian := by
  change star (diagOp U x) = diagOp U x
  simp only [diagOp, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Pi.star_def, Complex.star_def, Complex.conj_ofReal]

lemma diag_nonneg (U : unitary (Mat d)) (x : Fin d → ℝ) (hx : ∀ i, 0 ≤ x i) :
    0 ≤ diagOp U x := by
  have hd : (diagonal (fun i => (x i : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i => by exact_mod_cast hx i
  rw [diagOp, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact (hd.mul_mul_conjTranspose_same _).nonneg

lemma diag_trace (U : unitary (Mat d)) (x : Fin d → ℝ) :
    (diagOp U x).trace.re = ∑ i, x i := by
  rw [diagOp, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    show star (U : Mat d) * U = 1 from U.property.1, Matrix.one_mul,
    Matrix.trace_diagonal, Complex.re_sum]
  simp only [Complex.ofReal_re]

lemma diag_inj (U : unitary (Mat d)) :
    Function.Injective (diagOp U) := by
  intro x y h
  have e := (Unitary.conjStarAlgAut ℂ _ U).injective h
  funext i
  exact Complex.ofReal_injective ((Matrix.diagonal_eq_diagonal_iff.mp e) i)

lemma trace_projector {P : Mat d} (hP : P.IsHermitian) (hid : P * P = P) :
    P.trace.re = (P.rank : ℝ) := by
  have h := hid
  rw [spectral hP,diag_mul] at h
  have e := diag_inj _ h
  have hval (i : Fin d) : hP.eigenvalues i = if hP.eigenvalues i ≠ 0 then 1 else 0 := by
    have hi : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := congrFun e i
    by_cases hx : hP.eigenvalues i = 0
    · simp [hx]
    · rw [if_pos hx]
      exact mul_left_cancel₀ hx (hi.trans (mul_one _).symm)
  have ht : P.trace.re = ∑ i, hP.eigenvalues i :=
    (congrArg (fun Y : Mat d => Y.trace.re) (spectral hP)).trans (diag_trace _ _)
  rw [ht, hP.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  calc
    _ = ∑ i, if hP.eigenvalues i ≠ 0 then (1:ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ => hval i
    _ = _ := by rw [← Finset.sum_filter]; simp

end
end ProjectorWitness


namespace SpecBeyondKW
open MixedCloning.Optimal

/- Compare bhiaibogf's private mixEst_isHermitian in the accepted proof
of Theorem 4.8. Here we compute each partial-trace entry directly. -/
lemma kw_estimator_selfadjoint {d r : ℕ} (n : ℕ) (v : Fin d × Fin r → ℂ) :
    (mixEst n v).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  simp only [mixEst, ptrace2, star_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hij : i = j <;> simp [gpsEst, MixedCloning.Optimal.pure,
    Matrix.one_apply, hij, eq_comm, mul_comm]

end SpecBeyondKW


namespace PCA
open Matrix
open scoped ComplexConjugate

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → Fin d → ℂ}

theorem proj_sq (hv : IsOrderedEigenbasis B v) (k : ℕ) :
    topProj v k * topProj v k = topProj v k := by
  ext i j
  have h := KWCompress.twice (k:=k) hv (Pi.single j 1)
  rw [Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h i

theorem proj_tr (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ) (k : ℕ) :
    rtr (topProj v k * A) = ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k),
      expect A (v i) := by
  rw [rtr, topProj, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_mul_comm, expect]
  apply congrArg Complex.re
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    MixedCloning.Optimal.pure, Pi.star_apply, Complex.star_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem proj_rank (hv : IsOrderedEigenbasis B v) {k : ℕ} (hk : k ≤ d) :
    (topProj v k).rank = k := by
  have hr := ProjectorWitness.trace_projector
    (P := topProj v k) (KWCompress.projHerm v k) (proj_sq hv k)
  have ht := proj_tr 1 v k
  rw [Matrix.mul_one, rtr, hr] at ht
  have he (i : Fin d) : expect 1 (v i) = 1 := by
    rw [expect, Matrix.one_mulVec, hv.1, if_pos rfl, Complex.one_re]
  have e : (Finset.univ.filter fun i : Fin d => i.val < k) =
      Finset.univ.image (fun j : Fin k => Fin.castLE hk j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨i.val,h⟩, rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  simp only [he, Finset.sum_const, nsmul_eq_mul, mul_one] at ht
  rw [e, Finset.card_image_of_injective _ (by
    intro i j hij
    exact Fin.ext (congrArg (fun a : Fin d => a.val) hij)),
    Finset.card_univ, Fintype.card_fin] at ht
  exact_mod_cast ht

private lemma weighted_mul (hv : IsOrderedEigenbasis B v) (s : Finset (Fin d))
    (p q : Fin d → ℂ) :
    (∑ i ∈ s, p i • MixedCloning.Optimal.pure (v i)) *
      (∑ j ∈ s, q j • MixedCloning.Optimal.pure (v j)) =
        ∑ i ∈ s, (p i * q i) • MixedCloning.Optimal.pure (v i) := by
  have hp (i j : Fin d) : MixedCloning.Optimal.pure (v i) *
      MixedCloning.Optimal.pure (v j) =
      (if i = j then MixedCloning.Optimal.pure (v i) else 0) := by
    ext a b
    have he := hv.1 i j
    calc
      _ = v i a * (star (v i) ⬝ᵥ v j) * conj (v j b) := by
        simp only [Matrix.mul_apply, MixedCloning.Optimal.pure, dotProduct,
          Pi.star_apply, Complex.star_def, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [he]
        by_cases h : i = j
        · subst j; simp [MixedCloning.Optimal.pure]
        · simp [h]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [smul_mul_assoc, mul_smul_comm, hp, if_pos rfl, smul_smul]
  · intro j _ hj
    rw [smul_mul_assoc, mul_smul_comm, hp, if_neg hj.symm, smul_zero, smul_zero]

theorem part_rank (hv : IsOrderedEigenbasis B v) {k : ℕ} (hk : k ≤ d)
    (h : ∀ i : Fin d, i.val < k → spec A i ≠ 0) : (topPart A v k).rank = k := by
  let s := Finset.univ.filter (fun i : Fin d => i.val < k)
  let q := fun i => (spec A i : ℂ)
  let T := ∑ i ∈ s, (q i)⁻¹ • MixedCloning.Optimal.pure (v i)
  have hleft : topProj v k * topPart A v k = topPart A v k := by
    simpa only [topProj, topPart, s, q, one_smul, one_mul] using
      weighted_mul hv s (fun _ => 1) q
  have hright : topPart A v k * T = topProj v k := by
    refine (weighted_mul hv s q (fun i => (q i)⁻¹)).trans ?_
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 : q i ≠ 0 := by dsimp [q]; exact_mod_cast h i (Finset.mem_filter.mp hi).2
    rw [mul_inv_cancel₀ hi0, one_smul]
  have h₁ := Matrix.rank_mul_le_left (topProj v k) (topPart A v k)
  have h₂ := Matrix.rank_mul_le_left (topPart A v k) T
  rw [hleft, proj_rank hv hk] at h₁
  rw [hright, proj_rank hv hk] at h₂
  exact le_antisymm h₁ h₂

end PCA


namespace PCA
open Matrix
open scoped MatrixOrder

/-- Expanding the partial trace leaves a sum of column projectors with
    nonnegative coefficient and the remaining identity shift (d-r)/n. -/
theorem mix_lo {d r n : ℕ} (v : Fin d × Fin r → ℂ) (hrd : r ≤ d) (hn : 0 < n) :
    (mixEst n v + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
  let W : Matrix (Fin d) (Fin r) ℂ := Matrix.of fun i z => v (i,z)
  let c := ((Fintype.card (Fin d × Fin r) : ℂ) + n) / n
  let b := (((d : ℝ) - r) / n : ℝ)
  have he : mixEst n v + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      c • (W * Wᴴ) + (b : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext i j
    simp only [mixEst, ptrace2, gpsEst, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, MixedCloning.Optimal.pure, Matrix.one_apply,
      Prod.mk.injEq, and_true, Matrix.mul_apply, Matrix.conjTranspose_apply, W,
      Matrix.of_apply, Complex.star_def, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c, b]
    by_cases hij : i = j <;> simp [hij, div_eq_mul_inv]
    ring
  have hc : 0 ≤ c := by
    let a := ((Fintype.card (Fin d × Fin r) : ℝ) + n) / n
    have hr : 0 < a := by unfold a; positivity
    have ht : 0 ≤ (a : ℂ) := by exact_mod_cast hr.le
    simpa only [a, c, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_natCast] using
      ht
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hrd)) (by positivity)
  have hb' : 0 ≤ (b : ℂ) := by exact_mod_cast hb
  rw [he]
  exact ((Matrix.posSemidef_self_mul_conjTranspose W).smul hc).add (Matrix.PosSemidef.one.smul hb')

end PCA


namespace PCA
open Matrix
open scoped MatrixOrder

variable {d : ℕ} {A P Q : Matrix (Fin d) (Fin d) ℂ}

lemma square_pos (ha : A.PosSemidef) (hp : P.IsHermitian) :
    0 ≤ rtr (P * P * A) := by
  have hn := (Complex.nonneg_iff.mp (ha.mul_mul_conjTranspose_same P).trace_nonneg).1
  rw [hp.eq, Matrix.trace_mul_cycle] at hn
  exact hn

lemma rank_bound (P Q : Matrix (Fin d) (Fin d) ℂ) :
    (P-Q).rank ≤ P.rank + Q.rank := by
  unfold Matrix.rank
  have h : LinearMap.range (P-Q).mulVecLin ≤
      LinearMap.range P.mulVecLin ⊔ LinearMap.range Q.mulVecLin := by
    rintro y ⟨x,rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (show P *ᵥ x ∈ LinearMap.range P.mulVecLin from ⟨x,rfl⟩))
      (Submodule.mem_sup_right (show Q *ᵥ x ∈ LinearMap.range Q.mulVecLin from ⟨x,rfl⟩))
  apply le_trans (Submodule.finrank_mono h)
  have hu := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range P.mulVecLin)
    (LinearMap.range Q.mulVecLin)
  omega

lemma proj_error (ha : A.PosSemidef) (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (pi : P*P = P) (qi : Q*Q = Q) :
    rtr ((P-Q)*(P-Q)*A) ≤ 2 * (rtr (P*A) + rtr (Q*A)) := by
  have h := square_pos ha (hp.add hq)
  have hid : (P+Q)*(P+Q) = (P+Q)+(P+Q) - (P-Q)*(P-Q) := by
    simp only [add_mul,mul_add,sub_mul,mul_sub,pi,qi]
    abel
  rw [hid,sub_mul,add_mul,add_mul] at h
  simp only [rtr,Matrix.trace_add,Matrix.trace_sub,Complex.add_re,Complex.sub_re] at h ⊢
  linarith only [h]

lemma comp_error (ha : A.PosSemidef) (hp : P.IsHermitian) (hq : Q.IsHermitian)
    (pi : P*P = P) (qi : Q*Q = Q) :
    rtr ((P-Q)*(P-Q)*A) ≤ 2 * (rtr A - rtr (P*A) + (rtr A - rtr (Q*A))) := by
  have h := proj_error ha (isHermitian_one.sub hq) (isHermitian_one.sub hp)
    (by simp [sub_mul,mul_sub,qi]) (by simp [sub_mul,mul_sub,pi])
  rw [show (1-Q)-(1-P) = P-Q by abel, sub_mul 1, sub_mul 1, one_mul] at h
  simp only [rtr,Matrix.trace_sub,Complex.sub_re] at h ⊢
  linarith only [h]
end PCA


namespace KWFan

open SpecBeyondKW Matrix
open scoped Matrix ComplexConjugate

/-- Subtract the eigenvalue in the last retained position. Positive
    differences are capped using the column bound, negative ones by zero. -/
private lemma prefix_cap {d : ℕ} (z p : Fin d → ℝ) (hz : Antitone z)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (k : ℕ) (hk : k ≤ d) (hk0 : k ≠ 0)
    (ht : (∑ i, p i) = ∑ _i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (1:ℝ)) :
    (∑ i, z i * p i) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), z i := by
  let c := z ⟨k-1, by omega⟩
  have h : (∑ i, (z i - c) * p i) ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), (z i - c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i.val < k
    · rw [if_pos hi]
      have hle : c ≤ z i := hz (show i ≤ ⟨k-1,by omega⟩ from Fin.le_def.mpr (by simp; omega))
      exact mul_le_of_le_one_right (sub_nonneg.mpr hle) (h1 i)
    · rw [if_neg hi]
      have hle : z i ≤ c := hz (show (⟨k-1,by omega⟩ : Fin d) ≤ i from Fin.le_def.mpr (by simp; omega))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (h0 i)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [ht, Finset.mul_sum] at h
  simp only [mul_one] at h
  exact (sub_le_sub_iff_right _).mp h

theorem spec_anti {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    Antitone (spec A) := by
  intro i j hij
  rw [spec, dif_pos hA]
  exact hA.eigenvalues₀_antitone (Fin.le_def.mpr (Fin.le_def.mp hij))

private lemma change_basis_mass {d : ℕ} {u v : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (i : Fin d) :
    (∑ j, ‖star (u j) ⬝ᵥ v i‖ ^ 2) = 1 := by
  rw [parseval hu, ← self_re, hv]
  simp

theorem bound {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u v : Fin d → Fin d → ℂ}
    (hA : A.IsHermitian) (hu : IsOrderedEigenbasis A u)
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (k : ℕ) (hk : k ≤ d) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), expect A (v i)) ≤
    ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), spec A i := by
  by_cases hk0 : k = 0
  · simp [hk0]
  let S := Finset.univ.filter (fun i : Fin d => i.val < k)
  let p (j : Fin d) : ℝ := ∑ i ∈ S, ‖star (u j) ⬝ᵥ v i‖ ^ 2
  have h0 (j : Fin d) : 0 ≤ p j :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 (j : Fin d) : p j ≤ 1 := by
    calc
      p j ≤ ∑ i, ‖star (u j) ⬝ᵥ v i‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ i, ‖star (v i) ⬝ᵥ u j‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← conj_pair, norm_star]
      _ = 1 := change_basis_mass hv hu.1 j
  have ht : (∑ j, p j) = ∑ _i ∈ S, (1:ℝ) := by
    unfold p
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => change_basis_mass hu.1 hv i
  calc
    _ = ∑ j, spec A j * p j := by
      simp_rw [expansion hu]
      rw [Finset.sum_comm]
      simp only [p, S, Finset.mul_sum]
    _ ≤ _ := prefix_cap (spec A) p (spec_anti hA) h0 h1 k hk hk0 ht

end KWFan
namespace KW413Rank

lemma count {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ} (hO : O.IsHermitian) :
    (Finset.univ.filter fun i => hO.eigenvalues i ≠ 0).card = O.rank := by
  rw [hO.rank_eq_card_non_zero_eigs, Fintype.card_subtype]

lemma unit_col {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ} (hO : O.IsHermitian) (j : Fin d) :
    (∑ i, ‖hO.eigenvectorUnitary i j‖ ^ 2) = 1 := by
  simp_rw [hO.eigenvectorUnitary_apply]
  rw [← EuclideanSpace.norm_sq_eq, hO.eigenvectorBasis.norm_eq_one, one_pow]

end KW413Rank

namespace KW413Sum

lemma bound_sharp {d : ℕ} (x a b : Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, |b i| ≤ 432 * Real.sqrt (t * (a i + t))) :
    |∑ i, x i * b i| ≤ 432 * Real.sqrt (t * ((Finset.univ.filter fun i => x i ≠ 0).card : ℝ) *
         ((∑ i, x i ^ 2 * a i) + t * ∑ i, x i ^ 2)) := by
  classical
  let s := Finset.univ.filter fun i => x i ≠ 0
  let f : Fin d → ℝ := fun i => x i * b i
  have hs : s ⊆ Finset.univ := Finset.filter_subset _ _
  have hz (i : Fin d) (hi : i ∈ Finset.univ) (hni : i ∉ s) : f i = 0 := by
    have hx : x i = 0 := by
      by_contra hn
      exact hni (Finset.mem_filter.mpr ⟨hi,hn⟩)
    simp [f,hx]
  have he : ∑ i ∈ s, f i = ∑ i, f i := Finset.sum_subset hs hz
  have he2 : ∑ i ∈ s, f i ^ 2 = ∑ i, f i ^ 2 := by
    apply Finset.sum_subset hs
    intro i hi hni
    rw [hz i hi hni]
    norm_num
  have cs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, he, he2] at cs
  have hterm (i : Fin d) : f i ^ 2 ≤ 432^2*t*(x i^2*a i + t*x i^2) := by
    have hu := pow_le_pow_left₀ (abs_nonneg (b i)) (hb i) 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg ht (add_nonneg (ha i) ht))] at hu
    calc
      f i ^ 2 = x i ^ 2 * b i ^ 2 := mul_pow _ _ _
      _ ≤ x i ^ 2 * (432 ^ 2 * (t * (a i + t))) :=
        mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = _ := by ring
  have hs2 : ∑ i, f i ^ 2 ≤ 432^2*t*((∑ i, x i^2*a i) + t*∑ i, x i^2) := by
    have ht_sum : t * ∑ i, x i ^ 2 = ∑ i, t * x i ^ 2 := by rw [Finset.mul_sum]
    rw [ht_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hterm i
  have hn : 0 ≤ t * (s.card : ℝ) * ((∑ i, x i^2*a i) + t*∑ i, x i^2) := by
    have hsum : 0 ≤ ∑ i, x i^2*a i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (ha i)
    positivity
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hn]
  calc
    _ ≤ (s.card : ℝ) * ∑ i, f i ^ 2 := cs
    _ ≤ (s.card : ℝ) * (432^2*t*((∑ i, x i^2*a i) + t*∑ i, x i^2)) :=
      mul_le_mul_of_nonneg_left hs2 (by positivity)
    _ = _ := by ring

lemma bound {d : ℕ} (x a b : Fin d → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, |b i| ≤ 432 * Real.sqrt (t * (a i + t))) :
    |∑ i, x i * b i| ≤ 2 * 432 * Real.sqrt (t * ((Finset.univ.filter fun i => x i ≠ 0).card : ℝ) *
         ((∑ i, x i ^ 2 * a i) + t * ∑ i, x i ^ 2)) := by
  exact (bound_sharp x a b t ht ha hb).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))

end KW413Sum

namespace KW413Trace
variable {d : ℕ} {O : Matrix (Fin d) (Fin d) ℂ}

lemma expand (U : Matrix (Fin d) (Fin d) ℂ) (x : Fin d → ℝ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (U * diagonal (fun i => (x i : ℂ)) * star U * A).trace.re =
    ∑ i, x i * (star (fun j => U j i) ⬝ᵥ A *ᵥ (fun j => U j i)).re := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1

lemma first (h : O.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ) :
    (O * A).trace.re = ∑ i, h.eigenvalues i *
      (star (fun j => h.eigenvectorUnitary j i) ⬝ᵥ A *ᵥ (fun j => h.eigenvectorUnitary j i)).re := by
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact expand _ h.eigenvalues A

lemma second (h : O.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ) :
    (O * O * A).trace.re = ∑ i, h.eigenvalues i ^ 2 *
      (star (fun j => h.eigenvectorUnitary j i) ⬝ᵥ A *ᵥ (fun j => h.eigenvectorUnitary j i)).re := by
  conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal,
      Unitary.conjStarAlgAut_apply]
  have hx : (fun i => (RCLike.ofReal ∘ h.eigenvalues) i *
      (RCLike.ofReal ∘ h.eigenvalues) i : Fin d → ℂ) =
      fun i => ((h.eigenvalues i ^ 2 : ℝ) : ℂ) := by
    ext1 i
    simp [pow_two]
  rw [hx]
  exact expand _ (fun i => h.eigenvalues i ^ 2) A

lemma squares (h : O.IsHermitian) :
    (O * O).trace.re = ∑ i, h.eigenvalues i ^ 2 := by
  conv_lhs => rw [h.spectral_theorem, ← map_mul, Matrix.diagonal_mul_diagonal,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose,
    show (↑h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)ᴴ * h.eigenvectorUnitary = 1 from
      h.eigenvectorUnitary.property.1, Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
  simp [pow_two]
end KW413Trace

namespace SpecBeyondKW

open MixedCloning.Optimal

lemma kw413_single {d n : ℕ} {ρ R : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hrel : RelErr 432 n ρ R)
    (O : Matrix (Fin d) (Fin d) ℂ) (hO : O.IsHermitian) :
    |rtr (O * (R - ρ))| ≤ 432 *
      Real.sqrt ((d / n : ℝ) * O.rank * (rtr (O * O * ρ) + (d / n : ℝ) * rtr (O * O))) := by
  let u (i : Fin d) : Fin d → ℂ := fun j => hO.eigenvectorUnitary j i
  have hn (i : Fin d) : 0 ≤ expect ρ (u i) :=
    (Complex.nonneg_iff.mp (hρ.dotProduct_mulVec_nonneg (u i))).1
  have h := KW413Sum.bound_sharp hO.eigenvalues (fun i => expect ρ (u i))
    (fun i => expect (R - ρ) (u i)) (d / n) (by positivity) hn
    (fun i => hrel (u i) (KW413Rank.unit_col hO i))
  rw [KW413Rank.count hO] at h
  unfold rtr
  rw [KW413Trace.first hO, KW413Trace.second hO ρ, KW413Trace.squares hO]
  exact h

end SpecBeyondKW


namespace PCA
open Matrix
open scoped MatrixOrder

variable {d k n : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
  {u v : Fin d → Fin d → ℂ}

lemma head_tr (hu : IsOrderedEigenbasis A u) (k : ℕ) :
    rtr (topProj u k * A) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < k), spec A i := by
  rw [proj_tr]
  exact Finset.sum_congr rfl (fun i _ => KWCompress.eigen_expect hu i)

lemma tail_tr (ha : A.IsHermitian) (hu : IsOrderedEigenbasis A u) (k : ℕ) :
    rtr A - rtr (topProj u k * A) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec A i := by
  rw [head_tr hu, sub_eq_iff_eq_add, rtr, ← KWMeet.trace ha]
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin d => k ≤ i.val) (spec A)).symm

/-- Compare the selected subspace with the optimal one using just the
    difference of projectors as a single, outcome-dependent observable. -/
theorem loss (ha : A.PosSemidef) (hb : B.IsHermitian) (hr : RelErr 432 n A B)
    (hv : IsOrderedEigenbasis B v) (hu : IsOrderedEigenbasis A u) (hk : k ≤ d) :
    let X := rtr A - rtr (topProj v k * A)
    let Y := rtr A - rtr (topProj u k * A)
    let q := (k * d / n : ℝ)
    X - Y ≤ 432 * Real.sqrt (2 * q * (2 * (X + Y) + 4 * q)) := by
  intro X Y q
  let P := topProj v k
  let Q := topProj u k
  let O := P - Q
  have hp : P.IsHermitian := KWCompress.projHerm v k
  have hq : Q.IsHermitian := KWCompress.projHerm u k
  have pi : P * P = P := proj_sq hv k
  have qi : Q * Q = Q := proj_sq hu k
  have ho : O.IsHermitian := hp.sub hq
  have tv : rtr (Q*B) ≤ rtr (P*B) := by
    rw [show Q = topProj u k from rfl, proj_tr, show P = topProj v k from rfl,head_tr hv]
    exact KWFan.bound hb hv hu.1 k hk
  have hdiff : X - Y ≤ |rtr (O * (B - A))| := by
    apply le_trans _ (le_abs_self _)
    change (rtr A - rtr (P*A)) - (rtr A - rtr (Q*A)) ≤ rtr ((P-Q)*(B-A))
    simp only [sub_mul,mul_sub,rtr,Matrix.trace_sub,Complex.sub_re] at tv ⊢
    linarith only [tv]
  apply le_trans hdiff
  apply le_trans (kw413_single ha hr O ho)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have rp : P.rank = k := proj_rank hv hk
  have rq : Q.rank = k := proj_rank hu hk
  have hO : (O.rank : ℝ) ≤ (k : ℝ) + k := by
    exact_mod_cast (show O.rank ≤ k + k by simpa only [rp,rq] using rank_bound P Q)
  have ht := proj_error (A:=1) Matrix.PosSemidef.one hp hq pi qi
  simp only [Matrix.mul_one, rtr, ProjectorWitness.trace_projector hp pi,
    ProjectorWitness.trace_projector hq qi, rp,rq] at ht
  have he : rtr (O*O) ≤ 4*(k:ℝ) := by
    change ((P-Q)*(P-Q)).trace.re ≤ _
    linarith only [ht]
  have hy : rtr (O*O*A) ≤ 2*(X+Y) := comp_error ha hp hq pi qi
  have hn : 0 ≤ rtr (O*O*A) := square_pos ha ho
  have hz : 0 ≤ rtr (O*O) := by simpa only [Matrix.mul_one] using square_pos Matrix.PosSemidef.one ho
  have hd : 0 ≤ (d/n:ℝ) := by positivity
  have h₁ : (d/n:ℝ) * O.rank ≤ 2*q := by
    refine (mul_le_mul_of_nonneg_left hO hd).trans_eq ?_
    unfold q
    ring
  have h₂ : (d/n:ℝ)*rtr (O*O) ≤ 4*q := by
    refine (mul_le_mul_of_nonneg_left he hd).trans_eq ?_
    unfold q
    ring
  exact mul_le_mul h₁ (add_le_add hy h₂) (add_nonneg hn (mul_nonneg hd hz)) (by unfold q; positivity)
end PCA


namespace PCA

open scoped MatrixOrder

variable {d : ℕ} {ρ σ P : Matrix (Fin d) (Fin d) ℂ}

/-- Reorient the root fidelity so that the square roots enclose the first argument.
The calculation adapts the trace exchange in our proof of Lemma 6.6. -/
private theorem fidelity_flip (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    QAlgorithms.rootFidelity ρ σ =
      (cfc Real.sqrt (CFC.sqrt σ * ρ * CFC.sqrt σ)).trace.re := by
  let R := CFC.sqrt ρ
  let S := CFC.sqrt σ
  have hr : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hr2 : R * R = ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hs2 : S * S = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have hflip := KB.sqrt_exchange (R * S)
  rw [conjTranspose_mul, hr.isHermitian.eq, hs.isHermitian.eq,
    ← mul_assoc (R * S) S R, mul_assoc R S S, hs2, ← mul_assoc (S * R) R S,
    mul_assoc S R R, hr2] at hflip
  have hroot : cfc Real.sqrt ρ = R := by
    unfold R
    rw [CFC.sqrt_eq_real_sqrt _ hρ.nonneg, cfcₙ_eq_cfc]
  rw [QAlgorithms.rootFidelity, hroot, hflip]

/-- Orthogonal compression onto a subspace supporting σ preserves root fidelity. -/
theorem fidelity_compress (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hp : P.IsHermitian) (he : P * σ = σ) :
    QAlgorithms.rootFidelity (P * ρ * P) σ = QAlgorithms.rootFidelity ρ σ := by
  let S := CFC.sqrt σ
  have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs2 : S * S = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have hleft : P * S = S := by
    have hz : (P - 1) * S * ((P - 1) * S)ᴴ = 0 := by
      rw [conjTranspose_mul, hs.isHermitian.eq, ← mul_assoc, mul_assoc (P - 1) S S,
        hs2, sub_mul, he, one_mul, sub_self, zero_mul]
    have ht : (P - 1) * S = 0 := Matrix.self_mul_conjTranspose_eq_zero.mp hz
    rwa [sub_mul, one_mul, sub_eq_zero] at ht
  have hright : S * P = S := by
    have ht := congrArg Matrix.conjTranspose hleft
    rwa [conjTranspose_mul, hs.isHermitian.eq, hp.eq] at ht
  have hc : (P * ρ * P).PosSemidef := by
    simpa only [hp.eq] using hρ.mul_mul_conjTranspose_same P
  have heq : S * (P * ρ * P) * S = S * ρ * S := by
    rw [← mul_assoc, ← mul_assoc, hright, mul_assoc, hleft]
  rw [fidelity_flip hc hσ, fidelity_flip hρ hσ, heq]

/-- The discarded trace is the trace of a positive compression onto the complement. -/
theorem discarded_nonneg (hρ : ρ.PosSemidef) (hp : P.IsHermitian) (hid : P * P = P) :
    0 ≤ rtr ρ - rtr (P * ρ) := by
  have hid' : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hid, sub_self, sub_zero]
  have hn := (hρ.mul_mul_conjTranspose_same (1 - P)).trace_nonneg
  rw [conjTranspose_sub, conjTranspose_one, hp.eq, trace_mul_cycle, hid',
    sub_mul, one_mul, trace_sub] at hn
  exact (Complex.nonneg_iff.mp hn).1

theorem bures_split (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hp : P.IsHermitian) (hid : P * P = P) (he : P * σ = σ) :
    buresDist ρ σ ^ 2 ≤ (rtr ρ - rtr (P * ρ)) + buresDist (P * ρ * P) σ ^ 2 := by
  have ht : rtr (P * ρ * P) = rtr (P * ρ) := by
    unfold rtr
    rw [trace_mul_cycle, hid]
  unfold buresDist
  rw [fidelity_compress hρ hσ hp he, ht]
  by_cases h : 0 ≤ rtr ρ + rtr σ - 2 * QAlgorithms.rootFidelity ρ σ
  · rw [Real.sq_sqrt h]
    have hs (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
      rcases le_total 0 x with h0 | h0
      · exact (Real.sq_sqrt h0).symm.le
      · exact h0.trans (sq_nonneg _)
    linarith only [hs (rtr (P * ρ) + rtr σ - 2 * QAlgorithms.rootFidelity ρ σ)]
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), zero_pow (by decide : 2 ≠ 0)]
    exact add_nonneg (discarded_nonneg hρ hp hid) (sq_nonneg _)

end PCA


namespace PCA

/-- Lift the trace loss estimate to an additive estimate on distance. -/
theorem lift_loss {X Y s b q L : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hq : 0 ≤ q) (hL : 0 ≤ L) (hb : 0 ≤ b) (hbl : b ≤ L * Real.sqrt q)
    (he : s ^ 2 ≤ X + b ^ 2)
    (hd : X - Y ≤ 432 * Real.sqrt (2 * q * (2 * (X + Y) + 4 * q))) :
    s ≤ Real.sqrt Y + (3000 + L) * Real.sqrt q := by
  have hx := Real.sqrt_nonneg X
  have hy := Real.sqrt_nonneg Y
  have hc := Real.sqrt_nonneg q
  have ha := Real.sq_sqrt hX
  have hu := Real.sq_sqrt hY
  have hv := Real.sq_sqrt hq
  have hdist : s ≤ Real.sqrt X + L * Real.sqrt q := by
    apply le_of_sq_le_sq _ (by positivity)
    have hbb := pow_le_pow_left₀ hb hbl 2
    nlinarith only [ha, he, hbb, mul_nonneg hx (mul_nonneg hL hc)]
  have hloss : Real.sqrt X ≤ Real.sqrt Y + 3000 * Real.sqrt q := by
    by_contra! h
    let a := Real.sqrt X + Real.sqrt Y
    have hca : Real.sqrt q < a := by unfold a; linarith
    have hqa : q ≤ a ^ 2 := hv ▸ pow_le_pow_left₀ hc hca.le 2
    have hxy : X + Y ≤ a ^ 2 := by
      unfold a
      nlinarith only [ha, hu, mul_nonneg hx hy]
    have hr : Real.sqrt (2 * q * (2 * (X + Y) + 4 * q)) ≤ 4 * Real.sqrt q * a := by
      have hapos := hc.trans_lt hca
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc
        _ ≤ 2 * q * (8 * a ^ 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (4 * Real.sqrt q * a) ^ 2 := by rw [mul_pow, mul_pow, hv]; ring
    have hlt : 1728 * Real.sqrt q * a < (Real.sqrt X - Real.sqrt Y) * a :=
      mul_lt_mul_of_pos_right (by linarith) (hc.trans_lt hca)
    have hid : (Real.sqrt X - Real.sqrt Y) * a = X - Y := by
      unfold a
      rw [mul_comm, ← sq_sub_sq, ha, hu]
    rw [hid] at hlt
    linarith only [hd, hr, hlt]
  linarith only [hdist, hloss]

end PCA


namespace PCA
open Matrix

/-- Deterministic lifting of the projected Bures estimate, simultaneously
    for every ordered basis, including all choices inside eigenspaces. -/
theorem lift {d n k : ℕ} {A B : Matrix (Fin d) (Fin d) ℂ}
    {v : Fin d → Fin d → ℂ} (hA : QAlgorithms.IsDensityMatrix A)
    (hb : B.IsHermitian) (hn : 0 < n) (hk : k ≤ d)
    (hp : (B + ((d/n:ℝ):ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef)
    (hr : RelErr 432 n A B) (hv : IsOrderedEigenbasis B v)
    {L : ℝ} (hl : 0 < L) (hc :
      buresDist (topProj v k * A * topProj v k) (topPart (rhoTilde n B) v k) ≤
        L * Real.sqrt (k * d / n)) :
    (topPart (rhoTilde n B) v k).PosSemidef ∧
      (topPart (rhoTilde n B) v k).rank = k ∧
      buresDist A (topPart (rhoTilde n B) v k) ≤
        Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec A i) +
          (3000 + L) * Real.sqrt (k * d / n) := by
  have hd := Six.dimpos A hA
  have ht : 0 < (d / n : ℝ) := by positivity
  have hpos (i : Fin d) : 0 < spec (rhoTilde n B) i := by
    rw [Six.shift hb n i]
    linarith only [Six.lower hv (d/n) hp i, ht]
  have hz := Six.head_psd (rhoTilde n B) v k hpos
  refine ⟨hz, part_rank hv hk (fun i _ => (hpos i).ne'), ?_⟩
  have he : topProj v k * topPart (rhoTilde n B) v k = topPart (rhoTilde n B) v k := by
    simpa only [topProj, topPart, one_mul, one_smul] using weighted_mul hv
      (Finset.univ.filter fun i : Fin d => i.val < k) (fun _ => 1)
        (fun i => (spec (rhoTilde n B) i : ℂ))
  obtain ⟨u,hu⟩ := KWMeet.basis hA.1.isHermitian
  have hpp : (topProj v k).IsHermitian := KWCompress.projHerm v k
  have hqq : (topProj u k).IsHermitian := KWCompress.projHerm u k
  have hX := discarded_nonneg hA.1 hpp (proj_sq hv k)
  have hY := discarded_nonneg hA.1 hqq (proj_sq hu k)
  have hs := bures_split hA.1 hz hpp (proj_sq hv k) he
  rw [← tail_tr hA.1.isHermitian hu k]
  exact lift_loss hX hY (by positivity) hl.le (Real.sqrt_nonneg _) hc hs (loss hA.1 hb hr hv hu hk)

theorem sample {K ε : ℝ} {k d n : ℕ} (hK : 0 < K)
    (hk : 1 ≤ k) (hd : k ≤ d) (he : 0 < ε)
    (hb : K ^ 2 * k * d / ε ^ 2 ≤ n) :
    0 < n ∧ K * Real.sqrt (k * d / n) ≤ ε := by
  have hk' : 0 < k := hk
  have hd' : 0 < d := hk'.trans_le hd
  have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) hb
  refine ⟨by exact_mod_cast hn, ?_⟩
  apply le_of_sq_le_sq _ he.le
  rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ k * d / n), ← mul_div_assoc]
  apply (div_le_iff₀ hn).mpr
  rw [← mul_assoc, mul_comm (ε^2)]
  exact (div_le_iff₀ (sq_pos_of_pos he)).mp hb
end PCA


theorem solution :
    (∃ K : ℝ, 0 < K ∧ ∀ (d r n : ℕ) (hn : 0 < n) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) (k : ℕ), 1 ≤ k → k ≤ d →
      mixJoint d r n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
        buresDist ρ (topPart (rhoTilde n (mixEst n p.2)) v k) ≤
          Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec ρ i) + K * Real.sqrt (k * d / n)} ≥
        ENNReal.ofReal 0.99) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d r n : ℕ) (hrd : r ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (ψ₀ : Fin d × Fin r → ℂ) (hψ₀ : IsPurification ρ ψ₀) (k : ℕ), 1 ≤ k → k ≤ d →
      ∀ ε : ℝ, 0 < ε → C₀ * k * d / ε ^ 2 ≤ n →
      mixJoint d r n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
        (topPart (rhoTilde n (mixEst n p.2)) v k).PosSemidef ∧
          (topPart (rhoTilde n (mixEst n p.2)) v k).rank = k ∧
          buresDist ρ (topPart (rhoTilde n (mixEst n p.2)) v k) ≤
            Real.sqrt (∑ i ∈ Finset.univ.filter (fun i : Fin d => k ≤ i.val), spec ρ i) + ε} ≥
        ENNReal.ofReal 0.99) := by
  obtain ⟨L,hL,hproject⟩ := pca66 432 (by norm_num)
  let K := 3000 + L
  have hK : 0 < K := by unfold K; positivity
  constructor
  · refine ⟨K,hK,?_⟩
    intro d r n hn hrd ρ hρ ψ hψ k _ hk
    refine le_trans (theorem_4_8 d r n hn hrd ρ hρ ψ hψ) (measure_mono ?_)
    intro p hp v hv
    have hb := kw_estimator_selfadjoint n p.2
    have hs := PCA.mix_lo p.2 hrd hn
    exact (PCA.lift hρ hb hn hk hs hp hv hL
      (hproject d n k ρ _ v hn hρ hb hs hp hv hk)).2.2
  · refine ⟨K^2, sq_pos_of_pos hK, ?_⟩
    intro d r n hrd ρ hρ ψ hψ k hk1 hk ε he hbnd
    obtain ⟨hn,hlim⟩ := PCA.sample hK hk1 hk he hbnd
    refine le_trans (theorem_4_8 d r n hn hrd ρ hρ ψ hψ) (measure_mono ?_)
    intro p hp v hv
    have hb := kw_estimator_selfadjoint n p.2
    have hs := PCA.mix_lo p.2 hrd hn
    obtain ⟨hz,hr,hd⟩ := PCA.lift hρ hb hn hk hs hp hv hL
      (hproject d n k ρ _ v hn hρ hb hs hp hv hk)
    exact ⟨hz,hr,le_trans hd (add_le_add_right hlim _)⟩
