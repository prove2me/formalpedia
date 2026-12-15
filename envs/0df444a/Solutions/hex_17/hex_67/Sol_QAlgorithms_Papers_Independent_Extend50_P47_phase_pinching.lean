-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P47.phase_pinching
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-15T20:06:23.972788+00:00
-- url     : https://prove2.me/submissions/e1ea775d-b710-48f4-9997-445e795bf9e5

import Definitions.hex_d8.hex_84.Def_QAlgorithms_Papers_Independent_Extend50_P47
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
open QAlgorithms Matrix MeasureTheory QAlgorithms.Papers.Independent.Extend50.P47
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace CollectivePhase
abbrev wt {n : ℕ} (x : Qubits n) := bitHammingWeight x
def freq {n : ℕ} (x : Qubits n) : ℤ := 2*(wt x : ℤ)-n
def wave (m : ℤ) (t : ℝ) : ℂ := Complex.exp ((Complex.I*(m:ℂ)/2)*(t:ℂ))
private theorem rotation (n : ℕ) (t : ℝ) : collectiveZRotation n t = diagonal (fun x => wave (freq x) t) := by
  unfold collectiveZRotation wave freq wt
  congr 1; funext x; congr 1; push_cast; ring

private theorem wave_integral (m : ℤ) :
    (4*Real.pi:ℂ)⁻¹ * (∫ t in (0:ℝ)..4*Real.pi, wave m t) = if m=0 then 1 else 0 := by
  by_cases hm : m=0
  · subst m; simp [wave,Complex.real_smul]; field_simp [Real.pi_ne_zero]
  · rw [if_neg hm]; unfold wave
    rw [integral_exp_mul_complex (by exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)) (by norm_num))]
    have e : Complex.I*(m:ℂ)/2*(↑(4*Real.pi:ℝ):ℂ) = (m:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by push_cast; ring
    rw [e,Complex.exp_int_mul_two_pi_mul_I]; simp

private theorem integral_entry {S : Type*} [Fintype S] [DecidableEq S] (f : ℝ → Matrix S S ℂ)
    (h : Continuous f) (i j : S) :
    (∫ t in (0:ℝ)..4*Real.pi, f t) i j = ∫ t in (0:ℝ)..4*Real.pi, f t i j := by
  let L : Matrix S S ℂ →L[ℂ] ℂ :=
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_apply_apply i j }
  exact (L.intervalIntegral_comp_comm (h.intervalIntegrable _ _)).symm

private theorem rot_cont (n : ℕ) : Continuous (collectiveZRotation n) := by
  apply continuous_matrix; intro x y
  simp_rw [rotation]; by_cases e : x=y
  · subst y; simp only [diagonal_apply_eq]; unfold wave; fun_prop
  · simp [diagonal_apply_ne _ e,continuous_const]

theorem average_entry {n : ℕ} (x y : Qubits n) : collectiveZAverage n x y =
    if x=y ∧ freq x=0 then 1 else 0 := by
  unfold collectiveZAverage
  rw [Matrix.smul_apply,integral_entry _ (rot_cont n),smul_eq_mul]
  simp_rw [rotation]
  by_cases e : x=y
  · subst y; simpa using wave_integral (freq x)
  · simp [e,diagonal_apply_ne _ e]

theorem average_even {n k : ℕ} (hn : n=2*k) : collectiveZAverage n=weightProjector n k := by
  ext x y; rw [average_entry]; by_cases e : x=y
  · subst y; simp only [true_and,weightProjector,diagonal_apply_eq]; congr 1
    simp only [freq,wt]; exact propext (by omega)
  · simp [weightProjector,e,diagonal_apply_ne _ e]

theorem average_odd {n : ℕ} (hn : Odd n) : collectiveZAverage n=0 := by
  obtain ⟨k,hk⟩ := hn
  ext x y; rw [average_entry,if_neg]; rfl
  rintro ⟨_,h⟩; unfold freq at h; omega

private theorem wave_conj (m : ℤ) (t : ℝ) : conj (wave m t)=wave (-m) t := by
  unfold wave; rw [← Complex.exp_conj]; congr 1; push_cast; simp; left
  rw [show (starRingEnd ℂ) (2:ℂ)=2 by exact map_ofNat _ _]

private theorem twirl_coeff {n : ℕ} (A : Matrix (Qubits n) (Qubits n) ℂ) (x y : Qubits n) (t : ℝ) :
    (collectiveZRotation n t*A*(collectiveZRotation n t)ᴴ) x y =
    wave (freq x-freq y) t * A x y := by
  rw [rotation,diagonal_conjTranspose,mul_diagonal,diagonal_mul]
  change wave (freq x) t * A x y * conj (wave (freq y) t) = _
  rw [wave_conj,mul_right_comm]; unfold wave; rw [← Complex.exp_add]; push_cast; ring_nf

theorem twirl_entry {n : ℕ} (A : Matrix (Qubits n) (Qubits n) ℂ) (x y : Qubits n) :
    collectiveZTwirl n A x y = if wt x=wt y then A x y else 0 := by
  unfold collectiveZTwirl
  have hc : Continuous (fun t => collectiveZRotation n t * A * (collectiveZRotation n t)ᴴ) := ((rot_cont n).mul continuous_const).mul (rot_cont n).matrix_conjTranspose
  rw [Matrix.smul_apply,integral_entry _ hc,smul_eq_mul]
  simp_rw [twirl_coeff]
  rw [intervalIntegral.integral_mul_const,← mul_assoc,wave_integral]
  by_cases h : wt x=wt y
  · simp [freq,h]
  · have ne : freq x-freq y ≠ 0 := by unfold freq; omega
    simp [h,ne]

theorem pinch {n : ℕ} (A : Matrix (Qubits n) (Qubits n) ℂ) : collectiveZTwirl n A =
    ∑ k : Fin (n+1), weightProjector n k.val * A * weightProjector n k.val := by
  ext x y
  rw [twirl_entry,Matrix.sum_apply]
  have hx : wt x < n+1 := by
    have h := Finset.card_filter_le (s := Finset.univ) (fun i => x i=true)
    simpa [wt,bitHammingWeight] using Nat.lt_succ_of_le h
  let j : Fin (n+1) := ⟨_,hx⟩
  rw [Finset.sum_eq_single j]
  · simp [weightProjector,mul_diagonal,diagonal_mul,j,wt,eq_comm]
  · intro k _ h
    have ne : wt x ≠ k.val := fun e => h (Fin.ext e.symm)
    change bitHammingWeight x ≠ k.val at ne
    simp [weightProjector,mul_diagonal,diagonal_mul,ne]
  · simp
end CollectivePhase
end

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P47

open scoped ComplexConjugate ComplexOrder Matrix Matrix.Norms.L2Operator Manifold ContDiff

open MeasureTheory

open QAlgorithms.Papers.Independent.Information100.P60 (Mat)

open QAlgorithms.Papers.Independent.Information100.P56 (normalizedChoi)

variable {G S R P T A B C D R2 S2 : Type*}

variable [Fintype G] [Group G] [DecidableEq G]

variable [Fintype S] [DecidableEq S] [Nonempty S]

variable [Fintype R] [DecidableEq R] [Nonempty R]

variable [Fintype P] [DecidableEq P] [Nonempty P]

variable [Fintype T] [DecidableEq T] [Nonempty T]

variable [Fintype A] [DecidableEq A] [Nonempty A]

variable [Fintype B] [DecidableEq B] [Nonempty B]

variable [Fintype C] [DecidableEq C] [Nonempty C]

variable [Fintype D] [DecidableEq D] [Nonempty D]

variable [Fintype R2] [DecidableEq R2] [Nonempty R2]

variable [Fintype S2] [DecidableEq S2] [Nonempty S2]

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.su2BorelSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2MeasurableSpace

attribute [local instance] QAlgorithms.Papers.Independent.Extend50.P47.u2BorelSpace

/-- PDF pp.27–28, (197)–(202): collective dephasing is pinching in all weight
blocks, and its fixed states are block diagonal, not necessarily single-sector. -/
theorem _root_.solution (n : ℕ) :
    (∀ rho : Mat (Qubits n), collectiveZTwirl n rho =
      ∑ k : Fin (n + 1), weightProjector n k.val * rho * weightProjector n k.val) ∧
    (∀ rho : Mat (Qubits n), IsDensityMatrix rho →
      (collectiveZTwirl n rho = rho ↔ ∀ x y, bitHammingWeight x ≠ bitHammingWeight y → rho x y = 0)) := by
  refine ⟨fun rho => CollectivePhase.pinch rho,?_⟩
  intro rho _; constructor
  · intro eq x y h
    have e := congrArg (fun A : Mat (Qubits n) => A x y) eq
    simpa [CollectivePhase.twirl_entry,CollectivePhase.wt,h] using e.symm
  · intro h; ext x y; rw [CollectivePhase.twirl_entry]
    split <;> rename_i e
    · rfl
    · exact (h x y e).symm

end QAlgorithms.Papers.Independent.Extend50.P47

end
