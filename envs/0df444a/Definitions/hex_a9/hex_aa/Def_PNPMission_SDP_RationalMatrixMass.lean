-- Prove2me | Definitions.hex_a9.hex_aa.Def_PNPMission_SDP_RationalMatrixMass
-- name    : PNPMission_SDP_RationalMatrixMass
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:05:10.520194+00:00
-- url     : https://prove2.me/theorems/a9aa7c15-1fa2-5293-8da4-e4b8be028ed3
-- title:
--   SDP solver work: Rational Matrix Mass
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalMatrixMass.lean`).
--
--   Rational entrywise absolute sums for finite perturbation estimates.
--   All bounds are proved by finite sums; no real analytic oracle is used.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalMatrixMass.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Rational entrywise absolute sums for finite perturbation estimates.
All bounds are proved by finite sums; no real analytic oracle is used. -/
import Definitions.hex_e5.hex_cc.Def_PNPMission_SDP_RationalGaussJordan

open Matrix
namespace PNPMission.RationalMatrixMass

def vMass {n : ℕ} (v : Fin n → ℚ) : ℚ := ∑ i,|v i|
def mMass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : ℚ := ∑ i,∑ j,|A i j|

theorem vMass_nonneg {n : ℕ} (v : Fin n → ℚ) : 0 ≤ vMass v :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)
theorem mMass_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : 0 ≤ mMass A :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem entry_le_vMass {n : ℕ} (v : Fin n → ℚ) (i : Fin n) : |v i| ≤ vMass v :=
  Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
theorem row_le_mMass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    (∑ j,|A i j|) ≤ mMass A :=
  Finset.single_le_sum (fun l _ => Finset.sum_nonneg (fun j _ => abs_nonneg (A l j))) (Finset.mem_univ i)
theorem entry_le_mMass {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (i j : Fin n) :
    |A i j| ≤ mMass A :=
  (Finset.single_le_sum (fun l _ => abs_nonneg (A i l)) (Finset.mem_univ j)).trans (row_le_mMass A i)

theorem vMass_eq_zero {n : ℕ} (v : Fin n → ℚ) (h : vMass v=0) : v=0 := by
  funext i
  have hh := entry_le_vMass v i
  rw [h] at hh
  exact abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))

@[simp] theorem vMass_neg {n : ℕ} (v : Fin n → ℚ) : vMass (-v)=vMass v := by
  simp [vMass]
theorem mMass_sub_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) : mMass (A-B)=mMass (B-A) := by
  simp only [mMass,Matrix.sub_apply,abs_sub_comm]

theorem mMass_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    mMass (A-B) ≤ mMass A+mMass B := by
  simp only [mMass,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact abs_sub _ _

theorem vMass_entry_bound {n : ℕ} (v : Fin n → ℚ) (d : ℚ) (hv : ∀ i,|v i| ≤ d) :
    vMass v ≤ (n:ℚ)*d := by
  calc vMass v ≤ ∑ _i : Fin n,d := Finset.sum_le_sum (fun i _ => hv i)
    _ = _ := by simp

theorem mMass_entry_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (d : ℚ)
    (hA : ∀ i j,|A i j| ≤ d) : mMass A ≤ (n:ℚ)^2*d := by
  calc mMass A ≤ ∑ _i : Fin n,∑ _j : Fin n,d := by
        apply Finset.sum_le_sum
        intro i _
        exact Finset.sum_le_sum (fun j _ => hA i j)
    _ = _ := by simp; ring

theorem mMass_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    mMass (A*B) ≤ mMass A*mMass B := by
  calc mMass (A*B) ≤ ∑ i : Fin n,∑ j : Fin n,∑ l : Fin n,|A i l| * |B l j| := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        simpa only [Matrix.mul_apply,abs_mul] using
          (Finset.abs_sum_le_sum_abs (fun l : Fin n => A i l*B l j) Finset.univ)
    _ = ∑ i : Fin n,∑ l : Fin n,|A i l| * (∑ j : Fin n,|B l j|) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ ≤ ∑ i : Fin n,∑ l : Fin n,|A i l| * mMass B := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro l _
        exact mul_le_mul_of_nonneg_left (row_le_mMass B l) (abs_nonneg _)
    _ = mMass A*mMass B := by simp only [mMass,Finset.sum_mul]

theorem vMass_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (v : Fin n → ℚ) :
    vMass (A *ᵥ v) ≤ mMass A*vMass v := by
  calc vMass (A *ᵥ v) ≤ ∑ i : Fin n,∑ j : Fin n,|A i j| * |v j| := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Matrix.mulVec,dotProduct,abs_mul] using
          (Finset.abs_sum_le_sum_abs (fun j : Fin n => A i j*v j) Finset.univ)
    _ ≤ ∑ i : Fin n,∑ j : Fin n,|A i j| * vMass v := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (entry_le_vMass v j) (abs_nonneg _)
    _ = mMass A*vMass v := by simp only [mMass,Finset.sum_mul]

/-- A mass-small perturbation of an explicitly invertible rational matrix
is invertible. This proof uses rational injectivity, not a real inverse oracle. -/
theorem perturb_isUnit {n : ℕ} (L M K : Matrix (Fin n) (Fin n) ℚ)
    (hKL : K*L=1) (hsmall : mMass K*mMass (M-L) ≤ 1/2) : IsUnit M := by
  let F := K*(M-L)
  have hF : mMass F ≤ 1/2 := (mMass_mul K (M-L)).trans hsmall
  have hKM : K*M=1+F := by dsimp [F]; rw [Matrix.mul_sub,hKL]; abel
  have kernel : ∀ x : Fin n → ℚ,M *ᵥ x=0 → x=0 := by
    intro x hx
    have hh := congrArg (fun v => K *ᵥ v) hx
    rw [Matrix.mulVec_mulVec,hKM,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at hh
    have he : x=-(F *ᵥ x) := eq_neg_of_add_eq_zero_left hh
    have hmass : vMass x ≤ mMass F*vMass x := by
      calc vMass x = vMass (F *ᵥ x) := by conv_lhs => rw [he]; rw [vMass_neg]
        _ ≤ _ := vMass_mulVec F x
    have hprod := mul_le_mul_of_nonneg_right hF (vMass_nonneg x)
    apply vMass_eq_zero x
    nlinarith [vMass_nonneg x]
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  apply sub_eq_zero.mp
  apply kernel
  rw [Matrix.mulVec_sub,hxy,sub_self]

/-- The perturbed inverse has at most twice the original inverse's mass. -/
theorem inverse_perturb_mass {n : ℕ} (L M K J : Matrix (Fin n) (Fin n) ℚ)
    (hKL : K*L=1) (hJM : J*M=1) (hsmall : mMass (M-L)*mMass K ≤ 1/2) :
    mMass J ≤ 2*mMass K := by
  have hLK : L*K=1 := mul_eq_one_comm.mp hKL
  have he : J*(M-L)*K=K-J := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hJM,Matrix.one_mul,Matrix.mul_assoc J L K,hLK,Matrix.mul_one]
  have hJ : J=K-J*(M-L)*K := by rw [he]; abel
  have hh : mMass J ≤ mMass K+(mMass J*mMass (M-L))*mMass K := by
    calc mMass J = mMass (K-J*(M-L)*K) := congrArg mMass hJ
      _ ≤ mMass K+mMass (J*(M-L)*K) := mMass_sub_le _ _
      _ ≤ mMass K+(mMass J*mMass (M-L))*mMass K := by
        have h1 := mMass_mul (J*(M-L)) K
        have h2 := mul_le_mul_of_nonneg_right (mMass_mul J (M-L)) (mMass_nonneg K)
        linarith
  have hprod := mul_le_mul_of_nonneg_left hsmall (mMass_nonneg J)
  nlinarith

end PNPMission.RationalMatrixMass


