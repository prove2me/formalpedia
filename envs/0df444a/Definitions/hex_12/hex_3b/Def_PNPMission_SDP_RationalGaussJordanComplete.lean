-- Prove2me | Definitions.hex_12.hex_3b.Def_PNPMission_SDP_RationalGaussJordanComplete
-- name    : PNPMission_SDP_RationalGaussJordanComplete
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:05:10.636155+00:00
-- url     : https://prove2.me/theorems/123b213b-fa34-5c14-84fb-f32fac647496
-- title:
--   SDP solver work: Rational Gauss Jordan Complete
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/RationalGaussJordanComplete.lean`).
--
--   Completeness of the pivoted rational elimination algorithm.
--   Invertibility is used in proofs only; the executable algorithm never computes
--   Mathlib's determinant/adjugate inverse. No bit-complexity theorem is claimed.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/RationalGaussJordanComplete.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

/- Completeness of the pivoted rational elimination algorithm.
Invertibility is used in proofs only; the executable algorithm never computes
Mathlib's determinant/adjugate inverse. No bit-complexity theorem is claimed. -/
import Definitions.hex_e5.hex_cc.Def_PNPMission_SDP_RationalGaussJordan
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.List.FinRange

open Matrix
namespace PNPMission.RationalGaussJordan

def Prefix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (t : ℕ) : Prop :=
  ∀ i l, l.val<t → C i l=(1:Matrix (Fin n) (Fin n) ℚ) i l

/-- A vector supported on completed columns is fixed by the reduced matrix. -/
theorem prefix_mulVec {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (t : ℕ)
    (hP : Prefix C t) (v : Fin n → ℚ) (hv : ∀ l,t ≤ l.val → v l=0) : C *ᵥ v=v := by
  calc C *ᵥ v = (1:Matrix (Fin n) (Fin n) ℚ) *ᵥ v := by
        ext i
        simp only [Matrix.mulVec,dotProduct]
        apply Finset.sum_congr rfl
        intro l _
        by_cases hl : l.val<t
        · rw [hP i l hl]
        · rw [hv l (by omega),mul_zero,mul_zero]
    _ = v := Matrix.one_mulVec _

theorem exists_pivot {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (j : Fin n)
    (hC : IsUnit C) (hP : Prefix C j.val) : ∃ p,j.val ≤ p.val ∧ C p j ≠ 0 := by
  by_contra hn
  have hz : ∀ i,j.val ≤ i.val → C i j=0 := by
    intro i hi
    by_contra hc
    exact hn ⟨i,hi,hc⟩
  let w : Fin n → ℚ := fun l => if l.val<j.val then C l j else 0
  have hw : C *ᵥ w=w := prefix_mulVec C j.val hP w (by intro l hl; simp only [w,if_neg (not_lt.mpr hl)])
  have hj : C *ᵥ Pi.single j 1=w := by
    ext i
    have hc : (C *ᵥ Pi.single j 1) i=C i j := by
      simp [Matrix.mulVec,dotProduct,Pi.single_apply]
    rw [hc]
    by_cases hi : i.val<j.val
    · simp only [w,if_pos hi]
    · simp only [w,if_neg hi,hz i (by omega)]
  have he : C *ᵥ (Pi.single j 1-w)=C *ᵥ (0:Fin n → ℚ) := by
    rw [Matrix.mulVec_sub,hj,hw,sub_self,Matrix.mulVec_zero]
  have hh := congrFun (Matrix.mulVec_injective_of_isUnit hC he) j
  simpa [w] using hh

/-- Undo the row operation; used exclusively in the completeness proof. -/
def undo {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (j p : Fin n)
    (X : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ := fun i l =>
  if Equiv.swap j p i=j then C p j*X j l
  else X (Equiv.swap j p i) l+C i j*X j l

theorem undo_mul {n : ℕ} (C X Y : Matrix (Fin n) (Fin n) ℚ) (j p : Fin n) :
    undo C j p (X*Y)=undo C j p X*Y := by
  ext i l
  by_cases hi : Equiv.swap j p i=j
  · simp [undo,hi,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
  · simp [undo,hi,Matrix.mul_apply,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]

theorem undo_transform {n : ℕ} (C X : Matrix (Fin n) (Fin n) ℚ) (j p : Fin n)
    (ha : C p j ≠ 0) : undo C j p (transform C j p X)=X := by
  ext i l
  by_cases hjp : j=p
  · subst p
    by_cases hi : i=j
    · subst i; simp [undo,transform,ha]
    · simp [undo,transform,hi,ha]
      ring
  · by_cases hip : i=p
    · subst i
      simp [undo,transform,hjp,ha]
    · by_cases hij : i=j
      · subst i
        simp [undo,transform,Equiv.swap_apply_def,hjp,Ne.symm hjp]
        field_simp [ha]
        ring
      · simp [undo,transform,Equiv.swap_apply_def,hjp,hip,hij,Ne.symm hij,Ne.symm hip]
        field_simp [ha]
        ring

theorem transform_isUnit {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (j p : Fin n)
    (hC : IsUnit C) (ha : C p j ≠ 0) : IsUnit (transform C j p C) := by
  have hE : IsUnit (transform C j p 1) := by
    apply isUnit_iff_exists_inv'.mpr
    refine ⟨undo C j p 1,?_⟩
    rw [← undo_mul,Matrix.one_mul,undo_transform C 1 j p ha]
  have he : transform C j p C=transform C j p 1*C := by
    simpa using transform_mul C 1 C j p
  rw [he]
  exact hE.mul hC

theorem transform_column {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (j p : Fin n)
    (ha : C p j ≠ 0) : ∀ i,transform C j p C i j=(1:Matrix (Fin n) (Fin n) ℚ) i j := by
  intro i
  by_cases hi : i=j
  · subst i; simp [transform,ha]
  · simp [transform,hi,Matrix.one_apply]
    field_simp [ha] <;> ring

theorem transform_prefix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (j p : Fin n)
    (hP : Prefix C j.val) (hp : j.val ≤ p.val) (ha : C p j ≠ 0) :
    Prefix (transform C j p C) (j.val+1) := by
  intro i l hl
  by_cases hlj : l=j
  · subst l; exact transform_column C j p ha i
  · have hlt : l.val<j.val := by have := Fin.val_injective.ne hlj; omega
    have hjl : j ≠ l := Ne.symm hlj
    have hpl : p ≠ l := by intro he; subst p; omega
    have hswap : (1:Matrix (Fin n) (Fin n) ℚ) (Equiv.swap j p i) l=
        (1:Matrix (Fin n) (Fin n) ℚ) i l := by
      by_cases hij : i=j
      · subst i; simp [Matrix.one_apply,hjl,hpl]
      · by_cases hip : i=p
        · subst i; simp [Matrix.one_apply,hjl,hpl]
        · exact congrArg (fun r => (1:Matrix (Fin n) (Fin n) ℚ) r l)
            (Equiv.swap_apply_of_ne_of_ne hij hip)
    by_cases hij : i=j
    · subst i
      simp [transform,hP p l hlt,Matrix.one_apply,hpl,hjl]
    · simp only [transform,if_neg hij,hP _ l hlt,hP p l hlt]
      simp [Matrix.one_apply,hpl,hswap]

theorem pivot_some {n : ℕ} (s : State n) (j p : Fin n) (h : pivot s j=some p) :
    j.val ≤ p.val ∧ left s p j ≠ 0 := by
  have hh := List.find?_some h
  simpa using hh

theorem pivot_exists {n : ℕ} (s : State n) (j : Fin n)
    (hC : IsUnit (left s)) (hP : Prefix (left s) j.val) : ∃ p,pivot s j=some p := by
  cases hp : pivot s j with
  | some p => exact ⟨p,rfl⟩
  | none =>
    obtain ⟨p,hpj,hpn⟩ := exists_pivot (left s) j hC hP
    have hh := (List.find?_eq_none.mp hp) p (by simp)
    simp [hpj,hpn] at hh

theorem step_progress {n : ℕ} (s : State n) (j : Fin n)
    (hC : IsUnit (left s)) (hP : Prefix (left s) j.val) :
    ∃ t,step s j=some t ∧ IsUnit (left t) ∧ Prefix (left t) (j.val+1) := by
  obtain ⟨p,hp⟩ := pivot_exists s j hC hP
  obtain ⟨hpj,hpn⟩ := pivot_some s j p hp
  refine ⟨fromMatrices (transform (left s) j p (left s))
    (transform (left s) j p (right s)),by simp [step,hp],?_,?_⟩
  · simpa only [left_fromMatrices] using transform_isUnit (left s) j p hC hpn
  · simpa only [left_fromMatrices] using transform_prefix (left s) j p hP hpj hpn

theorem run_complete {n : ℕ} (t : ℕ) (ht : t ≤ n) (s : State n)
    (hC : IsUnit (left s)) (hP : Prefix (left s) t) :
    ∃ u,run ((List.finRange n).drop t) s=some u ∧ left u=1 := by
  by_cases h : t<n
  · let j : Fin n := ⟨t,h⟩
    obtain ⟨v,hv,hvC,hvP⟩ := step_progress s j hC hP
    obtain ⟨u,hu,huI⟩ := run_complete (t+1) (by omega) v hvC hvP
    refine ⟨u,?_,huI⟩
    have he : (List.finRange n).drop t=j::(List.finRange n).drop (t+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using h)]
      congr 1
      simp [j]
    rw [he,run,hv]
    exact hu
  · have ht' : t=n := by omega
    have hd : (List.finRange n).drop n=[] := List.drop_eq_nil_iff.mpr (by simp)
    refine ⟨s,by rw [ht',hd]; rfl,?_⟩
    ext i l
    exact hP i l (by omega)
termination_by n-t

theorem inverse_complete {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : IsUnit A) :
    ∃ B,inverse A=some B := by
  obtain ⟨s,hr,hs⟩ := run_complete 0 (Nat.zero_le n) (fromMatrices A 1)
    (by simpa only [left_fromMatrices] using hA) (by intro i l h; omega)
  simp only [List.drop_zero] at hr
  exact ⟨right s,by simp [inverse,hr,hs]⟩

theorem inverse_none_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    inverse A=none ↔ ¬ IsUnit A := by
  constructor
  · intro hn hA
    obtain ⟨B,hB⟩ := inverse_complete A hA
    rw [hn] at hB
    cases hB
  · intro hn
    cases hh : inverse A with
    | none => rfl
    | some B =>
      exact False.elim (hn (isUnit_iff_exists_inv.mpr ⟨B,(inverse_some A B hh).1⟩))

/-- Full specification of successful elimination, including completeness. -/
theorem inverse_eq_some_iff {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ) :
    inverse A=some B ↔ A*B=1 ∧ B*A=1 := by
  constructor
  · exact inverse_some A B
  · rintro ⟨hAB,hBA⟩
    obtain ⟨C,hC⟩ := inverse_complete A (isUnit_iff_exists_inv.mpr ⟨B,hAB⟩)
    have hCA := (inverse_some A C hC).2
    have he : C=B := by
      calc C = C*1 := (Matrix.mul_one C).symm
        _ = C*(A*B) := by rw [hAB]
        _ = (C*A)*B := (Matrix.mul_assoc C A B).symm
        _ = B := by rw [hCA,Matrix.one_mul]
    simpa only [he] using hC

end PNPMission.RationalGaussJordan


