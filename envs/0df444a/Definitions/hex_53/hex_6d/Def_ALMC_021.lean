-- Prove2me | Definitions.hex_53.hex_6d.Def_ALMC_021
-- name    : ALMC_021
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:45:37.787737+00:00
-- url     : https://prove2.me/theorems/536de07d-dc2c-52fc-bf65-47cb0940769a
-- title:
--   Almost-linear modular composition library, part 021
-- statement:
--   Part `ALMC_021` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.PF.PolyDFMul` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_007`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_ab.hex_d0.Def_ALMC_007

section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M DivisionFree DivisionFree.Fourier
section
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem mCyclicInput_pt' {n m : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hm : ComputableTidilyInPolyTime m encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mCyclicInput (n x) (m x)) encIn encProg := by
  have e : (fun x => mCyclicInput (n x) (m x)) = fun x =>
      pcomp (pbundle ((List.range (2 * m x)).map fun k =>
        if k % m x < n x then [Instr.wire [k / m x * n x + k % m x]] else [Instr.const 0 1]))
        [Instr.wire (List.range (2 * m x))] := rfl
  rw [e]
  have hc : ComputableTidilyInPolyTime (fun p : γ × ℕ =>
      if p.2 % m p.1 < n p.1 then [Instr.wire [p.2 / m p.1 * n p.1 + p.2 % m p.1]]
      else [Instr.const 0 1]) (encPair encIn encUnary) encProg := by
    have h1 : ComputableTidilyInPolyTime (fun p : γ × ℕ => p.2 % m p.1)
        (encPair encIn encUnary) encUnary := by fun_prop
    have h2 : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1)
        (encPair encIn encUnary) encUnary := by fun_prop
    exact ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_lt' h1 h2)
      (by fun_prop) (by fun_prop)
  have hb := pbundleR_pt (n := fun x => 2 * m x) (f := fun x k =>
      if k % m x < n x then [Instr.wire [k / m x * n x + k % m x]] else [Instr.const 0 1])
    (by fun_prop) hc
  have hw := mdWireRange_pt (n := fun x => 2 * m x) (by fun_prop)
  fun_prop
@[fun_prop] theorem mCyclicFullProduct_pt' {n m : γ → ℕ} {P N : γ → List Instr}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hm : ComputableTidilyInPolyTime m encIn encUnary)
    (hP : ComputableTidilyInPolyTime P encIn encProg) (hN : ComputableTidilyInPolyTime N encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mCyclicFullProduct (n x) (m x) (P x) (N x)) encIn encProg := by
  have e : (fun x => mCyclicFullProduct (n x) (m x) (P x) (N x)) = fun x =>
      pcomp (mCyclicInput (n x) (m x)) (pcomp (P x) (pcomp (N x)
        [Instr.wire ((List.range (2 * n x)).map (fun k => k % m x))])) := rfl
  rw [e]
  have hw := mdWireTab_pt (n := fun x => 2 * n x) (f := fun x k => k % m x) (by fun_prop) (by fun_prop)
  fun_prop
@[fun_prop] theorem mBezoutPostprocess_pt' {n : γ → ℕ} {u v : γ → ℤ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hu : ComputableTidilyInPolyTime u encIn encIntBin)
    (hv : ComputableTidilyInPolyTime v encIn encIntBin) :
    ComputableTidilyInPolyTime (fun x => mBezoutPostprocess (n x) (u x) (v x)) encIn encProg := by
  have e : (fun x => mBezoutPostprocess (n x) (u x) (v x)) = fun x =>
      pcomp (pbundle ((List.range (2 * n x)).map fun k =>
        mSum (pcomp (ppair [Instr.const (u x) 1] [Instr.wire [k]]) (pcomp [Instr.wire [0, 1]] [Instr.mul]))
          (pcomp (ppair [Instr.const (v x) 1] [Instr.wire [2 * n x + k]])
            (pcomp [Instr.wire [0, 1]] [Instr.mul]))))
        [Instr.wire (List.range (2 * n x))] := rfl
  rw [e]
  have hb := pbundleR_pt (n := fun x => 2 * n x) (f := fun x k =>
      mSum (pcomp (ppair [Instr.const (u x) 1] [Instr.wire [k]]) (pcomp [Instr.wire [0, 1]] [Instr.mul]))
        (pcomp (ppair [Instr.const (v x) 1] [Instr.wire [2 * n x + k]])
          (pcomp [Instr.wire [0, 1]] [Instr.mul]))) (by fun_prop) (by fun_prop)
  have hw := mdWireRange_pt (n := fun x => 2 * n x) (by fun_prop)
  fun_prop
@[fun_prop] theorem mCombineScaledFullMultipliers_pt' {n : γ → ℕ} {u v : γ → ℤ} {A B : γ → List Instr}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hu : ComputableTidilyInPolyTime u encIn encIntBin)
    (hv : ComputableTidilyInPolyTime v encIn encIntBin) (hA : ComputableTidilyInPolyTime A encIn encProg)
    (hB : ComputableTidilyInPolyTime B encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mCombineScaledFullMultipliers (n x) (u x) (v x) (A x) (B x))
      encIn encProg := by
  have e : (fun x => mCombineScaledFullMultipliers (n x) (u x) (v x) (A x) (B x)) = fun x =>
      pcomp (ppair (A x) (B x)) (mBezoutPostprocess (n x) (u x) (v x)) := rfl
  rw [e]; fun_prop
theorem mPrimePowerFullMultiplier_two_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mPrimePowerFullMultiplier 2 (n x)) encIn encProg := by
  have e : (fun x => mPrimePowerFullMultiplier 2 (n x)) = fun x =>
      mCyclicFullProduct (n x) (2 ^ (Nat.log 2 (2 * n x) + 2))
        ((fun N => mPrimePowerCircuit 2 (Nat.log 2 N)) (2 ^ (Nat.log 2 (2 * n x) + 2)))
        ((fun N => mPrimeNormalize 2 (Nat.log 2 N)) (2 ^ (Nat.log 2 (2 * n x) + 1))) := by
    funext x
    simp only [Nat.log_pow (show 1 < 2 by norm_num)]
    rfl
  rw [e]
  have h2 := powLog_pt' 2 2 le_rfl hn
  have h1 := powLog_pt' 2 1 le_rfl hn
  have hP := (mPrimePowerCircuit_pt 2 le_rfl).comp h2
  have hN := (mPrimeNormalize_pt 2 le_rfl).comp h1
  exact mCyclicFullProduct_pt' hn h2 hP hN
theorem mTernaryFullMultiplier_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mTernaryFullMultiplier (n x)) encIn encProg := by
  have e : (fun x => mTernaryFullMultiplier (n x)) = fun x =>
      mCyclicFullProduct (n x) (3 ^ (Nat.log 3 (2 * n x) + 2))
        ((fun N => mTernaryCircuit (Nat.log 3 N)) (3 ^ (Nat.log 3 (2 * n x) + 2)))
        ((fun N => mPrimeNormalize 3 (Nat.log 3 N)) (3 ^ (Nat.log 3 (2 * n x) + 1))) := by
    funext x
    simp only [Nat.log_pow (show 1 < 3 by norm_num)]
    rfl
  rw [e]
  have h2 := powLog_pt' 3 2 (by norm_num) hn
  have h1 := powLog_pt' 3 1 (by norm_num) hn
  have hP := mTernaryCircuit_pt.comp h2
  have hN := (mPrimeNormalize_pt 3 (by norm_num)).comp h1
  exact mCyclicFullProduct_pt' hn h2 hP hN
@[fun_prop] theorem mFastFullMultiplier_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mFastFullMultiplier (n x)) encIn encProg := by
  have e : (fun x => mFastFullMultiplier (n x)) = fun x =>
      if 1 ≤ n x then
        mCombineScaledFullMultipliers (n x)
          (twoThreeBoundedU (primePowerScale (paddedExponent 2 (n x)))
            (primePowerScale (paddedExponent 3 (n x))))
          (twoThreeBoundedV (primePowerScale (paddedExponent 2 (n x)))
            (primePowerScale (paddedExponent 3 (n x))))
          (mPrimePowerFullMultiplier 2 (n x)) (mTernaryFullMultiplier (n x))
      else mFullSchoolbookCircuit (n x) := rfl
  rw [e]
  have hc : ComputableTidilyInPolyTime (fun x => decide (1 ≤ n x)) encIn encBool :=
    ComputableTidilyInPolyTime.unary_le' (ComputableTidilyInPolyTime.const 1) hn
  have hU := fastU_pt' hn
  have hV := fastV_pt' hn
  have hA := mPrimePowerFullMultiplier_two_pt' hn
  have hB := mTernaryFullMultiplier_pt' hn
  exact ComputableTidilyInPolyTime.ite_decide hc (mCombineScaledFullMultipliers_pt' hn hU hV hA hB)
    (mFullSchoolbookCircuit_pt' hn)
@[fun_prop] theorem mFastMultiplier_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mFastMultiplier (n x)) encIn encProg := by
  have e : (fun x => mFastMultiplier (n x)) = fun x =>
      pcomp (mFastFullMultiplier (n x)) [Instr.wire (List.range (n x))] := rfl
  rw [e]
  have hw := mdWireRange_pt hn
  fun_prop
end
theorem mFastFullMultiplier_pt : ComputableTidilyInPolyTime mFastFullMultiplier encUnary encProg :=
  mFastFullMultiplier_pt' (n := fun x => x) (by fun_prop)
theorem mFastMultiplier_pt : ComputableTidilyInPolyTime mFastMultiplier encUnary encProg :=
  mFastMultiplier_pt' (n := fun x => x) (by fun_prop)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem mNewtonStepCircuit_pt' {n : γ → ℕ} {A : γ → List Instr}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) (hA : ComputableTidilyInPolyTime A encIn encProg) :
    ComputableTidilyInPolyTime (fun x => mNewtonStepCircuit (n x) (A x)) encIn encProg := by
  have e : (fun x => mNewtonStepCircuit (n x) (A x)) = fun x =>
      pcomp (ppair [Instr.wire ((List.range (n x)).map (fun i => n x + i))] (A x))
        (pcomp (ppair [Instr.wire (List.range (n x))]
            (pcomp [Instr.wire ((List.range (n x)).map (fun i => n x + i))] (mTwoMinus (n x))))
          (pcomp [Instr.wire (List.range (2 * n x))] (A x))) := rfl
  rw [e]
  have h1 := mdWireTab_pt (f := fun x i => n x + i) hn (by fun_prop)
  have h2 := mdWireRange_pt hn
  have h3 := mdWireRange_pt (n := fun x => 2 * n x) (by fun_prop)
  fun_prop
end
def ipStep (s : ℕ) (P : List Instr) : List Instr :=
  pcomp (ppair [.wire (List.range (s * 2))]
      (pcomp (mResize (s * 2) s) (pcomp P (mResize s (s * 2)))))
    (pcomp [.wire (List.range (2 * (s * 2)))] (mNewtonStepCircuit (s * 2) (mFastMultiplier (s * 2))))
theorem mInversePowerCircuit_succ (k : ℕ) :
    mInversePowerCircuit (k + 1) = ipStep (2 ^ k) (mInversePowerCircuit k) := by
  rw [mInversePowerCircuit, pow_succ]; rfl
theorem mInversePowerCircuit_foldl (k : ℕ) :
    mInversePowerCircuit k =
      ((List.range k).map (fun j => 2 ^ j)).foldl (fun P s => ipStep s P) [Instr.const 1 1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mInversePowerCircuit_succ, ih, List.range_succ, List.map_append, List.foldl_append]
    rfl
theorem sz_ipStep (s : ℕ) (P : List Instr) : sz (ipStep s P) ≤ sz (ipStep s []) + 1 * sz P := by
  simp only [ipStep, pcomp, ppair, sz_append, sz_nil]
  omega
theorem ipStep_pt : ComputableTidilyInPolyTime (fun q : List Instr × ℕ => ipStep q.2 q.1)
    (encPair encProg encUnary) encProg := by
  have e : (fun q : List Instr × ℕ => ipStep q.2 q.1) = fun q =>
      pcomp (ppair [Instr.wire (List.range (q.2 * 2))]
          (pcomp (mResize (q.2 * 2) q.2) (pcomp q.1 (mResize q.2 (q.2 * 2)))))
        (pcomp [Instr.wire (List.range (2 * (q.2 * 2)))]
          (mNewtonStepCircuit (q.2 * 2) (mFastMultiplier (q.2 * 2)))) := rfl
  rw [e]
  have h1 := mdWireRange_pt (encIn := encPair encProg encUnary) (n := fun q => q.2 * 2) (by fun_prop)
  have h2 := mdWireRange_pt (encIn := encPair encProg encUnary) (n := fun q => 2 * (q.2 * 2))
    (by fun_prop)
  fun_prop
theorem mInversePowerCircuit_pt :
    ComputableTidilyInPolyTime (fun N => mInversePowerCircuit (Nat.log 2 N)) encUnary encProg := by
  have e : (fun N => mInversePowerCircuit (Nat.log 2 N)) = fun N =>
      ((List.range (Nat.log 2 N)).map (fun j => cpowN 2 j N)).foldl (fun P s => ipStep s P)
        [Instr.const 1 1] := by
    funext N
    rw [mInversePowerCircuit_foldl]
    congr 1
    refine List.map_congr_left (fun j hj => ?_)
    rw [List.mem_range] at hj
    refine (cpowN_eq ?_).symm
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp at hj
    · exact (Nat.pow_le_pow_right (by norm_num) hj.le).trans (Nat.pow_log_le_self 2 hN.ne')
  rw [e]
  have hlist : ComputableTidilyInPolyTime (fun N => (List.range (Nat.log 2 N)).map (fun j => cpowN 2 j N))
      encUnary (encList encUnary) :=
    mdTab_pt (natLog_pt' 2 le_rfl (by fun_prop)) (by fun_prop)
  exact linFold_pt (k := fun _ => 1) (K := fun _ => 1) hlist (ComputableTidilyInPolyTime.const _)
    ipStep_pt sz_ipStep (fun _ => le_rfl) (PolyBounded.const 1)
    (fun x => le_of_eq (List.prod_eq_one (by simp)))
theorem clog_two_eq (n : ℕ) : Nat.clog 2 n = Nat.log 2 (2 * n - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hne : 2 * n - 1 ≠ 0 := by omega
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by norm_num)]
    have h := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (2 * n - 1)
    rw [pow_succ] at h
    omega
  · have h1 := Nat.pow_log_le_self 2 hne
    have h2 := Nat.le_pow_clog (show 1 < 2 by norm_num) n
    have h3 : 2 ^ Nat.log 2 (2 * n - 1) < 2 ^ (Nat.clog 2 n + 1) := by rw [pow_succ]; omega
    have := (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).mp h3
    omega
theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rw [clog_two_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.pow_log_le_self 2 (show 2 * n - 1 ≠ 0 by omega)
    omega
theorem mSeriesInverseCircuit_pt : ComputableTidilyInPolyTime mSeriesInverseCircuit encUnary encProg := by
  have e : mSeriesInverseCircuit = fun n =>
      if n = 0 then [Instr.const 0 0] else
        pcomp (mResize n (cpowN 2 (Nat.log 2 (2 * n - 1)) (2 * n + 1)))
          (pcomp ((fun N => mInversePowerCircuit (Nat.log 2 N)) (cpowN 2 (Nat.log 2 (2 * n - 1)) (2 * n + 1)))
            (mResize (cpowN 2 (Nat.log 2 (2 * n - 1)) (2 * n + 1)) n)) := by
    funext n
    have hc : cpowN 2 (Nat.log 2 (2 * n - 1)) (2 * n + 1) = 2 ^ Nat.clog 2 n := by
      rw [← clog_two_eq]; exact cpowN_eq (two_pow_clog_le n)
    simp only [hc, Nat.log_pow (show 1 < 2 by norm_num)]
    rfl
  rw [e]
  have hM : ComputableTidilyInPolyTime (fun n => cpowN 2 (Nat.log 2 (2 * n - 1)) (2 * n + 1))
      encUnary encUnary := by
    have h := natLog_pt' 2 le_rfl (encIn := encUnary) (N := fun n : ℕ => 2 * n - 1) (by fun_prop)
    fun_prop
  have hI := mInversePowerCircuit_pt.comp hM
  have hc : ComputableTidilyInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool :=
    mdDecEq_pt (by fun_prop) (by fun_prop)
  have hR1 := mResize_pt' (n := fun n : ℕ => n) (by fun_prop) hM
  have hR2 := mResize_pt' (m := fun n : ℕ => n) hM (by fun_prop)
  exact ComputableTidilyInPolyTime.ite_decide hc (ComputableTidilyInPolyTime.const _)
    (pcomp_pt' hR1 (pcomp_pt' hI hR2))
section
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem mSeriesInverseCircuit_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mSeriesInverseCircuit (n x)) encIn encProg :=
  mSeriesInverseCircuit_pt.comp hn
@[fun_prop] theorem mMonicPrepare_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mMonicPrepare (n x)) encIn encProg := by
  have e : (fun x => mMonicPrepare (n x)) = fun x =>
      ppair [Instr.wire (List.range (n x))]
        (pcomp (mReverseMonicPrefix (n x)) (mSeriesInverseCircuit (n x))) := rfl
  rw [e]
  have h1 := mdWireRange_pt hn
  fun_prop
@[fun_prop] theorem mQuotientFromInverse_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mQuotientFromInverse (n x)) encIn encProg := by
  have e : (fun x => mQuotientFromInverse (n x)) = fun x =>
      pcomp (ppair (pcomp [Instr.wire ((List.range (2 * n x)).map (fun i => n x + i))] (mHighReverse (n x)))
          [Instr.wire (List.range (n x))])
        (pcomp [Instr.wire (List.range (2 * n x))] (pcomp (mFastMultiplier (n x)) (mReverseVector (n x)))) :=
    rfl
  rw [e]
  have h1 := mdWireTab_pt (n := fun x => 2 * n x) (f := fun x i => n x + i) (by fun_prop) (by fun_prop)
  have h2 := mdWireRange_pt hn
  have h3 := mdWireRange_pt (n := fun x => 2 * n x) (by fun_prop)
  fun_prop
@[fun_prop] theorem mPreparedRemainder_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mPreparedRemainder (n x)) encIn encProg := by
  have e : (fun x => mPreparedRemainder (n x)) = fun x =>
      pcomp (ppair [Instr.wire (List.range (n x + n x + 2 * n x))]
          (pcomp [Instr.wire ((List.range (n x + 2 * n x)).map (fun i => n x + i))]
            (mQuotientFromInverse (n x))))
        (pcomp (ppair [Instr.wire ((List.range (n x)).map (fun i => n x + n x + i))]
            (pcomp [Instr.wire ((List.range (2 * n x)).map fun k =>
                if k < n x then k else n x + n x + 2 * n x + (k - n x))] (mFastMultiplier (n x))))
          (pcomp [Instr.wire (List.range (2 * n x))] (mVectorSub (n x)))) := rfl
  rw [e]
  have h1 := mdWireRange_pt (n := fun x => n x + n x + 2 * n x) (by fun_prop)
  have h2 := mdWireTab_pt (n := fun x => n x + 2 * n x) (f := fun x i => n x + i) (by fun_prop)
    (by fun_prop)
  have h3 := mdWireTab_pt (f := fun x i => n x + n x + i) hn (by fun_prop)
  have hc : ComputableTidilyInPolyTime (fun p : γ × ℕ =>
      if p.2 < n p.1 then p.2 else n p.1 + n p.1 + 2 * n p.1 + (p.2 - n p.1))
      (encPair encIn encUnary) encUnary := by
    have h2' : ComputableTidilyInPolyTime (fun p : γ × ℕ => n p.1)
        (encPair encIn encUnary) encUnary := by fun_prop
    exact ComputableTidilyInPolyTime.ite_decide
      (ComputableTidilyInPolyTime.unary_lt' (by fun_prop) h2') (by fun_prop) (by fun_prop)
  have h4 := mdWireTab_pt (n := fun x => 2 * n x)
    (f := fun x k => if k < n x then k else n x + n x + 2 * n x + (k - n x)) (by fun_prop) hc
  have h5 := mdWireRange_pt (n := fun x => 2 * n x) (by fun_prop)
  fun_prop
@[fun_prop] theorem mPreparedQuotientProduct_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mPreparedQuotientProduct (n x)) encIn encProg := by
  have e : (fun x => mPreparedQuotientProduct (n x)) = fun x =>
      pcomp (ppair [Instr.wire (List.range (n x + n x))]
          (pcomp [Instr.wire ((List.range (2 * n x)).map (fun i => n x + n x + i))]
            (mFastFullMultiplier (n x))))
        (mPreparedRemainder (n x)) := rfl
  rw [e]
  have h1 := mdWireRange_pt (n := fun x => n x + n x) (by fun_prop)
  have h2 := mdWireTab_pt (n := fun x => 2 * n x) (f := fun x i => n x + n x + i) (by fun_prop)
    (by fun_prop)
  fun_prop
@[fun_prop] theorem mMonicReductionCircuit_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => mMonicReductionCircuit (n x)) encIn encProg := by
  have e : (fun x => mMonicReductionCircuit (n x)) = fun x =>
      pcomp (ppair (pcomp [Instr.wire (List.range (n x))] (mMonicPrepare (n x)))
          [Instr.wire ((List.range (2 * n x)).map (fun i => n x + i))])
        (mPreparedRemainder (n x)) := rfl
  rw [e]
  have h1 := mdWireRange_pt hn
  have h2 := mdWireTab_pt (n := fun x => 2 * n x) (f := fun x i => n x + i) (by fun_prop) (by fun_prop)
  fun_prop
end
theorem mMonicPrepare_pt : ComputableTidilyInPolyTime mMonicPrepare encUnary encProg :=
  mMonicPrepare_pt' (n := fun x => x) (by fun_prop)
theorem mQuotientFromInverse_pt : ComputableTidilyInPolyTime mQuotientFromInverse encUnary encProg :=
  mQuotientFromInverse_pt' (n := fun x => x) (by fun_prop)
theorem mPreparedRemainder_pt : ComputableTidilyInPolyTime mPreparedRemainder encUnary encProg :=
  mPreparedRemainder_pt' (n := fun x => x) (by fun_prop)
theorem mPreparedQuotientProduct_pt : ComputableTidilyInPolyTime mPreparedQuotientProduct encUnary encProg :=
  mPreparedQuotientProduct_pt' (n := fun x => x) (by fun_prop)
theorem mMonicReductionCircuit_pt : ComputableTidilyInPolyTime mMonicReductionCircuit encUnary encProg :=
  mMonicReductionCircuit_pt' (n := fun x => x) (by fun_prop)
end AlmostLinearModComp.Composition.PF
end


