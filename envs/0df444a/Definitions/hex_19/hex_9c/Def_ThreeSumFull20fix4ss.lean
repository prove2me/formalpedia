-- Prove2me | Definitions.hex_19.hex_9c.Def_ThreeSumFull20fix4ss
-- name    : ThreeSumFull20fix4ss
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:46:01.589739+00:00
-- url     : https://prove2.me/theorems/199ced20-808a-5ae5-995e-320d3becc54d
-- title:
--   ThreeSumFull20fix4ss
-- statement:
--   ThreeSumFull20fix4ss is a chunk in the three-sum development, the 20fix4 successor importing the published Def_ThreeSumFull19fix4s2s module (plus Mathlib). It continues the fixed scalar, light-switch and reporting machinery for the exact stage in the subcubic three-sum algorithm.

import Definitions.hex_40.hex_ed.Def_ThreeSumFull19fix4s2s
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightSwitchScalar (from Submission/Submission/ThreeSum/LightSwitchScalar.lean) -/

/-! # Structural safety for the fixed scalar expressions of the cubic switch -/

namespace ThreeSum.LightSwitchScalar

open Light

set_option maxHeartbeats 1600000

def Small (B : ℕ) : Expr → Prop
  | .const n => n ≤ B
  | .var _ => True
  | .op _ a b => Small B a ∧ Small B b
  | .load _ => False

theorem pow_cost_left (B a b : ℕ) (hB : 1 ≤ B) : B^a ≤ B^(a+b+1) :=
  Nat.pow_le_pow_right hB (by omega)

theorem pow_cost_right (B a b : ℕ) (hB : 1 ≤ B) : B^b ≤ B^(a+b+1) :=
  Nat.pow_le_pow_right hB (by omega)

theorem sum_pow_le {B : ℕ} (hB : 2 ≤ B) (a b : ℕ) :
    B^a+B^b ≤ B^(a+b+1) := by
  have ha : B^a ≤ B^(a+b) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : B^b ≤ B^(a+b) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ B^(a+b)+B^(a+b) := Nat.add_le_add ha hb
    _ = B^(a+b)*2 := by ring
    _ ≤ B^(a+b)*B := Nat.mul_le_mul_left _ hB
    _ = _ := by rw [pow_succ]

theorem scalar_bound {B : ℕ} (hB : 2 ≤ B) (σ : State)
    (hvars : ∀ i, |σ.loc i| ≤ (B : ℤ)) (e : Expr) (he : Small B e) :
    |e.val σ| ≤ ((B^e.cost : ℕ) : ℤ) := by
  induction e with
  | const n => simpa [Expr.val,Expr.cost,Int.abs_natCast] using (Int.ofNat_le.mpr he)
  | var i => simpa [Expr.val,Expr.cost] using hvars i
  | load e ih => exact False.elim he
  | op o a b ia ib =>
    have ha := ia he.1
    have hb := ib he.2
    have hadd : ((B^a.cost : ℕ) : ℤ)+(B^b.cost : ℕ) ≤
        ((B^(a.cost+b.cost+1) : ℕ) : ℤ) := by exact_mod_cast sum_pow_le hB a.cost b.cost
    have hprod : ((B^a.cost : ℕ) : ℤ)*(B^b.cost : ℕ) ≤
        ((B^(a.cost+b.cost+1) : ℕ) : ℤ) := by
      have hh : B^a.cost*B^b.cost ≤ B^(a.cost+b.cost+1) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast hh
    cases o with
    | add => exact (abs_add_le _ _).trans ((add_le_add ha hb).trans hadd)
    | sub =>
      change |a.val σ-b.val σ| ≤ _
      rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans ((add_le_add ha (by simpa only [abs_neg] using hb)).trans hadd)
    | mul =>
      change |a.val σ*b.val σ| ≤ _
      rw [abs_mul]
      exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans hprod

theorem scalar_safe {lim : Limits} {B : ℕ} (hB : 2 ≤ B) (σ : State)
    (hvars : ∀ i, |σ.loc i| ≤ (B : ℤ)) (e : Expr) (he : Small B e)
    (hword : ((B^e.cost : ℕ) : ℤ) ≤ lim.word) : e.Safe lim σ := by
  induction e with
  | const n =>
    have hn : (n : ℤ) ≤ (B : ℤ) := Int.ofNat_le.mpr he
    simpa [Expr.Safe,Expr.cost] using hn.trans (by simpa [Expr.cost] using hword)
  | var i => trivial
  | load e ih => exact False.elim he
  | op o a b ia ib =>
    have hwA : ((B^a.cost : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (pow_cost_left B a.cost b.cost (by omega))).trans hword
    have hwB : ((B^b.cost : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (pow_cost_right B a.cost b.cost (by omega))).trans hword
    exact ⟨ia he.1 hwA,ib he.2 hwB,(scalar_bound hB σ hvars (.op o a b) he).trans hword⟩

end ThreeSum.LightSwitchScalar
end

section
/-! unit: Submission.ThreeSum.LightSwitch (from Submission/Submission/ThreeSum/LightSwitch.lean) -/

/-!
# Execute the exact cubic switch in the benchmark language

The fixed procedure increases q from zero until the first accepted integer.
At every prescribed reporting depth that integer exists, including when
the residual is zero. Memory is unchanged and all scalar intermediates fit
the explicit polynomial word bound.
-/

namespace ThreeSum.LightSwitch

open Light

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def test : Cond :=
  Cond.lt
    ((Expr.op Op.mul (Expr.op Op.mul (k 10 ) ( ((Expr.op Op.sub (v 0 ) ( v 1))) )) (
    ((Expr.op Op.mul (v 3 ) ( ((Expr.op Op.add ((Expr.op Op.mul (Expr.op Op.mul (k 799 ) ( v 2 )) ( v 2)) ) ( (Expr.op Op.mul (v 3 ) ( ((Expr.op Op.add ((Expr.op Op.mul (k 72 ) ( v 2)) ) ( (Expr.op Op.mul (k 24 ) ( v 3))))))))))))))))
    ((Expr.op Op.mul (Expr.op Op.mul (Expr.op Op.mul (((Expr.op Op.add ((Expr.op Op.mul (k 291 ) ( v 0)) ) ( (Expr.op Op.mul (k 1000 ) ( v 1))))) ) ( v 2 )) ( v 2 )) ( v 2)))

def body : Stmt :=
  (Stmt.seq (
  .set 3 (k 0) ) (Stmt.seq (
  .while test (.set 3 ((Expr.op Op.add (v 3 ) ( k 1)))) ) (
  .set 0 (v 3)
)))

def time (r : ℕ) : ℕ := 100*(r+1)+50

variable {lim : Limits} {P : Program} {μ : ℕ→ℤ} {J j r q d : ℕ}

theorem frame_vars_bound (hj : j ≤ J) (hq : q ≤ r) :
    ∀ i, |(frame [(J : ℤ),j,r,q]) i| ≤ ((J+r+1001 : ℕ) : ℤ) := by
  intro i
  rcases i with _ | _ | _ | _ | i <;> simp [frame] <;> omega

theorem test_safe (hj : j ≤ J) (hq : q ≤ r)
    (hword : (word J r : ℤ) ≤ lim.word) :
    test.Safe lim ⟨frame [(J : ℤ),j,r,q],μ⟩ := by
  have hv := frame_vars_bound hj hq
  have hB : 2 ≤ J+r+1001 := by omega
  unfold test Cond.Safe
  constructor
  · apply LightSwitchScalar.scalar_safe hB _ hv
      _ (by simp [LightSwitchScalar.Small])
    exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega)
      (by decide : ((Expr.op Op.mul (Expr.op Op.mul (k 10 ) ( ((Expr.op Op.sub (v 0 ) ( v 1))) )) (
        ((Expr.op Op.mul (v 3 ) ( ((Expr.op Op.add ((Expr.op Op.mul (Expr.op Op.mul (k 799 ) ( v 2 )) ( v 2)) ) ( (Expr.op Op.mul (v 3 ) ( ((Expr.op Op.add ((Expr.op Op.mul (k 72 ) ( v 2)) ) ( (Expr.op Op.mul (k 24 ) ( v 3)))))))))))))))).cost ≤ 64))).trans hword
  · apply LightSwitchScalar.scalar_safe hB _ hv
      _ (by simp [LightSwitchScalar.Small])
    exact (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by omega)
      (by decide : ((Expr.op Op.mul (Expr.op Op.mul (Expr.op Op.mul (((Expr.op Op.add ((Expr.op Op.mul (k 291 ) ( v 0)) ) ( (Expr.op Op.mul (k 1000 ) ( v 1))))) ) ( v 2 )) ( v 2 )) ( v 2))).cost ≤ 64))).trans hword

theorem test_holds_iff (hj : j ≤ J) :
    test.Holds ⟨frame [(J : ℤ),j,r,q],μ⟩ ↔ factor J j*cubic r q < left J j r := by
  simp only [test,Cond.Holds,Expr.val,Op.eval,frame,List.getD_cons_zero,
    List.getD_cons_succ,Nat.cast_add,Nat.cast_ofNat]
  unfold factor cubic left
  exact_mod_cast (Iff.rfl :
    10*(J-j)*(q*(799*r*r+q*(72*r+24*q))) < (291*J+1000*j)*r*r*r ↔
    10*(J-j)*(q*(799*r*r+q*(72*r+24*q))) < (291*J+1000*j)*r*r*r)

theorem meets {p : ℕ} (hp : P[p]?=some body) (hj : j ≤ J)
    (hne : (Switch.candidates J j r).Nonempty)
    (hword : (word J r : ℤ) ≤ lim.word) :
    Meets lim P p d [J,j,r] μ (time r)
      (fun result ν => result=(Switch.switchIndex J j r : ℤ) ∧ ν=μ) := by
  have hindex := index_le_residual hne
  have hbase : J+r+1001 ≤ word J r :=
    Nat.le_self_pow (by decide : (64 : ℕ) ≠ 0) _
  have hlinear : ((J+r+1001 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hbase).trans hword
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next (50*Switch.switchIndex J j r+60) (Ends.whileBlock
    (fun i σ => σ=⟨frame [(J : ℤ),j,r,i],μ⟩)
    (Switch.switchIndex J j r) (by simp) ?round ?done (by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, test, ]; first | omega | (ring_nf; omega)) | omega | (simp [test] <;> first | omega | (ring_nf; omega)))))
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, test, ]; first | omega | (ring_nf; omega)) | omega | (simp [test] <;> first | omega | (ring_nf; omega))))
  case round =>
    rintro i _ hi rfl
    have hle : i ≤ r := by omega
    refine ⟨test_safe hj hle hword,
      (test_holds_iff hj).mpr (before_rejects hne hi),by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),?_⟩
    simp [update_frame_setLocal]
  case done =>
    rintro _ rfl
    refine ⟨test_safe hj hindex hword,?_,?_⟩
    · rw [test_holds_iff hj]
      exact not_lt_of_ge (at_accepts hne)
    · (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (Switch.switchIndex J j r) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨rfl,rfl⟩

def program : Program := [body]

theorem program_meets (hj : j ≤ J) (hne : (Switch.candidates J j r).Nonempty)
    (hword : (word J r : ℤ) ≤ lim.word) :
    Meets lim program 0 d [J,j,r] μ (time r)
      (fun result ν => result=(Switch.switchIndex J j r : ℤ) ∧ ν=μ) :=
  meets rfl hj hne hword

theorem actual_meets {n j : ℕ} (hj : j ≤ Switch.terminalDepth n)
    (hword : (word (Scales.blockCount (Scales.inputBits n))
      (Switch.residualSize n j) : ℤ) ≤ lim.word) :
    Meets lim program 0 d
      [Scales.blockCount (Scales.inputBits n),j,Switch.residualSize n j] μ
      (time (Switch.residualSize n j))
      (fun result ν => result=(Switch.actualSwitch n j : ℤ) ∧ ν=μ) := by
  have hdepth := Switch.actual_depth_condition hj
  exact program_meets (by omega) (actual_candidates_nonempty hj) hword

end ThreeSum.LightSwitch
end

section
/-! unit: Submission.ThreeSum.LightSwitchDepth (from Submission/Submission/ThreeSum/LightSwitchDepth.lean) -/

/-! # Actual computation of the terminal reporting depth -/

namespace ThreeSum.LightSwitchDepth

open Light

def depth (J : ℕ) : ℕ := 13*J/20

def body (pDiv : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDiv [(Expr.op Op.mul (k 13 ) ( v 0)),k 20] 1 ) (
  .set 0 (v 1)
))

def time (J : ℕ) : ℕ := LightSmallDivide.time (13*J) 20+50
def word (J : ℕ) : ℕ := 13*J+22

variable {lim : Limits} {P : Program} {μ : ℕ→ℤ} {J d : ℕ}

theorem meets {p pDiv : ℕ} (hp : P[p]?=some (body pDiv))
    (hdiv : P[pDiv]?=some LightSmallDivide.body)
    (hword : (word J : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P p d [J] μ (time J)
      (fun result ν => result=(depth J : ℤ) ∧ ν=μ) := by
  unfold word at hword
  apply Meets.of_body hp
  unfold body time
  have hc := LightSmallDivide.meets (d := d+1) (a := 13*J) (b := 20) hdiv μ hword
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, word, LightSmallDivide.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [word, LightSmallDivide.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, word, LightSmallDivide.time] <;> omega)
      on_goal -1 => (rintro result ν ⟨hresult,rfl⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (depth J) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, depth, word, LightSmallDivide.time, hresult, ]; first | omega | (ring_nf; omega)) | omega | (simp [depth, word, LightSmallDivide.time, hresult] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, depth, word, LightSmallDivide.time, hresult] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,rfl⟩

def program : Program := [body 1,LightSmallDivide.body]

theorem program_meets (hword : (word J : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim program 0 d [J] μ (time J)
      (fun result ν => result=(depth J : ℤ) ∧ ν=μ) := meets rfl rfl hword hd

theorem depth_eq_terminalDepth (n : ℕ) :
    depth (Scales.blockCount (Scales.inputBits n))=Switch.terminalDepth n := rfl

theorem time_bound (J : ℕ) : time J ≤ 260*J+90 := by
  have hh := LightSmallDivide.time_bound (13*J) 20
  unfold time
  omega

end ThreeSum.LightSwitchDepth
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankLevels (from Submission/Submission/ThreeSum/SharedReportingBankLevels.lean) -/

/-! # Exact level layout and retention for one shared source pair -/

namespace ThreeSum.SharedReportingBankLevels

open Light SubsetAddress LightReportingPrefixCatalog LightReportingSuffixCatalog
open SharedReportingBankLayout SharedReportingBankData

set_option maxHeartbeats 1400000

def residual (h J k : ℕ) : ℕ := 2*h*(J-k)
def switch (h J k : ℕ) : ℕ := Switch.switchIndex J k (residual h J k)
def boxCut (h J k : ℕ) : ℕ := residual h J k-switch h J k
def offset (h J : ℕ) : ℕ → ℕ := levelOffset h J (boxCut h J)
def baseAt (base h J k : ℕ) : ℕ := base+offset h J k
def catalogAt (base h J k : ℕ) : ReportingHostLevelData.Catalog :=
  catalog (baseAt base h J k) h J k (boxCut h J k) (switch h J k)

def Built (μ : ℕ → ℤ) (record base h J K : ℕ)
    (f g : Finset (Fin (J*(512*h))) → ℤ) : Prop :=
  ∀ k < K, ∃ hk : k ≤ J, Entry μ (record+5*k) (catalogAt base h J k) hk f g

theorem level_le {J k : ℕ} (hk : k ≤ LightSwitchDepth.depth J) : k ≤ J := by
  have hh := Nat.div_mul_le_self (13*J) 20
  unfold LightSwitchDepth.depth at hk
  omega

theorem candidates_nonempty {h J k : ℕ} (hk : k ≤ LightSwitchDepth.depth J) :
    (Switch.candidates J k (residual h J k)).Nonempty := by
  by_cases hz : residual h J k=0
  · refine ⟨0,Switch.mem_candidates.mpr ⟨by omega,?_⟩⟩
    simp [Switch.accepts,Switch.cubicNumerator,hz]
  · have hJ : 0 < J := by
      by_contra h
      have he : J=0 := by omega
      simp [residual,he] at hz
    have hdepth : 20*k ≤ 13*J := by
      have hd := Nat.div_mul_le_self (13*J) 20
      unfold LightSwitchDepth.depth at hk
      omega
    exact Switch.candidates_nonempty hJ hdepth (by omega)
      ⟨h*(J-k),by unfold residual; ring⟩

theorem switch_le {h J k : ℕ} (hk : k ≤ LightSwitchDepth.depth J) :
    switch h J k ≤ residual h J k :=
  LightSwitch.index_le_residual (candidates_nonempty hk)

theorem boxCut_le (h J k : ℕ) : boxCut h J k ≤ residual h J k := Nat.sub_le _ _

theorem residual_le_width (h J k : ℕ) : residual h J k ≤ (J-k)*(512*h) := by
  unfold residual
  nlinarith

theorem pre_cut {h J k : ℕ} (hk : k ≤ J) : k*h+boxCut h J k ≤ 2*h*J := by
  have hc := boxCut_le h J k
  have hd := Nat.sub_add_cancel hk
  unfold residual at hc
  nlinarith

theorem count_zero (h : ℕ) : count h 0=1 := by simp [count]
theorem count_succ (h k : ℕ) : count h (k+1)=count h k*localPairs h := by
  simp only [count,localPairs,localWidth,pow_succ]
theorem span_zero (h : ℕ) : prefixSpan h 0=2 := by
  simp [prefixSpan,LightRadixKeys.offset,count]
theorem span_succ (h k : ℕ) : prefixSpan h (k+1)=prefixSpan h k+1+count h (k+1) := by
  unfold prefixSpan
  rw [LightRadixKeys.offset]
  change LightRadixKeys.offset (localPairs h) k+1+count h k+1+count h (k+1)=_
  omega

theorem count_mono (h : ℕ) : Monotone (count h) := by
  intro i j hij
  exact Nat.pow_le_pow_right (by
    have hh := count_pos h 1
    simpa only [count,pow_one] using hh) hij

theorem span_mono (h : ℕ) : Monotone (prefixSpan h) :=
  monotone_nat_of_le_succ (fun k => by rw [span_succ]; omega)

theorem baseAt_zero (base h J : ℕ) : baseAt base h J 0=base := rfl
theorem baseAt_mono (base h J : ℕ) : Monotone (baseAt base h J) := by
  intro i j hij
  exact Nat.add_le_add_left (levelOffset_mono h J (boxCut h J) hij) base

theorem finish_baseAt (base h J k : ℕ) :
    finish (baseAt base h J k) h J k (boxCut h J k)=baseAt base h J (k+1) :=
  finish_level base h J k (boxCut h J)

theorem catalog_low (base h J k : ℕ) :
    base ≤ (catalogAt base h J k).indexBase ∧
    base ≤ (catalogAt base h J k).ptrBase ∧
    base ≤ (catalogAt base h J k).boxBase := by
  have ho := ordered (baseAt base h J k) h J k (boxCut h J k)
  have hb : base ≤ baseAt base h J k := Nat.le_add_right _ _
  dsimp only [catalogAt,catalog,index]
  omega

theorem catalog_end (base h J k : ℕ) :
    (catalogAt base h J k).indexBase+count h k ≤ baseAt base h J (k+1) ∧
    (catalogAt base h J k).ptrBase+count h k ≤ baseAt base h J (k+1) ∧
    (catalogAt base h J k).boxBase+count h k*
      stride ((J-k)*(512*h)) (boxCut h J k) ≤ baseAt base h J (k+1) := by
  have ho := ordered (baseAt base h J k) h J k (boxCut h J k)
  have hi := index_end (baseAt base h J k) h J k (boxCut h J k)
  have hp : pointers (baseAt base h J k) h k+count h k=boxes (baseAt base h J k) h k := rfl
  have hm : boxes (baseAt base h J k) h k+count h k*
      stride ((J-k)*(512*h)) (boxCut h J k)=masks (baseAt base h J k) h J k (boxCut h J k) := rfl
  rw [← finish_baseAt]
  dsimp only [catalogAt,catalog]
  omega

theorem Built.empty (μ : ℕ → ℤ) (record base h J : ℕ)
    (f g : Finset (Fin (J*(512*h))) → ℤ) : Built μ record base h J 0 f g := by
  intro k hk
  omega

theorem Built.append {μ ν : ℕ → ℤ} {record base h J i : ℕ}
    {f g : Finset (Fin (J*(512*h))) → ℤ} (H : Built μ record base h J i f g)
    (hi : i ≤ J)
    (Hnew : Entry ν (record+5*i) (catalogAt base h J i) hi f g)
    (hkeep : KeptBut μ ν (baseAt base h J i) (record+5*i) 5)
    (hrecord : record+5*i+5 ≤ base) : Built ν record base h J (i+1) f g := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · obtain ⟨hjJ,Hj⟩ := H j hj
    have hlow := catalog_low base h J j
    have hend := catalog_end base h J j
    have hbefore := baseAt_mono base h J (show j+1 ≤ i by omega)
    refine ⟨hjJ,Hj.of_later hkeep (by omega) hrecord
      (Nat.le_add_right _ _) hlow.1 hlow.2.1 hlow.2.2
      (hend.1.trans hbefore) (hend.2.1.trans hbefore) (hend.2.2.trans hbefore)⟩
  · exact ⟨hi,Hnew⟩

end ThreeSum.SharedReportingBankLevels
end

section
/-! unit: Submission.ThreeSum.LightSharedReportingLoop (from Submission/Submission/ThreeSum/LightSharedReportingLoop.lean) -/

/-! # Counting loops with the sum of the actual per-index budgets -/

namespace ThreeSum.LightSharedReportingLoop

open Light

theorem forSum {lim : Limits} {P : Program} {d : ℕ}
    {σ : State} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ} {Q : State → Prop}
    (I : ℕ → State → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 {σ with loc := Function.update σ.loc i 0})
    (round : ∀ (j : ℕ) (σ : State), j < n → σ.loc i=(j : ℤ) → I j σ →
      Ends lim P d body σ (b j) (fun σ' =>
        σ'.loc i=(j : ℤ) ∧ I (j+1) {σ' with loc := Function.update σ'.loc i ((j : ℤ)+1)}))
    (done : ∀ (σ : State), σ.loc i=(n : ℤ) → I n σ → Q σ)
    (bound : ∀ (j : ℕ) (σ : State), j ≤ n → σ.loc i=(j : ℤ) → I j σ →
      hi.Safe lim σ ∧ hi.val σ=(n : ℤ))
    (hn : (n : ℤ) ≤ lim.word)
    (hT : (∑ j ∈ Finset.range n, (hi.cost+b j+7))+hi.cost+5 ≤ T) :
    Ends lim P d (Stmt.for i hi body) σ T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := (Int.natCast_nonneg n).trans hn
  refine Ends.seq 2 ((∑ j ∈ Finset.range n, (hi.cost+b j+7))+hi.cost+3)
    (Ends.set (by simpa using h0) (by simp) ?_) (by omega)
  have H := Ends.while (lim := lim) (P := P) (d := d) (Q := Q)
    (σ := {σ with loc := Function.update σ.loc i 0})
    (c := Cond.lt (v i) hi) (s := Stmt.seq body (.set i ((Expr.op Op.add (v i ) ( k 1)))))
    (fun j σ => σ.loc i=(j : ℤ) ∧ I j σ) n (fun j => b j+4)
    (by exact ⟨by simp,by simpa using start⟩) ?round ?done
  · refine H.mono ?_ (fun _ h => h)
    simp only [Cond.cost,Expr.cost]
    have hsum : (∑ j ∈ Finset.range n, (1+hi.cost+1+1+(b j+4)))=
        ∑ j ∈ Finset.range n, (hi.cost+b j+7) := by
      apply Finset.sum_congr rfl
      intro j hj
      omega
    rw [hsum]
    omega
  case round =>
    rintro j σ hj ⟨hc,hI⟩
    obtain ⟨hs,hv⟩ := bound j σ hj.le hc hI
    refine ⟨⟨trivial,hs⟩,?_,Ends.seq (b j) 4 ((round j σ hj hc hI).mono le_rfl ?_) le_rfl⟩
    · change σ.loc i < hi.val σ
      rw [hc,hv]
      exact_mod_cast hj
    · rintro σ' ⟨hc',hI'⟩
      have hval : ((Expr.op Op.add (v i ) ( k 1))).val σ'=(j : ℤ)+1 := by simp [hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine Ends.set ⟨trivial,?_,?_⟩ (by simp) ⟨?_,?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |((Expr.op Op.add (v i ) ( k 1))).val σ'| ≤ lim.word
        rw [hval,abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact hI'
  case done =>
    rintro σ ⟨hc,hI⟩
    obtain ⟨hs,hv⟩ := bound n σ le_rfl hc hI
    refine ⟨⟨trivial,hs⟩,?_,done σ hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc,hv]
    exact lt_irrefl _

end ThreeSum.LightSharedReportingLoop
end

section
/-! unit: Submission.ThreeSum.LightSharedReportingLevels (from Submission/Submission/ThreeSum/LightSharedReportingLevels.lean) -/

/-!
# Construct every level once for one occurrence and independent source bands

The loop executes the cubic switch, maintains the exact prefix count and
prefix-array span, and appends one compact catalog per level. Its budget is
the sum of the actual level budgets. Five-cell metadata records are
contiguous; completed payloads remain immutable.
-/

namespace ThreeSum.LightSharedReportingLevels

open Light SubsetAddress LightReportingPrefixCatalog LightReportingSuffixCatalog
open SharedReportingBankLayout SharedReportingBankData SharedReportingBankLevels

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

/-- h,J,level count,source pointer cells,local choose/pair counts,record and
payload destinations. The surrounding initializer computes the level count. -/
def body (pSwitch pCell : ℕ) : Stmt :=
  (Stmt.seq (
  .set 9 (k 1) ) (Stmt.seq (
  .set 10 (k 2) ) (Stmt.seq (
  .set 11 (v 8) ) (Stmt.seq (
  .for 12 (v 2) (
    (Stmt.seq (
    .set 13 ((Expr.op Op.mul (Expr.op Op.mul (k 2 ) ( v 0 )) ( ((Expr.op Op.sub (v 1 ) ( v 12)))))) ) (Stmt.seq (
    .call pSwitch [v 1,v 12,v 13] 14 ) (Stmt.seq (
    .set 15 ((Expr.op Op.sub (v 13 ) ( v 14))) ) (Stmt.seq (
    .call pCell [v 0,v 1,v 12,v 3,v 4,v 14,v 15,v 5,v 6,v 9,v 10,
      (Expr.op Op.add (
      v 7 ) ( (Expr.op Op.mul (k 5 ) ( v 12)))),v 11] 11 ) (Stmt.seq (
    .set 9 ((Expr.op Op.mul (v 9 ) ( v 6))) ) (
    .set 10 ((Expr.op Op.add (Expr.op Op.add (v 10 ) ( k 1 )) ( v 9)))))))))) ) (
  .set 0 (v 11)
)))))

def roundTime (h J i : ℕ) : ℕ :=
  LightSwitch.time (residual h J i)+LightSharedReportingCell.time h J i (boxCut h J i)+800
def time (h J K : ℕ) : ℕ := (∑ i ∈ Finset.range K, (roundTime h J i+8))+100

def program : Program :=
  ReportingHostRelocation.program LightSharedReportingCell.program LightSwitch.program ++ [body 63 62]

theorem program_length : program.length=65 := rfl

structure Resources (lim : Limits) (base h J K B D d : ℕ) : Prop where
  state : ((J+K+512+prefixSpan h K+count h K : ℕ) : ℤ) ≤ lim.word
  space : baseAt base h J K ≤ lim.space
  powers : ((2^(512*h+1) : ℕ) : ℤ) ≤ lim.word
  keys : ∀ i < K, (LightRadixKeys.word (2^(512*h)) (2^(512*h)) i : ℤ) ≤ lim.word
  width : (((J*(512*h)+1)*2^(J*(512*h)+1) : ℕ) : ℤ) ≤ lim.word
  index : ∀ i < K, (LightReportingSortedCatalog.word (J*(512*h)) (count h i) : ℤ) ≤ lim.word
  values : ∀ i < K, (((2^((J-i)*(512*h))*
    ((2^((J-i)*(512*h))*B)*(2^((J-i)*(512*h))*D))) : ℕ) : ℤ) ≤ lim.word
  switch : ∀ i < K, (LightSwitch.word J (residual h J i) : ℤ) ≤ lim.word
  pairDepth : d+512*h+K+8 ≤ lim.depth
  widthDepth : d+J*(512*h)+18 ≤ lim.depth
  sortDepth : ∀ i < K, d+Nat.clog 2 (count h i)+6 ≤ lim.depth

def Inv (μ : ℕ → ℤ) (record base h J K cellL cellR i : ℕ)
    (f g : Finset (Fin (J*(512*h))) → ℤ) (σ : State) : Prop :=
  ∃ (r t cut : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [h,J,K,cellL,cellR,localChoose h,localPairs h,record,base,
      count h i,prefixSpan h i,baseAt base h J i,i,r,t,cut],ν⟩ ∧
    Built ν record base h J i f g ∧ Kept μ ν record ∧ KeptBut μ ν base record (5*K)

theorem program_meets {lim : Limits} {μ : ℕ → ℤ}
    {record base h J K baseL baseR cellL cellR B D d : ℕ}
    (f g : Finset (Fin (J*(512*h))) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hK : K ≤ LightSwitchDepth.depth J+1)
    (hrecords : record+5*K ≤ base)
    (hcellL : cellL < record) (hcellR : cellR < record)
    (hdataL : baseL+(J*(512*h)+1)*downsetCap (J*(512*h)) (2*h*J) ≤ record)
    (hdataR : baseR+(J*(512*h)+1)*downsetCap (J*(512*h)) (2*h*J) ≤ record)
    (R : Resources lim base h J K B D d)
    (hf : ∀ S, S.card ≤ 2*h*J → |f S| ≤ B)
    (hg : ∀ S, S.card ≤ 2*h*J → |g S| ≤ D)
    (hleftRead : μ cellL=(baseL : ℤ)) (hrightRead : μ cellR=(baseR : ℤ))
    (hstoredL : LightZetaStages.StoredThrough μ baseL (2*h*J) f (J*(512*h)))
    (hstoredR : LightZetaStages.StoredThrough μ baseR (2*h*J) g (J*(512*h))) :
    Meets lim program 64 d
      [h,J,K,cellL,cellR,localChoose h,localPairs h,record,base] μ (time h J K)
      (fun result ν => result=(baseAt base h J K : ℤ) ∧
        Built ν record base h J K f g ∧ Kept μ ν record ∧ KeptBut μ ν base record (5*K)) := by
  have hstate := R.state
  have hspace := R.space
  have hdepth := R.widthDepth
  have hbase : base ≤ lim.space := (Nat.le_add_right _ _).trans hspace
  have hKWord : (K : ℤ) ≤ lim.word := by omega
  have hJWord : (J : ℤ) ≤ lim.word := by omega
  have hconstants : (512 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body (p := 64) (by rfl : program[64]?=some (body 63 62))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (base : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (LightSharedReportingLoop.forSum
    (T := (∑ i ∈ Finset.range K, (roundTime h J i+8))+6)
    (Q := Inv μ record base h J K cellL cellR K f g)
    (Inv μ record base h J K cellL cellR · f g) K (roundTime h J)
    ?start ?round ?done ?bound hKWord (by
      simp only [Expr.cost]
      have hs : (∑ i ∈ Finset.range K, (1+roundTime h J i+7))=
          ∑ i ∈ Finset.range K, (roundTime h J i+8) := by
        apply Finset.sum_congr rfl
        intro i hi
        omega
      omega)) ?finish
  case start =>
    refine ⟨0,0,0,μ,?_,Built.empty _ _ _ _ _ _ _,SameOn.refl,fun _ _ => rfl⟩
    simp only [SharedReportingBankLevels.count_zero,span_zero,baseAt_zero]
    simp [update_frame_setLocal]
    exact (frame_append_zeros [h,J,K,cellL,cellR,localChoose h,localPairs h,record,base,1,2,base,0] 3).symm
  case round =>
    rintro i _ hi _ ⟨r,t,cut,ν,rfl,built,kept,keptBlock⟩
    have hiDepth : i ≤ LightSwitchDepth.depth J := by omega
    have hiJ := level_le hiDepth
    have hnext := baseAt_mono base h J (show i+1 ≤ K by omega)
    have hcellSpace : finish (baseAt base h J i) h J i (boxCut h J i) ≤ lim.space := by
      rw [finish_baseAt]
      exact hnext.trans hspace
    have hbefore := baseAt_mono base h J (show i ≤ K by omega)
    have hcurrent : baseAt base h J i ≤ lim.space := hbefore.trans hspace
    have hlocalSpace := (pair_scratch (baseAt base h J i) h J i (boxCut h J i)).trans hcellSpace
    have hwidthSpace := (table_scratch (baseAt base h J i) h J i (boxCut h J i)).trans hcellSpace
    have hW : J*(512*h) ≤ lim.space := by omega
    have hL : 512*h ≤ lim.space := by omega
    have hV : (J-i)*(512*h) ≤ J*(512*h) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hrV := residual_le_width h J i
    have hrNat : residual h J i ≤ lim.space := by omega
    have hrWord : (2 : ℤ)*(h : ℤ)*((J : ℤ)-(i : ℤ)) ≤ lim.word := by
      simpa only [SharedReportingBankLevels.residual,Nat.cast_mul,Nat.cast_sub hiJ,Nat.cast_ofNat] using
        (Int.ofNat_le.mpr hrNat).trans hw
    have hrNZ : (0 : ℤ) ≤ (2 : ℤ)*(h : ℤ)*((J : ℤ)-(i : ℤ)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Int.ofNat_le.mpr hiJ))
    have hN := count_mono h (show i+1 ≤ K by omega)
    have hspan := span_mono h (show i+1 ≤ K by omega)
    have hprod : (count h i : ℤ)*(localPairs h : ℤ)=(count h (i+1) : ℤ) := by
      rw [SharedReportingBankLevels.count_succ,Nat.cast_mul]
    have hprodNZ : (0 : ℤ) ≤ (count h i : ℤ)*(localPairs h : ℤ) := by positivity
    have hspanEq := span_succ h i
    have hrecord : record+5*i+5 ≤ baseAt base h J i := by
      have hb : base ≤ baseAt base h J i := Nat.le_add_right _ _
      omega
    unfold roundTime
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (residual h J i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SharedReportingBankLevels.residual, Nat.cast_sub hiJ, ]; first | omega | (ring_nf; omega)) | omega | (simp [SharedReportingBankLevels.residual, Nat.cast_sub hiJ] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, SharedReportingBankLevels.residual, Nat.cast_sub hiJ] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hs := (ReportingHostRelocation.meets
      (LightSwitch.program_meets (μ := ν) (d := d+1) hiJ (candidates_nonempty hiDepth) (R.switch i hi))
      LightSharedReportingCell.program).append [body 63 62]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SharedReportingBankLevels.residual, ]; first | omega | (ring_nf; omega)) | omega | (simp [SharedReportingBankLevels.residual] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, SharedReportingBankLevels.residual] <;> omega)
      on_goal -1 => (rintro actual νt ⟨hactual,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst νt
    have hswitch := switch_le (h := h) hiDepth
    change Switch.switchIndex J i (residual h J i) ≤ residual h J i at hswitch
    have htWord : (switch h J i : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hswitch.trans hrNat)).trans hw
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (boxCut h J i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, boxCut, switch, hactual, ]; first | omega | (ring_nf; omega)) | omega | (simp [boxCut, switch, hactual] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, boxCut, switch, hactual] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hsourceL : LightZetaStages.StoredThrough ν baseL (2*h*J) f (J*(512*h)) :=
      LightSignedLeafBatch.storedThrough_of_on hstoredL
        (by intro a _ ha; exact kept a (by omega))
    have hsourceR : LightZetaStages.StoredThrough ν baseR (2*h*J) g (J*(512*h)) :=
      LightSignedLeafBatch.storedThrough_of_on hstoredR
        (by intro a _ ha; exact kept a (by omega))
    have hreadL : ν cellL=(baseL : ℤ) := (kept cellL hcellL).trans hleftRead
    have hreadR : ν cellR=(baseR : ℤ) := (kept cellR hcellR).trans hrightRead
    have hc := ((LightSharedReportingCell.program_meets (μ := ν) (d := d+1)
      (k := i) (boxCut := boxCut h J i) (baseL := baseL) (baseR := baseR)
      (cellL := cellL) (cellR := cellR) (free := baseAt base h J i) (rec := record+5*i)
      (B := B) (D := D) (t := switch h J i) hiJ f g hw hconstants hJWord
      ((boxCut_le h J i).trans hrV) (by omega) (by omega) (by omega) (by omega) hrecord
      hcellSpace R.powers (R.keys i hi) R.width (R.index i hi) (R.values i hi) htWord
      (pre_cut hiJ) hf hg hreadL hreadR hsourceL hsourceR
      (by have hh := R.pairDepth; omega) (by have hh := R.widthDepth; omega)
      (by have hh := R.sortDepth i hi; omega)).append
        (LightSwitch.program.map (ReportingHostRelocation.relocate LightSharedReportingCell.program.length))).append
          [body 63 62]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hactual, switch, ]; first | omega | (ring_nf; omega)) | omega | (simp [hactual, switch] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hactual, switch] <;> omega)
      on_goal -1 => (rintro next ν₁ ⟨hnextFree,hentry,_,_,hkeepCell⟩; try with_unfolding_none refine Ends.skip ?_))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count h (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, SharedReportingBankLevels.count_succ, ]; first | omega | (ring_nf; omega)) | omega | (simp [SharedReportingBankLevels.count_succ] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, SharedReportingBankLevels.count_succ] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (prefixSpan h (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, span_succ, ]; first | omega | (ring_nf; omega)) | omega | (simp [span_succ] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, span_succ] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,residual h J i,switch h J i,boxCut h J i,ν₁,?_,?_,?_,?_⟩
    · simp [update_frame_setLocal,hnextFree,finish_baseAt,hactual,switch]
    · exact built.append hiJ hentry hkeepCell (by omega)
    · intro a ha
      exact (hkeepCell a ⟨by omega,Or.inl (by omega)⟩).trans (kept a ha)
    · intro a ⟨ha,houtside⟩
      have hb : base ≤ baseAt base h J i := Nat.le_add_right _ _
      exact (hkeepCell a ⟨by omega,by rcases houtside with h | h <;> omega⟩).trans
        (keptBlock a ⟨ha,houtside⟩)
  case done =>
    rintro _ _ ⟨r,t,cut,ν,rfl,built,kept,keptBlock⟩
    exact ⟨r,t,cut,ν,rfl,built,kept,keptBlock⟩
  case bound =>
    rintro i _ _ _ ⟨r,t,cut,ν,rfl,_,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case finish =>
    rintro _ ⟨r,t,cut,ν,rfl,built,kept,keptBlock⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (baseAt base h J K : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,built,kept,keptBlock⟩

end ThreeSum.LightSharedReportingLevels
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankSources (from Submission/Submission/ThreeSum/SharedReportingBankSources.lean) -/

/-! # Independent source bands and exact reuse for every decoded output -/

namespace ThreeSum.SharedReportingBankSources

open Light GlobalEncoding BlockEncoding BlockIndexedQuery SharedReportingBankData
open BlockSourceOccurrenceOrder BlockSourceSharing OutputDecodeRecords

def bankBase (base h J cut band : ℕ) : ℕ :=
  SourceBandBankLayout.baseAt (SourceBandBankData.first base) h J cut band

def leftCell (base h J cut band occurrence : ℕ) : ℕ := bankBase base h J cut band+2*occurrence
def rightCell (base h J cut band occurrence : ℕ) : ℕ := bankBase base h J cut band+2*occurrence+1

def leftBase (base h J cut band occurrence : ℕ) : ℕ :=
  LightBlockSourceBatchLayout.leftBase (bankBase base h J cut band)
    (LightBlockSourceCatalog.count h J) (J*(512*h)) cut occurrence

def rightBase (base h J cut band occurrence : ℕ) : ℕ :=
  LightBlockSourceBatchLayout.rightBase (bankBase base h J cut band)
    (LightBlockSourceCatalog.count h J) (J*(512*h)) cut occurrence

theorem source_pair {μ : ℕ → ℤ} {fB fC : ℕ → ℤ}
    {base NB NC g h J cut occ i j s : ℕ} {p shift : ℤ}
    (H : SourceBandBankData.Stored μ fB fC base NB NC g h J cut occ p shift)
    (hi : i < SourceBandPairSlices.count NB NC g) (hj : j < SourceBandPairSlices.count NB NC g)
    (hs : s < LightBlockSourceCatalog.count h J) :
    μ (leftCell base h J cut i s)=(leftBase base h J cut i s : ℤ) ∧
      μ (rightCell base h J cut j s)=(rightBase base h J cut j s : ℤ) ∧
      LightZetaStages.StoredThrough μ (leftBase base h J cut i s) cut
        (leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val)
          (representative h J s)) (J*(512*h)) ∧
      LightZetaStages.StoredThrough μ (rightBase base h J cut j s) cut
        (rightSource p shift (SourceBandPartition.source NC g j) (fun t : Fin NC => fC t.val)
          (representative h J s)) (J*(512*h)) :=
  ⟨(H.banks i hi s hs).headerLeft,(H.banks j hj s hs).headerRight,
    (H.banks i hi s hs).left,(H.banks j hj s hs).right⟩

theorem decoded_sources {μ : ℕ → ℤ} {fB fC : ℕ → ℤ}
    {base NB NC g h J occ i j k : ℕ} {p shift : ℤ}
    (H : SourceBandBankData.Stored μ fB fC base NB NC g h J (2*h*J) occ p shift)
    (hi : i < SourceBandPairSlices.count NB NC g) (hj : j < SourceBandPairSlices.count NB NC g)
    (hk : k < localCount h^J) :
    ReportingHostLevelData.Sources μ p shift
      (SourceBandPartition.source NB g i) (SourceBandPartition.source NC g j)
      (fun t : Fin NB => fB t.val) (fun t : Fin NC => fC t.val)
      ((GlobalKeyEnumeration.globalRecords h J).getD k (outputDefault h J))
      (leftBase base h J (2*h*J) i (OutputDecodeOccurrenceCode.code (scheduleSize h) (layerCount h) J k))
      (rightBase base h J (2*h*J) j (OutputDecodeOccurrenceCode.code (scheduleSize h) (layerCount h) J k)) :=
  ⟨(H.decoded hi hk).left,(H.decoded hj hk).right⟩

theorem tables_reuse {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] {h J k : ℕ} {μ : ℕ → ℤ}
    {D : ReportingHostLevelData.Catalog} {hk : k ≤ J}
    (p shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    {q q' : GlobalOutput h J} (ho : outputOccurrences q=outputOccurrences q')
    (H : Tables μ D hk (leftSource p B b q) (rightSource p shift C c q)) :
    Tables μ D hk (leftSource p B b q') (rightSource p shift C c q') := by
  rw [← BlockSourceSharing.leftSource_eq_of_occurrences p B b ho,
    ← BlockSourceSharing.rightSource_eq_of_occurrences p shift C c ho]
  exact H

theorem entry_reuse {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] {h J k record : ℕ} {μ : ℕ → ℤ}
    {D : ReportingHostLevelData.Catalog} {hk : k ≤ J}
    (p shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    {q q' : GlobalOutput h J} (ho : outputOccurrences q=outputOccurrences q')
    (H : Entry μ record D hk (leftSource p B b q) (rightSource p shift C c q)) :
    Entry μ record D hk (leftSource p B b q') (rightSource p shift C c q') :=
  ⟨H.header,tables_reuse p shift B C b c ho H.tables⟩

theorem reporting_decoded {β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] {h J k output record : ℕ} {μ : ℕ → ℤ}
    {D : ReportingHostLevelData.Catalog} {hk : k ≤ J}
    (p shift : ℤ) (B : Finset β) (C : Finset γ) (b : β → ℤ) (c : γ → ℤ)
    (houtput : output < localCount h^J)
    (H : Entry μ record D hk
      (leftSource p B b (representative h J
        (OutputDecodeOccurrenceCode.code (scheduleSize h) (layerCount h) J output)))
      (rightSource p shift C c (representative h J
        (OutputDecodeOccurrenceCode.code (scheduleSize h) (layerCount h) J output)))) :
    ReportingHostLevelData.Stored μ D hk p shift B C b c
      ((GlobalKeyEnumeration.globalRecords h J).getD output (outputDefault h J)) :=
  (tables_reuse p shift B C b c (decoded_occurrences houtput) H.tables).reporting p shift B C b c _

end ThreeSum.SharedReportingBankSources
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankSourceBounds (from Submission/Submission/ThreeSum/SharedReportingBankSourceBounds.lean) -/

/-! # Retained source pointers and complete source families precede the bank end -/

namespace ThreeSum.SharedReportingBankSources

open Light SubsetAddress BlockIndexedQuery GlobalEncoding

theorem source_bounds {base NB NC g h J cut i s : ℕ}
    (hi : i < SourceBandPairSlices.count NB NC g)
    (hs : s < LightBlockSourceCatalog.count h J) :
    leftCell base h J cut i s < SourceBandBankData.finish base NB NC g h J cut ∧
    rightCell base h J cut i s < SourceBandBankData.finish base NB NC g h J cut ∧
    leftBase base h J cut i s+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤
      SourceBandBankData.finish base NB NC g h J cut ∧
    rightBase base h J cut i s+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤
      SourceBandBankData.finish base NB NC g h J cut := by
  have hend := SourceBandBankLayout.baseAt_mono (SourceBandBankData.first base) h J cut
    (show i+1 ≤ SourceBandPairSlices.count NB NC g by omega)
  have hwork := (SourceBandBankLayout.work_le_end (SourceBandBankData.first base) h J cut i).trans hend
  change LightBlockSourceBatchLayout.work (bankBase base h J cut i)
    (LightBlockSourceCatalog.count h J) (J*(512*h)) cut ≤
      SourceBandBankData.finish base NB NC g h J cut at hwork
  have hhead := LightBlockSourceBatchLayout.banks_le_work (bankBase base h J cut i)
    (LightBlockSourceCatalog.count h J) (J*(512*h)) cut
  unfold LightBlockSourceBatchLayout.banks at hhead
  have hright := (LightBlockSourceBatchLayout.right_end_le_masks
    (base := bankBase base h J cut i) (W := J*(512*h)) (cut := cut) hs).trans
    (LightBlockSourceBatchLayout.masks_le_work _ _ _ _)
  have hleft := LightBlockSourceBatchLayout.right_ge_left (bankBase base h J cut i)
    (LightBlockSourceCatalog.count h J) (J*(512*h)) cut s
  change leftBase base h J cut i s ≤ rightBase base h J cut i s at hleft
  change rightBase base h J cut i s+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤
    LightBlockSourceBatchLayout.work (bankBase base h J cut i)
      (LightBlockSourceCatalog.count h J) (J*(512*h)) cut at hright
  unfold leftCell rightCell
  omega

theorem source_card_le (n g i : ℕ) : (SourceBandPartition.source n g i).card ≤ g := by
  rw [SourceBandPartition.source_card]
  exact BandPartition.length_le n g i

theorem left_abs_le (p : ℤ) (NB g i h J s : ℕ) (fB : ℕ → ℤ)
    (S : Finset (Fin (J*(512*h)))) :
    |leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val)
      (BlockSourceOccurrenceOrder.representative h J s) S| ≤ (g : ℤ) :=
  (leftSource_abs_le _ _ _ _ _).trans (Int.ofNat_le.mpr (source_card_le NB g i))

theorem right_abs_le (p shift : ℤ) (NC g i h J s : ℕ) (fC : ℕ → ℤ)
    (S : Finset (Fin (J*(512*h)))) :
    |rightSource p shift (SourceBandPartition.source NC g i) (fun t : Fin NC => fC t.val)
      (BlockSourceOccurrenceOrder.representative h J s) S| ≤ (g : ℤ) :=
  (rightSource_abs_le _ _ _ _ _ _).trans (Int.ofNat_le.mpr (source_card_le NC g i))

end ThreeSum.SharedReportingBankSources
end

section
/-! unit: Submission.ThreeSum.LightSharedReportingPair (from Submission/Submission/ThreeSum/LightSharedReportingPair.lean) -/

/-! # Load the two independent source-band pointer cells for one shared pair -/

namespace ThreeSum.LightSharedReportingPair

open Light GlobalEncoding BlockIndexedQuery BlockSourceOccurrenceOrder
open SharedReportingBankLayout SharedReportingBankLevels SharedReportingBankSources

set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

/-- h,J,level count,first source bank,source-bank span,occurrence,B band,C
band,local choose/pair counts,metadata row,and first free payload. -/
def body (pLevels : ℕ) : Stmt :=
  (Stmt.seq (
  .set 12 ((Expr.op Op.add (Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (v 6 ) ( v 4)) )) ( (Expr.op Op.mul (k 2 ) ( v 5))))) ) (Stmt.seq (
  .set 13 ((Expr.op Op.add (Expr.op Op.add (Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (v 7 ) ( v 4)) )) ( (Expr.op Op.mul (k 2 ) ( v 5)) )) ( k 1))) ) (Stmt.seq (
  .call pLevels [v 0,v 1,v 2,v 12,v 13,v 8,v 9,v 10,v 11] 14 ) (
  .set 0 (v 14)
))))

def time (h J K : ℕ) : ℕ := LightSharedReportingLevels.time h J K+500
def program : Program := LightSharedReportingLevels.program ++ [body 64]
theorem program_length : program.length=66 := rfl

theorem program_meets {lim : Limits} {μ : ℕ → ℤ} {fB fC : ℕ → ℤ}
    {header NB NC g h J occ s i j K record base d : ℕ} {p shift : ℤ}
    (H : SourceBandBankData.Stored μ fB fC header NB NC g h J (2*h*J) occ p shift)
    (hs : s < LightBlockSourceCatalog.count h J)
    (hi : i < SourceBandPairSlices.count NB NC g)
    (hj : j < SourceBandPairSlices.count NB NC g)
    (hw : (lim.space : ℤ) ≤ lim.word) (hK : K ≤ LightSwitchDepth.depth J+1)
    (hsource : SourceBandBankData.finish header NB NC g h J (2*h*J) ≤ record)
    (hrecords : record+5*K ≤ base)
    (R : LightSharedReportingLevels.Resources lim base h J K g g (d+1)) :
    Meets lim program 65 d
      [h,J,K,SourceBandBankData.first header,SourceBandBankLayout.span h J (2*h*J),s,i,j,
        localChoose h,localPairs h,record,base] μ (time h J K)
      (fun result ν => result=(baseAt base h J K : ℤ) ∧
        Built ν record base h J K
          (leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val) (representative h J s))
          (rightSource p shift (SourceBandPartition.source NC g j) (fun t : Fin NC => fC t.val) (representative h J s)) ∧
        Kept μ ν record ∧ KeptBut μ ν base record (5*K)) := by
  have hleft := source_bounds (base := header) (cut := 2*h*J) hi hs
  have hright := source_bounds (base := header) (cut := 2*h*J) hj hs
  have hdata := source_pair H hi hj hs
  have hspace := R.space
  have hdepth := R.widthDepth
  have hstate := R.state
  have hbase : base ≤ lim.space := (Nat.le_add_right _ _).trans hspace
  have hleftAddr : leftCell header h J (2*h*J) i s < record := hleft.1.trans_le hsource
  have hrightAddr : rightCell header h J (2*h*J) j s < record := hright.2.1.trans_le hsource
  have hlNat : SourceBandBankData.first header+i*SourceBandBankLayout.span h J (2*h*J)+2*s < lim.space :=
    hleftAddr.trans_le (by omega)
  have hrNat : SourceBandBankData.first header+j*SourceBandBankLayout.span h J (2*h*J)+2*s+1 < lim.space :=
    hrightAddr.trans_le (by omega)
  have hlZ : (SourceBandBankData.first header : ℤ)+(i : ℤ)*(SourceBandBankLayout.span h J (2*h*J) : ℤ)+2*(s : ℤ) < (lim.space : ℤ) := by
    exact_mod_cast hlNat
  have hrZ : (SourceBandBankData.first header : ℤ)+(j : ℤ)*(SourceBandBankLayout.span h J (2*h*J) : ℤ)+2*(s : ℤ)+1 < (lim.space : ℤ) := by
    exact_mod_cast hrNat
  have hiNZ : (0 : ℤ) ≤ (i : ℤ)*(SourceBandBankLayout.span h J (2*h*J) : ℤ) := by positivity
  have hjNZ : (0 : ℤ) ≤ (j : ℤ)*(SourceBandBankLayout.span h J (2*h*J) : ℤ) := by positivity
  apply Meets.of_body (p := 65) (by rfl : program[65]?=some (body 64))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (leftCell header h J (2*h*J) i s : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, leftCell, bankBase, SourceBandBankLayout.baseAt, ]; first | omega | (ring_nf; omega)) | omega | (simp [leftCell, bankBase, SourceBandBankLayout.baseAt] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, leftCell, bankBase, SourceBandBankLayout.baseAt] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rightCell header h J (2*h*J) j s : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rightCell, bankBase, SourceBandBankLayout.baseAt, ]; first | omega | (ring_nf; omega)) | omega | (simp [rightCell, bankBase, SourceBandBankLayout.baseAt] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rightCell, bankBase, SourceBandBankLayout.baseAt] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hc := (LightSharedReportingLevels.program_meets (d := d+1)
    (record := record) (base := base)
    (leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val) (representative h J s))
    (rightSource p shift (SourceBandPartition.source NC g j) (fun t : Fin NC => fC t.val) (representative h J s))
    hw hK hrecords hleftAddr hrightAddr (hleft.2.2.1.trans hsource) (hright.2.2.2.trans hsource) R
    (fun S _ => left_abs_le p NB g i h J s fB S)
    (fun S _ => right_abs_le p shift NC g j h J s fC S)
    hdata.1 hdata.2.1 hdata.2.2.1 hdata.2.2.2).append [body 64]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ν ⟨hresult,hbuilt,hkeep,hkeepBlock⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (baseAt base h J K : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresult, ]; first | omega | (ring_nf; omega)) | omega | (simp [hresult] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hresult] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,hbuilt,hkeep,hkeepBlock⟩

end ThreeSum.LightSharedReportingPair
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankRows (from Submission/Submission/ThreeSum/SharedReportingBankRows.lean) -/

/-! # Exact occurrence/B-band/C-band row order and retained catalog ownership -/

namespace ThreeSum.SharedReportingBankRows

open Light GlobalEncoding BlockIndexedQuery BlockSourceOccurrenceOrder
open SharedReportingBankData SharedReportingBankLayout SharedReportingBankLevels
open LightReportingPrefixCatalog LightReportingSuffixCatalog ReportingHostLevelData

set_option maxHeartbeats 1800000

def pairs (S nb nc : ℕ) : ℕ := S*nb*nc
def rank (nb nc s i j : ℕ) : ℕ := (s*nb+i)*nc+j
def total (h J NB NC g : ℕ) : ℕ :=
  pairs (LightBlockSourceCatalog.count h J) (BandPartition.size NB g) (BandPartition.size NC g)
def rowRecord (record K q : ℕ) : ℕ := record+5*K*q
def rowBase (base h J K q : ℕ) : ℕ := base+q*offset h J K

theorem digit_injective {n a b c d : ℕ} (hb : b < n) (hd : d < n)
    (he : a*n+b=c*n+d) : a=c ∧ b=d := by
  have hmod := congrArg (fun x => x%n) he
  have hbd : b=d := by simpa [Nat.add_mod,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hd] using hmod
  have hp : a*n=c*n := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) hp,hbd⟩

theorem rank_injective {nb nc s i j s' i' j' : ℕ}
    (hi : i < nb) (hj : j < nc) (hi' : i' < nb) (hj' : j' < nc)
    (he : rank nb nc s i j=rank nb nc s' i' j') : s=s' ∧ i=i' ∧ j=j' := by
  have hinner := digit_injective hj hj' he
  have houter := digit_injective hi hi' hinner.1
  exact ⟨houter.1,houter.2,hinner.2⟩

theorem rank_lt {S nb nc s i j : ℕ} (hs : s < S) (hi : i < nb) (hj : j < nc) :
    rank nb nc s i j < pairs S nb nc := by
  have hx : s*nb+i < S*nb := calc
    _ < s*nb+nb := Nat.add_lt_add_left hi _
    _ = (s+1)*nb := by ring
    _ ≤ S*nb := Nat.mul_le_mul_right nb (by omega)
  calc
    _ < (s*nb+i)*nc+nc := Nat.add_lt_add_left hj _
    _ = (s*nb+i+1)*nc := by ring
    _ ≤ S*nb*nc := Nat.mul_le_mul_right nc (by omega)

theorem occurrence_lt {S nb nc s i j : ℕ}
    (he : rank nb nc s i j < pairs S nb nc) : s < S := by
  by_contra h
  have hs : S ≤ s := by omega
  have hp : S*nb ≤ s*nb+i := (Nat.mul_le_mul_right nb hs).trans (Nat.le_add_right _ _)
  have hq : S*nb*nc ≤ (s*nb+i)*nc+j :=
    (Nat.mul_le_mul_right nc hp).trans (Nat.le_add_right _ _)
  exact (not_lt_of_ge hq) he

theorem rank_next_c (nb nc s i j : ℕ) : rank nb nc s i (j+1)=rank nb nc s i j+1 := by
  unfold rank
  omega

theorem rank_next_b {nb nc s i j : ℕ} (hj : j+1=nc) :
    rank nb nc s (i+1) 0=rank nb nc s i j+1 := by
  subst nc
  unfold rank
  ring

theorem rank_next_s {nb nc s i j : ℕ} (hi : i+1=nb) (hj : j+1=nc) :
    rank nb nc (s+1) 0 0=rank nb nc s i j+1 := by
  subst nb nc
  unfold rank
  ring

theorem rowRecord_zero (record K : ℕ) : rowRecord record K 0=record := by simp [rowRecord]
theorem rowBase_zero (base h J K : ℕ) : rowBase base h J K 0=base := by simp [rowBase]
theorem rowRecord_succ (record K q : ℕ) : rowRecord record K (q+1)=rowRecord record K q+5*K := by
  unfold rowRecord
  ring
theorem rowBase_next (base h J K q : ℕ) :
    baseAt (rowBase base h J K q) h J K=rowBase base h J K (q+1) := by
  unfold rowBase baseAt
  ring
theorem rowBase_mono (base h J K : ℕ) : Monotone (rowBase base h J K) := by
  intro i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

theorem entry_of_later_block {h J k record nextRecord n low bound : ℕ} {μ ν : ℕ → ℤ}
    {D : Catalog} {hk : k ≤ J} {f g : Finset (Fin (J*(512*h))) → ℤ}
    (H : Entry μ record D hk f g) (heq : KeptBut μ ν bound nextRecord n)
    (hrecord : record+5 ≤ nextRecord) (hnext : nextRecord+n ≤ low)
    (hlow : low ≤ bound) (hindexLow : low ≤ D.indexBase)
    (hptrLow : low ≤ D.ptrBase) (hboxLow : low ≤ D.boxBase)
    (hindex : D.indexBase+count h k ≤ bound) (hptr : D.ptrBase+count h k ≤ bound)
    (hbox : D.boxBase+count h k*stride ((J-k)*(512*h)) D.boxCut ≤ bound) :
    Entry ν record D hk f g := by
  refine ⟨?_,H.tables.of_window (fun a ha hb => heq a ⟨hb,Or.inr (by omega)⟩)
    hindexLow hptrLow hboxLow hindex hptr hbox⟩
  intro i hi
  have hi' : i < 5 := by
    simpa only [Catalog.record,List.length_map,List.length_cons,List.length_nil] using hi
  exact (heq _ ⟨by omega,Or.inl (by omega)⟩).trans (H.header i hi)

theorem levels_of_later_row {μ ν : ℕ → ℤ} {record base h J K nextRecord nextBase : ℕ}
    {f g : Finset (Fin (J*(512*h))) → ℤ}
    (H : Built μ record base h J K f g)
    (heq : KeptBut μ ν nextBase nextRecord (5*K))
    (hrecords : record+5*K ≤ nextRecord) (hnext : nextRecord+5*K ≤ base)
    (hpayload : baseAt base h J K ≤ nextBase) : Built ν record base h J K f g := by
  intro k hk
  obtain ⟨hkJ,Hk⟩ := H k hk
  have hlow := catalog_low base h J k
  have hend := catalog_end base h J k
  have hbefore := (baseAt_mono base h J (show k+1 ≤ K by omega)).trans hpayload
  refine ⟨hkJ,entry_of_later_block Hk heq (by omega) hnext
    ((Nat.le_add_right _ _).trans hpayload) hlow.1 hlow.2.1 hlow.2.2
    (hend.1.trans hbefore) (hend.2.1.trans hbefore) (hend.2.2.trans hbefore)⟩

def Done (μ : ℕ → ℤ) (record base h J K NB NC g processed : ℕ)
    (fB fC : ℕ → ℤ) (p shift : ℤ) : Prop :=
  ∀ s < LightBlockSourceCatalog.count h J, ∀ i < BandPartition.size NB g,
    ∀ j < BandPartition.size NC g,
    rank (BandPartition.size NB g) (BandPartition.size NC g) s i j < processed →
    Built μ (rowRecord record K (rank (BandPartition.size NB g) (BandPartition.size NC g) s i j))
      (rowBase base h J K (rank (BandPartition.size NB g) (BandPartition.size NC g) s i j)) h J K
      (leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val) (representative h J s))
      (rightSource p shift (SourceBandPartition.source NC g j) (fun t : Fin NC => fC t.val) (representative h J s))

theorem Done.empty (μ : ℕ → ℤ) (record base h J K NB NC g : ℕ)
    (fB fC : ℕ → ℤ) (p shift : ℤ) : Done μ record base h J K NB NC g 0 fB fC p shift := by
  intro s hs i hi j hj hr
  omega

theorem Done.append {μ ν : ℕ → ℤ} {record base h J K NB NC g s i j q : ℕ}
    {fB fC : ℕ → ℤ} {p shift : ℤ}
    (H : Done μ record base h J K NB NC g q fB fC p shift)
    (hs : s < LightBlockSourceCatalog.count h J) (hi : i < BandPartition.size NB g)
    (hj : j < BandPartition.size NC g)
    (hq : q=rank (BandPartition.size NB g) (BandPartition.size NC g) s i j)
    (Hnew : Built ν (rowRecord record K q) (rowBase base h J K q) h J K
      (leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val) (representative h J s))
      (rightSource p shift (SourceBandPartition.source NC g j) (fun t : Fin NC => fC t.val) (representative h J s)))
    (heq : KeptBut μ ν (rowBase base h J K q) (rowRecord record K q) (5*K))
    (hslab : record+5*K*total h J NB NC g ≤ base) :
    Done ν record base h J K NB NC g (q+1) fB fC p shift := by
  have hqLt : q < total h J NB NC g := by rw [hq]; exact rank_lt hs hi hj
  have hmeta := Nat.mul_le_mul_left (5*K) (show q+1 ≤ total h J NB NC g by omega)
  have hnext : rowRecord record K q+5*K ≤ base := by unfold rowRecord; nlinarith
  intro s' hs' i' hi' j' hj' hr
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | hr
  · have Hold := H s' hs' i' hi' j' hj' hr
    have hm := Nat.mul_le_mul_left (5*K) (show
      rank (BandPartition.size NB g) (BandPartition.size NC g) s' i' j'+1 ≤ q by omega)
    apply levels_of_later_row Hold heq
    · unfold rowRecord
      nlinarith
    · exact hnext.trans (Nat.le_add_right _ _)
    · rw [rowBase_next]
      exact rowBase_mono base h J K (by omega)
  · have hh := rank_injective hi' hj' hi hj (hr.trans hq)
    rcases hh with ⟨rfl,rfl,rfl⟩
    simpa only [← hq] using Hnew

end ThreeSum.SharedReportingBankRows
end

section
/-! unit: Submission.ThreeSum.LightSharedReportingBank (from Submission/Submission/ThreeSum/LightSharedReportingBank.lean) -/

/-!
# One actual shared catalog bank in occurrence, B-band, C-band order

One flat loop has exactly S*nb*nc rounds. Three scalar carry counters give
the occurrence and two independent bands, with C varying fastest. No
quotient, output-subset, lift, or A-incidence loop is used to enumerate
these shared rows. All earlier metadata and payloads remain retained.
-/

namespace ThreeSum.LightSharedReportingBank

open Light GlobalEncoding SharedReportingBankLayout SharedReportingBankLevels
open SharedReportingBankRows

set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

/-- h,J,K,source first/span,S,nb,nc,H,E,metadata base,payload base. -/
def body (pPair : ℕ) : Stmt :=
  (Stmt.seq (
  .set 17 ((Expr.op Op.mul (Expr.op Op.mul (v 5 ) ( v 6 )) ( v 7))) ) (Stmt.seq (
  .set 12 (k 0) ) (Stmt.seq (
  .set 13 (k 0) ) (Stmt.seq (
  .set 14 (k 0) ) (Stmt.seq (
  .set 15 (v 10) ) (Stmt.seq (
  .set 16 (v 11) ) (Stmt.seq (
  .for 18 (v 17) (
    (Stmt.seq (
    .call pPair [v 0,v 1,v 2,v 3,v 4,v 12,v 13,v 14,v 8,v 9,v 15,v 16] 16 ) (Stmt.seq (
    .set 16 (v 16) ) (Stmt.seq (
    .set 15 ((Expr.op Op.add (v 15 ) ( (Expr.op Op.mul (k 5 ) ( v 2))))) ) (
    .ite ((Cond.lt ((Expr.op Op.add (v 14 ) ( k 1)) ) ( v 7)))
      (.set 14 ((Expr.op Op.add (v 14 ) ( k 1))))
      ((Stmt.seq (.set 14 (k 0) ) (
        .ite ((Cond.lt ((Expr.op Op.add (v 13 ) ( k 1)) ) ( v 6)))
          (.set 13 ((Expr.op Op.add (v 13 ) ( k 1))))
          ((Stmt.seq (.set 13 (k 0) ) ( .set 12 ((Expr.op Op.add (v 12 ) ( k 1)))))))))))))) ) (
  .set 0 (v 16)
))))))))

def time (h J K NB NC g : ℕ) : ℕ :=
  total h J NB NC g*(LightSharedReportingPair.time h J K+1000)+300

def controlWord (h J K NB NC g : ℕ) : ℕ :=
  LightBlockSourceCatalog.count h J*BandPartition.size NB g+
  LightBlockSourceCatalog.count h J+BandPartition.size NB g+BandPartition.size NC g+J+K+512

def program : Program := LightSharedReportingPair.program ++ [body 65]
theorem program_length : program.length=67 := rfl

def Inv (μ : ℕ → ℤ) (fB fC : ℕ → ℤ) (p shift : ℤ)
    (header record base h J K NB NC g q : ℕ) (σ : State) : Prop :=
  ∃ (s i j : ℕ) (ν : ℕ → ℤ),
    σ=⟨frame [h,J,K,SourceBandBankData.first header,SourceBandBankLayout.span h J (2*h*J),
      LightBlockSourceCatalog.count h J,BandPartition.size NB g,BandPartition.size NC g,
      localChoose h,localPairs h,record,base,s,i,j,rowRecord record K q,rowBase base h J K q,
      total h J NB NC g,q],ν⟩ ∧
    q=rank (BandPartition.size NB g) (BandPartition.size NC g) s i j ∧
    s ≤ LightBlockSourceCatalog.count h J ∧ i ≤ BandPartition.size NB g ∧ j ≤ BandPartition.size NC g ∧
    (0 < total h J NB NC g → i < BandPartition.size NB g ∧ j < BandPartition.size NC g) ∧
    Done ν record base h J K NB NC g q fB fC p shift ∧ Kept μ ν record ∧
    KeptBut μ ν base record (5*K*total h J NB NC g)

theorem program_meets {lim : Limits} {μ : ℕ → ℤ} {fB fC : ℕ → ℤ}
    {header record base NB NC g h J K occ d : ℕ} {p shift : ℤ}
    (H : SourceBandBankData.Stored μ fB fC header NB NC g h J (2*h*J) occ p shift)
    (hw : (lim.space : ℤ) ≤ lim.word) (hKpos : 0 < K)
    (hK : K ≤ LightSwitchDepth.depth J+1)
    (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ header)
    (hsource : SourceBandBankData.finish header NB NC g h J (2*h*J) ≤ record)
    (hslab : record+5*K*total h J NB NC g ≤ base)
    (hspace : rowBase base h J K (total h J NB NC g) ≤ lim.space)
    (hword : (controlWord h J K NB NC g : ℤ) ≤ lim.word)
    (R : ∀ q < total h J NB NC g,
      LightSharedReportingLevels.Resources lim (rowBase base h J K q) h J K g g (d+2)) :
    Meets lim program 66 d
      [h,J,K,SourceBandBankData.first header,SourceBandBankLayout.span h J (2*h*J),
        LightBlockSourceCatalog.count h J,BandPartition.size NB g,BandPartition.size NC g,
        localChoose h,localPairs h,record,base] μ (time h J K NB NC g)
      (fun result ν => result=(rowBase base h J K (total h J NB NC g) : ℤ) ∧
        Done ν record base h J K NB NC g (total h J NB NC g) fB fC p shift ∧
        Kept μ ν record ∧ KeptBut μ ν base record (5*K*total h J NB NC g)) := by
  have hbase : base ≤ lim.space := (Nat.le_add_right _ _).trans hspace
  have hP : total h J NB NC g ≤ lim.space := by
    have hh := Nat.le_mul_of_pos_left (total h J NB NC g) (show 0 < 5*K by omega)
    omega
  have hPWord : (total h J NB NC g : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hP).trans hw
  have hcontrol := hword
  unfold controlWord at hcontrol
  have hpOne : (LightBlockSourceCatalog.count h J : ℤ)*(BandPartition.size NB g : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (show LightBlockSourceCatalog.count h J*BandPartition.size NB g ≤ controlWord h J K NB NC g by
      unfold controlWord; omega)).trans hword
  have hpOneNZ : (0 : ℤ) ≤ (LightBlockSourceCatalog.count h J : ℤ)*(BandPartition.size NB g : ℤ) := by positivity
  have hpTwo : (LightBlockSourceCatalog.count h J : ℤ)*(BandPartition.size NB g : ℤ)*
      (BandPartition.size NC g : ℤ) ≤ lim.word := by
    simpa only [total,pairs,Nat.cast_mul] using hPWord
  have hpTwoNZ : (0 : ℤ) ≤ (LightBlockSourceCatalog.count h J : ℤ)*(BandPartition.size NB g : ℤ)*
      (BandPartition.size NC g : ℤ) := by positivity
  apply Meets.of_body (p := 66) (by rfl : program[66]?=some (body 65))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (total h J NB NC g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, total, pairs, ]; first | omega | (ring_nf; omega)) | omega | (simp [total, pairs] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, total, pairs] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (record : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (base : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := total h J NB NC g*(LightSharedReportingPair.time h J K+1000)+6)
    (Q := Inv μ fB fC p shift header record base h J K NB NC g (total h J NB NC g))
    (Inv μ fB fC p shift header record base h J K NB NC g)
    (total h J NB NC g) (LightSharedReportingPair.time h J K+992)
    ?start ?round ?done ?bound) ?finish
  case start =>
    refine ⟨0,0,0,μ,?_,by simp [rank],by omega,by omega,by omega,?_,Done.empty _ _ _ _ _ _ _ _ _ _ _ _ _,
      SameOn.refl,fun _ _ => rfl⟩
    · simp [update_frame_setLocal,rowRecord,rowBase]
    · intro hp
      constructor
      · by_contra hz
        have he : BandPartition.size NB g=0 := by omega
        simp [total,pairs,he] at hp
      · by_contra hz
        have he : BandPartition.size NC g=0 := by omega
        simp [total,pairs,he] at hp
  case round =>
    rintro q _ hq _ ⟨s,i,j,ν,rfl,hrank,hs,hi,hj,hstrict,built,kept,keptBlock⟩
    obtain ⟨hi',hj'⟩ := hstrict (by omega)
    have hs' : s < LightBlockSourceCatalog.count h J :=
      occurrence_lt (by rw [← hrank]; exact hq)
    have hsourceNow := H.of_kept kept hocc hsource
    have hR := R q hq
    have hdepth := hR.widthDepth
    have hsource' : SourceBandBankData.finish header NB NC g h J (2*h*J) ≤ rowRecord record K q :=
      hsource.trans (Nat.le_add_right _ _)
    have hmeta := Nat.mul_le_mul_left (5*K) (show q+1 ≤ total h J NB NC g by omega)
    have hrecordNext : rowRecord record K q+5*K ≤ base := by unfold rowRecord; nlinarith
    have hrecordRow : rowRecord record K q+5*K ≤ rowBase base h J K q :=
      hrecordNext.trans (Nat.le_add_right _ _)
    have hnextSpace := (rowBase_mono base h J K (show q+1 ≤ total h J NB NC g by omega)).trans hspace
    have hcurrent : rowBase base h J K q ≤ lim.space :=
      (rowBase_mono base h J K (show q ≤ total h J NB NC g by omega)).trans hspace
    have hrecEq := rowRecord_succ record K q
    have hc := (LightSharedReportingPair.program_meets (d := d+1) (record := rowRecord record K q)
      (base := rowBase base h J K q) hsourceNow hs'
      (hi'.trans_le (le_max_left _ _)) (hj'.trans_le (le_max_right _ _))
      hw hK hsource' hrecordRow hR).append [body 65]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨hresult,hrow,hkeepRow,hkeepRowBlock⟩; try with_unfolding_none refine Ends.skip ?_))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rowBase base h J K (q+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresult, rowBase_next, ]; first | omega | (ring_nf; omega)) | omega | (simp [hresult, rowBase_next] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hresult, rowBase_next] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rowRecord record K (q+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rowRecord_succ, ]; first | omega | (ring_nf; omega)) | omega | (simp [rowRecord_succ] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rowRecord_succ] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hdone := built.append hs' hi' hj' hrank hrow hkeepRowBlock hslab
    have hkeep : Kept μ ν₁ record := by
      intro a ha
      exact (hkeepRow a (ha.trans_le (Nat.le_add_right _ _))).trans (kept a ha)
    have hkeepBlock : KeptBut μ ν₁ base record (5*K*total h J NB NC g) := by
      intro a ⟨ha,hout⟩
      have hb : base ≤ rowBase base h J K q := Nat.le_add_right _ _
      have hr : record ≤ rowRecord record K q := Nat.le_add_right _ _
      have hrecTotal : rowRecord record K q+5*K ≤ record+5*K*total h J NB NC g := by
        unfold rowRecord
        nlinarith
      exact (hkeepRowBlock a ⟨by omega,by rcases hout with h | h <;> omega⟩).trans
        (keptBlock a ⟨ha,hout⟩)
    have hfinal (s' i' j' : ℕ) (hS : s' ≤ LightBlockSourceCatalog.count h J)
        (hI : i' < BandPartition.size NB g) (hJ : j' < BandPartition.size NC g)
        (he : q+1=rank (BandPartition.size NB g) (BandPartition.size NC g) s' i' j') :
        let σ : State := ⟨frame [h,J,K,SourceBandBankData.first header,SourceBandBankLayout.span h J (2*h*J),
          LightBlockSourceCatalog.count h J,BandPartition.size NB g,BandPartition.size NC g,
          localChoose h,localPairs h,record,base,s',i',j',rowRecord record K (q+1),
          rowBase base h J K (q+1),total h J NB NC g,q],ν₁⟩
        σ.loc 18=(q : ℤ) ∧ Inv μ fB fC p shift header record base h J K NB NC g (q+1)
          {σ with loc := Function.update σ.loc 18 ((q : ℤ)+1)} := by
      refine ⟨by simp,s',i',j',ν₁,by simp [update_frame_setLocal],he,hS,hI.le,hJ.le,
        fun _ => ⟨hI,hJ⟩,hdone,hkeep,hkeepBlock⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((j : ℤ)+1 < (BandPartition.size NC g : ℤ)) (fun hjNext => ?_) (fun hjNext => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hjn : j+1 < BandPartition.size NC g := by exact_mod_cast hjNext
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (j+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      simpa [update_frame_setLocal] using hfinal s i (j+1) hs hi' hjn
        (by rw [rank_next_c,← hrank])
    · have hjLast : j+1=BandPartition.size NC g := by omega
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((i : ℤ)+1 < (BandPartition.size NB g : ℤ)) (fun hiNext => ?_) (fun hiNext => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · have hin : i+1 < BandPartition.size NB g := by exact_mod_cast hiNext
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (i+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        simpa [update_frame_setLocal] using hfinal s (i+1) 0 hs hin (by omega)
          (by rw [rank_next_b hjLast,← hrank])
      · have hiLast : i+1=BandPartition.size NB g := by omega
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (s+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        simpa [update_frame_setLocal] using hfinal (s+1) 0 0 (by omega) (by omega) (by omega)
          (by rw [rank_next_s hiLast hjLast,← hrank])
  case done =>
    rintro _ _ ⟨s,i,j,ν,rfl,hrank,hs,hi,hj,hstrict,built,kept,keptBlock⟩
    exact ⟨s,i,j,ν,rfl,hrank,hs,hi,hj,hstrict,built,kept,keptBlock⟩
  case bound =>
    rintro q _ _ _ ⟨s,i,j,ν,rfl,_,_,_,_,_,_,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case finish =>
    rintro _ ⟨s,i,j,ν,rfl,_,_,_,_,_,built,kept,keptBlock⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (rowBase base h J K (total h J NB NC g) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,built,kept,keptBlock⟩

end ThreeSum.LightSharedReportingBank
end

section
/-! unit: Submission.ThreeSum.LightSharedReportingCounts (from Submission/Submission/ThreeSum/LightSharedReportingCounts.lean) -/

/-! # Compute the two local combinatorial counts from an actual Pascal table -/

namespace ThreeSum.LightSharedReportingCounts

open Light LightPascal LightSubsetAddress SubsetAddress SharedReportingBankLayout

set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

/-- h, two-cell count destination, Pascal scratch. -/
def body (pBuild : ℕ) : Stmt :=
  (Stmt.seq (
  .set 3 ((Expr.op Op.mul (k 512 ) ( v 0))) ) (Stmt.seq (
  .call pBuild [v 2,v 3] 4 ) (Stmt.seq (
  .set 5 (M ((Expr.op Op.add (Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (v 3 ) ( ((Expr.op Op.add (v 3 ) ( k 1))))) )) ( v 0)))) ) (Stmt.seq (
  .set 6 (M ((Expr.op Op.add (Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (v 3 ) ( ((Expr.op Op.add (v 3 ) ( k 1))))) )) ( (Expr.op Op.mul (k 2 ) ( v 0)))))) ) (Stmt.seq (
  .set 7 (M ((Expr.op Op.add (Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (Expr.op Op.mul (k 2 ) ( v 0 )) ( ((Expr.op Op.add (v 3 ) ( k 1))))) )) ( v 0)))) ) (Stmt.seq (
  .set 8 ((Expr.op Op.mul (v 6 ) ( v 7))) ) (Stmt.seq (
  .store (v 1) (v 5) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 1 ) ( k 1))) (v 8) ) (
  .set 0 (v 8)
)))))))))

def program : Program := [body 1,buildBody 2 3,fillBody,rowBody 4,LightArray.linearBody]
def time (h : ℕ) : ℕ := buildTime (512*h)+300

theorem program_meets {lim : Limits} {μ : ℕ → ℤ} {h dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (horder : dst+2 ≤ work)
    (hconstants : (512 : ℤ) ≤ lim.word)
    (hspace : work+tableSize (512*h) ≤ lim.space)
    (hpowWord : ((2^(512*h+1) : ℕ) : ℤ) ≤ lim.word)
    (hcountWord : (localPairs h : ℤ) ≤ lim.word) (hd : d+512*h+3 ≤ lim.depth) :
    Meets lim program 0 d [h,dst,work] μ (time h)
      (fun r ν => r=(localPairs h : ℤ) ∧ SegN ν dst [localChoose h,localPairs h] ∧ Kept μ ν dst) := by
  have hh : h ≤ 512*h := by omega
  have h2h : 2*h ≤ 512*h := by omega
  have hstride : 512*h+1 ≤ tableSize (512*h) := by unfold tableSize; nlinarith
  have hL : 512*h ≤ lim.space := by omega
  have hlocal : localChoose h ≤ 2^(512*h+1) :=
    (Nat.choose_le_two_pow (512*h) h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hchoose2 : (512*h).choose (2*h) ≤ 2^(512*h+1) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsplit : (2*h).choose h ≤ 2^(512*h+1) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply Meets.of_body (p := 0) (by rfl : program[0]?=some (body 1))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (512*h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((build_meets (P := program) (pBuild := 1) (pFill := 2) (pRow := 3) (pLinear := 4) (d := d+1) (dst := work) (L := 512*h) rfl rfl rfl rfl hw (by omega) hspace hpowWord) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (build_meets (P := program) (pBuild := 1) (pFill := 2) (pRow := 3) (pLinear := 4) (d := d+1) (dst := work) (L := 512*h) rfl rfl rfl rfl hw (by omega) hspace hpowWord) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime] <;> omega)
      on_goal -1 => (rintro result ν₁ ⟨htable,hkeepBuild⟩; try with_unfolding_none refine Ends.skip ?_))
  have hreadH := htable (512*h) le_rfl h hh
  have hreadE₁ := htable (512*h) le_rfl (2*h) h2h
  have hreadE₂ := htable (2*h) h2h h (by omega)
  have hcellH := cell_offset_lt (show 512*h ≤ 512*h from le_rfl) hh
  have hcellE₁ := cell_offset_lt (show 512*h ≤ 512*h from le_rfl) h2h
  have hcellE₂ := cell_offset_lt h2h hh
  have hrowNZ : (0 : ℤ) ≤ 512*(h : ℤ)*(512*(h : ℤ)+1) := by positivity
  have hrowAddr : (work : ℤ)+512*(h : ℤ)*(512*(h : ℤ)+1)+2*(h : ℤ) < (lim.space : ℤ) := by
    exact_mod_cast (show work+512*h*(512*h+1)+2*h < lim.space by omega)
  have hgroupNZ : (0 : ℤ) ≤ 2*(h : ℤ)*(512*(h : ℤ)+1) := by positivity
  have hgroupAddr : (work : ℤ)+2*(h : ℤ)*(512*(h : ℤ)+1)+(h : ℤ) < (lim.space : ℤ) := by
    exact_mod_cast (show work+2*h*(512*h+1)+h < lim.space by omega)
  have hprod : ((512*h).choose (2*h) : ℤ)*((2*h).choose h : ℤ)=(localPairs h : ℤ) := by
    simp only [localPairs,localWidth,LightReportingPrefixArrays.localCount,Nat.cast_mul]
  have hprodNZ : (0 : ℤ) ≤ ((512*h).choose (2*h) : ℤ)*((2*h).choose h : ℤ) := by positivity
  have haH : ((work : ℤ)+(512*(h : ℤ))*(512*(h : ℤ)+1)+(h : ℤ)).toNat=
      work+(512*h)*(512*h+1)+h := by
    have he : (work : ℤ)+(512*(h : ℤ))*(512*(h : ℤ)+1)+(h : ℤ)=
        ((work+(512*h)*(512*h+1)+h : ℕ) : ℤ) := by push_cast; ring
    rw [he,Int.toNat_natCast]
  have haE₁ : ((work : ℤ)+(512*(h : ℤ))*(512*(h : ℤ)+1)+2*(h : ℤ)).toNat=
      work+(512*h)*(512*h+1)+2*h := by
    have he : (work : ℤ)+(512*(h : ℤ))*(512*(h : ℤ)+1)+2*(h : ℤ)=
        ((work+(512*h)*(512*h+1)+2*h : ℕ) : ℤ) := by push_cast; ring
    rw [he,Int.toNat_natCast]
  have haE₂ : ((work : ℤ)+2*(h : ℤ)*(512*(h : ℤ)+1)+(h : ℤ)).toNat=
      work+2*h*(512*h+1)+h := by
    have he : (work : ℤ)+2*(h : ℤ)*(512*(h : ℤ)+1)+(h : ℤ)=
        ((work+2*h*(512*h+1)+h : ℕ) : ℤ) := by push_cast; ring
    rw [he,Int.toNat_natCast]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localChoose h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadH, haH, localChoose, localWidth, buildTime, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadH, haH, localChoose, localWidth, buildTime, rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadH, haH, localChoose, localWidth, buildTime, rowTime, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((512*h).choose (2*h) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadE₁, haE₁, buildTime, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadE₁, haE₁, buildTime, rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadE₁, haE₁, buildTime, rowTime, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((2*h).choose h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadE₂, haE₂, buildTime, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadE₂, haE₂, buildTime, rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadE₂, haE₂, buildTime, rowTime, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localPairs h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, localPairs, localWidth, LightReportingPrefixArrays.localCount, buildTime, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [localPairs, localWidth, LightReportingPrefixArrays.localCount, buildTime, rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, localPairs, localWidth, LightReportingPrefixArrays.localCount, buildTime, rowTime, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (localChoose h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (localPairs h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localPairs h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, buildTime, rowTime, LightArray.linearTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [buildTime, rowTime, LightArray.linearTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, buildTime, rowTime, LightArray.linearTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,?_,?_⟩
  · intro i hi
    have hi' : i < 2 := by simpa using hi
    interval_cases i <;> simp [SegN]
  · intro a ha
    change Function.update (Function.update ν₁ dst (localChoose h : ℤ)) (dst+1) (localPairs h : ℤ) a=μ a
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    exact hkeepBuild a (Or.inl (by omega))

theorem time_bound (h : ℕ) : time h ≤ 1500*(512*h+1)^2 := by
  have hb := buildTime_bound (512*h)
  unfold time
  nlinarith [Nat.one_le_pow' 2 (512*h)]

end ThreeSum.LightSharedReportingCounts
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankHeader (from Submission/Submission/ThreeSum/SharedReportingBankHeader.lean) -/

/-! # A retained header for the complete shared reporting catalog bank -/

namespace ThreeSum.SharedReportingBankHeader

open Light GlobalEncoding SharedReportingBankRows SharedReportingBankLevels
open SharedReportingBankLayout SharedReportingBankData

set_option maxHeartbeats 1900000

def levels (J : ℕ) : ℕ := LightSwitchDepth.depth J+1
def records (free : ℕ) : ℕ := free+9
def payload (free h J NB NC g : ℕ) : ℕ :=
  records free+5*levels J*total h J NB NC g
def finish (free h J NB NC g : ℕ) : ℕ :=
  rowBase (payload free h J NB NC g) h J (levels J) (total h J NB NC g)
def header (free h J NB NC g : ℕ) : List ℕ :=
  [records free,payload free h J NB NC g,levels J,LightBlockSourceCatalog.count h J,
    BandPartition.size NB g,BandPartition.size NC g,finish free h J NB NC g,
    localChoose h,localPairs h]

theorem levels_pos (J : ℕ) : 0 < levels J := by unfold levels; omega
theorem records_le_payload (free h J NB NC g : ℕ) :
    records free ≤ payload free h J NB NC g := Nat.le_add_right _ _
theorem payload_le_finish (free h J NB NC g : ℕ) :
    payload free h J NB NC g ≤ finish free h J NB NC g := Nat.le_add_right _ _
theorem header_length (free h J NB NC g : ℕ) : (header free h J NB NC g).length=9 := rfl

theorem levels_of_after {μ ν : ℕ → ℤ} {record base h J K low : ℕ}
    {f g : Finset (Fin (J*(512*h))) → ℤ}
    (H : Built μ record base h J K f g) (heq : ∀ a, low ≤ a → ν a=μ a)
    (hrecord : low ≤ record) (hbase : low ≤ base) : Built ν record base h J K f g := by
  intro k hk
  obtain ⟨hkJ,Hk⟩ := H k hk
  have hlo := catalog_low base h J k
  refine ⟨hkJ,⟨?_,Hk.tables.of_after heq (hbase.trans hlo.1)
    (hbase.trans hlo.2.1) (hbase.trans hlo.2.2)⟩⟩
  intro i hi
  exact (heq _ (by omega)).trans (Hk.header i hi)

theorem done_of_after {μ ν : ℕ → ℤ} {record base h J K NB NC g processed low : ℕ}
    {fB fC : ℕ → ℤ} {p shift : ℤ}
    (H : Done μ record base h J K NB NC g processed fB fC p shift)
    (heq : ∀ a, low ≤ a → ν a=μ a) (hrecord : low ≤ record) (hbase : low ≤ base) :
    Done ν record base h J K NB NC g processed fB fC p shift := by
  intro s hs i hi j hj hr
  exact levels_of_after (H s hs i hi j hj hr) heq
    (hrecord.trans (Nat.le_add_right _ _)) (hbase.trans (Nat.le_add_right _ _))

theorem levels_of_kept {μ ν : ℕ → ℤ} {record base h J K bound : ℕ}
    {f g : Finset (Fin (J*(512*h))) → ℤ}
    (H : Built μ record base h J K f g) (heq : Kept μ ν bound)
    (hrecord : record+5*K ≤ bound) (hbase : baseAt base h J K ≤ bound) :
    Built ν record base h J K f g := by
  intro k hk
  obtain ⟨hkJ,Hk⟩ := H k hk
  have hend := catalog_end base h J k
  have hbefore := (baseAt_mono base h J (show k+1 ≤ K by omega)).trans hbase
  refine ⟨hkJ,Hk.of_kept heq (by omega) (hend.1.trans hbefore)
    (hend.2.1.trans hbefore) (hend.2.2.trans hbefore)⟩

structure Stored (μ : ℕ → ℤ) (free h J NB NC g : ℕ) (fB fC : ℕ → ℤ) (p shift : ℤ) : Prop where
  heads : SegN μ free (header free h J NB NC g)
  rows : Done μ (records free) (payload free h J NB NC g) h J (levels J) NB NC g
    (total h J NB NC g) fB fC p shift

theorem Stored.of_kept {μ ν : ℕ → ℤ} {free h J NB NC g bound : ℕ}
    {fB fC : ℕ → ℤ} {p shift : ℤ}
    (H : Stored μ free h J NB NC g fB fC p shift) (heq : Kept μ ν bound)
    (hbound : finish free h J NB NC g ≤ bound) : Stored ν free h J NB NC g fB fC p shift := by
  have hmeta := (records_le_payload free h J NB NC g).trans
    ((payload_le_finish free h J NB NC g).trans hbound)
  refine ⟨?_,?_⟩
  · intro i hi
    have hi' : i < 9 := by simpa [SegN,header] using hi
    exact (heq _ (by unfold records at hmeta; omega)).trans (H.heads i hi)
  · intro s hs i hi j hj hr
    have Hrow := H.rows s hs i hi j hj hr
    apply levels_of_kept Hrow heq
    · have hh := Nat.mul_le_mul_left (5*levels J) (show
        rank (BandPartition.size NB g) (BandPartition.size NC g) s i j+1 ≤ total h J NB NC g by omega)
      have hp := (payload_le_finish free h J NB NC g).trans hbound
      unfold rowRecord payload at *
      nlinarith
    · rw [rowBase_next]
      exact (rowBase_mono _ h J (levels J) (show
        rank (BandPartition.size NB g) (BandPartition.size NC g) s i j+1 ≤ total h J NB NC g by omega)).trans hbound

theorem Stored.row {μ : ℕ → ℤ} {free h J NB NC g s i j : ℕ}
    {fB fC : ℕ → ℤ} {p shift : ℤ}
    (H : Stored μ free h J NB NC g fB fC p shift)
    (hs : s < LightBlockSourceCatalog.count h J) (hi : i < BandPartition.size NB g)
    (hj : j < BandPartition.size NC g) :
    Built μ (rowRecord (records free) (levels J) (rank (BandPartition.size NB g) (BandPartition.size NC g) s i j))
      (rowBase (payload free h J NB NC g) h J (levels J) (rank (BandPartition.size NB g) (BandPartition.size NC g) s i j))
      h J (levels J)
      (BlockIndexedQuery.leftSource p (SourceBandPartition.source NB g i) (fun t : Fin NB => fB t.val)
        (BlockSourceOccurrenceOrder.representative h J s))
      (BlockIndexedQuery.rightSource p shift (SourceBandPartition.source NC g j) (fun t : Fin NC => fC t.val)
        (BlockSourceOccurrenceOrder.representative h J s)) :=
  H.rows s hs i hi j hj (rank_lt hs hi hj)

end ThreeSum.SharedReportingBankHeader
end

section
/-! unit: Submission.ThreeSum.LightSharedReportingHost (from Submission/Submission/ThreeSum/LightSharedReportingHost.lean) -/

/-!
# Execute the shared reporting bank from retained source headers

The inclusive terminal level count and both local combinatorial counts
are computed by actual programs. Occurrence count, band counts, and the
source-bank first pointer and stride are loaded from their retained
headers. The nine-cell result header precedes all five-cell level records
and compact catalog payloads.
-/

namespace ThreeSum.LightSharedReportingHost

open Light GlobalEncoding SharedReportingBankLayout SharedReportingBankRows
open SharedReportingBankHeader

set_option maxHeartbeats 3900000
set_option maxRecDepth 16000

/-- h,J,source controls header,source pair header,source bank header,free. -/
def body (pDepth pCounts pBank : ℕ) : Stmt :=
  (Stmt.seq (
  .set 7 (M ((Expr.op Op.add (v 2 ) ( k 1)))) ) (Stmt.seq (
  .set 8 (M ((Expr.op Op.add (v 3 ) ( k 1)))) ) (Stmt.seq (
  .set 9 (M ((Expr.op Op.add (v 3 ) ( k 3)))) ) (Stmt.seq (
  .set 10 (M (v 4)) ) (Stmt.seq (
  .set 11 (M ((Expr.op Op.add (v 4 ) ( k 2)))) ) (Stmt.seq (
  .call pDepth [v 1] 6 ) (Stmt.seq (
  .set 6 ((Expr.op Op.add (v 6 ) ( k 1))) ) (Stmt.seq (
  .set 12 ((Expr.op Op.add (v 5 ) ( k 9))) ) (Stmt.seq (
  .call pCounts [v 0,(Expr.op Op.add (v 5 ) ( k 7)),v 12] 13 ) (Stmt.seq (
  .set 14 (M ((Expr.op Op.add (v 5 ) ( k 7)))) ) (Stmt.seq (
  .set 15 ((Expr.op Op.mul (Expr.op Op.mul (v 7 ) ( v 8 )) ( v 9))) ) (Stmt.seq (
  .set 16 ((Expr.op Op.add (v 12 ) ( (Expr.op Op.mul (Expr.op Op.mul (k 5 ) ( v 6 )) ( v 15))))) ) (Stmt.seq (
  .call pBank [v 0,v 1,v 6,v 10,v 11,v 7,v 8,v 9,v 14,v 13,v 12,v 16] 17 ) (Stmt.seq (
  .set 17 (v 17) ) (Stmt.seq (
  .store (v 5) (v 12) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 1))) (v 16) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 2))) (v 6) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 3))) (v 7) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 4))) (v 8) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 5))) (v 9) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 5 ) ( k 6))) (v 17) ) (
  .set 0 (v 17)
))))))))))))))))))))))

def depthPrefix : Program := LightSharedReportingBank.program ++
  LightSwitchDepth.program.map (ReportingHostRelocation.relocate LightSharedReportingBank.program.length)
def countMap : Program :=
  LightSharedReportingCounts.program.map (ReportingHostRelocation.relocate depthPrefix.length)
def program : Program := depthPrefix ++ countMap ++ [body 67 69 66]
theorem program_length : program.length=75 := rfl

def time (h J NB NC g : ℕ) : ℕ :=
  LightSwitchDepth.time J+LightSharedReportingCounts.time h+
    LightSharedReportingBank.time h J (levels J) NB NC g+3000
def space (free h J NB NC g : ℕ) : ℕ :=
  max (records free+LightPascal.tableSize (512*h)) (finish free h J NB NC g)

structure Resources (lim : Limits) (free h J NB NC g d : ℕ) : Prop where
  space : space free h J NB NC g ≤ lim.space
  control : (LightSharedReportingBank.controlWord h J (levels J) NB NC g : ℤ) ≤ lim.word
  span : (SourceBandBankLayout.span h J (2*h*J) : ℤ) ≤ lim.word
  powers : ((2^(512*h+1) : ℕ) : ℤ) ≤ lim.word
  pairs : (localPairs h : ℤ) ≤ lim.word
  depthWord : (LightSwitchDepth.word J : ℤ) ≤ lim.word
  depth : d+512*h+4 ≤ lim.depth
  bank : ∀ q < total h J NB NC g,
    LightSharedReportingLevels.Resources lim
      (rowBase (payload free h J NB NC g) h J (levels J) q) h J (levels J) g g (d+3)

theorem program_meets {lim : Limits} {μ : ℕ → ℤ} {fB fC : ℕ → ℤ}
    {controls pairHeader bankHeader free NB NC g h J occ p m d : ℕ} {shift : ℤ}
    (Hcontrol : Seg μ controls (SourceControlLayout.values h J (2*h*J)))
    (Hpair : SourceBandPairData.Stored μ fB fC pairHeader NB NC g p m shift)
    (Hbank : SourceBandBankData.Stored μ fB fC bankHeader NB NC g h J (2*h*J) occ (p : ℤ) shift)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hcontrol : controls+3 ≤ free) (hpair : pairHeader+8 ≤ free)
    (hocc : occ+LightBlockSourceCatalog.count h J*J ≤ bankHeader)
    (hsource : SourceBandBankData.finish bankHeader NB NC g h J (2*h*J) ≤ free)
    (R : Resources lim free h J NB NC g d) :
    Meets lim program 74 d [h,J,controls,pairHeader,bankHeader,free] μ (time h J NB NC g)
      (fun result ν => result=(finish free h J NB NC g : ℤ) ∧
        Stored ν free h J NB NC g fB fC (p : ℤ) shift ∧ Kept μ ν free) := by
  have hfinish : finish free h J NB NC g ≤ lim.space := (le_max_right _ _).trans R.space
  have hpascal : records free+LightPascal.tableSize (512*h) ≤ lim.space :=
    (le_max_left _ _).trans R.space
  have hpayload : payload free h J NB NC g ≤ lim.space := (payload_le_finish _ _ _ _ _ _).trans hfinish
  have hrecords : records free ≤ lim.space := (records_le_payload _ _ _ _ _ _).trans hpayload
  have hfree : free+9 ≤ lim.space := hrecords
  have hsourceStart : bankHeader+5 ≤ SourceBandBankData.finish bankHeader NB NC g h J (2*h*J) :=
    Nat.le_add_right _ _
  have hctl := R.control
  unfold LightSharedReportingBank.controlWord at hctl
  have hconstants : (512 : ℤ) ≤ lim.word := by exact_mod_cast (show (512 : ℤ) ≤ lim.word by omega)
  have hchoose : localChoose h ≤ 2^(512*h+1) :=
    (Nat.choose_le_two_pow (512*h) h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hdepth := R.depth
  have hdepthJ : LightSwitchDepth.depth J ≤ J := SharedReportingBankLevels.level_le le_rfl
  have hspan := R.span
  have hpairs := R.pairs
  have hpow := R.powers
  have hdword := R.depthWord
  have hKword : ((5*levels J : ℕ) : ℤ) ≤ lim.word := by
    apply (Int.ofNat_le.mpr (show 5*levels J ≤ LightSwitchDepth.word J by
      unfold levels LightSwitchDepth.depth LightSwitchDepth.word
      omega)).trans R.depthWord
  have hPword : (total h J NB NC g : ℤ) ≤ lim.word := by
    have hh := Nat.le_mul_of_pos_left (total h J NB NC g) (show 0 < 5*levels J by
      have hk := levels_pos J
      omega)
    exact (Int.ofNat_le.mpr (show total h J NB NC g ≤ lim.space by unfold payload at hpayload; omega)).trans hw
  have hpOne : (LightBlockSourceCatalog.count h J : ℤ)*(BandPartition.size NB g : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (show LightBlockSourceCatalog.count h J*BandPartition.size NB g ≤
      LightSharedReportingBank.controlWord h J (levels J) NB NC g by
      unfold LightSharedReportingBank.controlWord; omega)).trans R.control
  have hpOneNZ : (0 : ℤ) ≤ (LightBlockSourceCatalog.count h J : ℤ)*(BandPartition.size NB g : ℤ) := by positivity
  have hpTwo : (LightBlockSourceCatalog.count h J : ℤ)*(BandPartition.size NB g : ℤ)*
      (BandPartition.size NC g : ℤ) ≤ lim.word := by
    simpa only [total,SharedReportingBankRows.pairs,Nat.cast_mul] using hPword
  have hpTwoNZ : (0 : ℤ) ≤ (LightBlockSourceCatalog.count h J : ℤ)*(BandPartition.size NB g : ℤ)*
      (BandPartition.size NC g : ℤ) := by positivity
  have hmetaNZ : (0 : ℤ) ≤ 5*(levels J : ℤ)*(total h J NB NC g : ℤ) := by positivity
  have hmetaWord : 5*(levels J : ℤ)*(total h J NB NC g : ℤ) ≤ lim.word := by
    exact_mod_cast (show ((5*levels J*total h J NB NC g : ℕ) : ℤ) ≤ lim.word from
      (Int.ofNat_le.mpr (show 5*levels J*total h J NB NC g ≤ lim.space by unfold payload at hpayload; omega)).trans hw)
  have hpayloadWord : (records free : ℤ)+5*(levels J : ℤ)*(total h J NB NC g : ℤ) ≤ lim.word := by
    simpa only [payload,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      (Int.ofNat_le.mpr hpayload).trans hw
  have hreadS : μ (controls+1)=(LightBlockSourceCatalog.count h J : ℤ) := by
    simpa [SourceControlLayout.values] using Hcontrol.getD (i := 1) (by simp [SourceControlLayout.values]) 0
  obtain ⟨_,hreadNB,_,hreadNC,_⟩ := SourceBandPairSlices.heads_read Hpair
  obtain ⟨hreadFirst,_,hreadSpan,_⟩ := Hbank.heads_read
  have haS : ((controls : ℤ)+1).toNat=controls+1 := by omega
  have haB : ((pairHeader : ℤ)+1).toNat=pairHeader+1 := by omega
  have haC : ((pairHeader : ℤ)+3).toNat=pairHeader+3 := by omega
  have haSpan : ((bankHeader : ℤ)+2).toNat=bankHeader+2 := by omega
  have haH : ((free : ℤ)+7).toNat=free+7 := by omega
  apply Meets.of_body (p := 74) (by rfl : program[74]?=some (body 67 69 66))
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (LightBlockSourceCatalog.count h J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadS, haS, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadS, haS, records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadS, haS, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (BandPartition.size NB g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadNB, haB, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadNB, haB, records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadNB, haB, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (BandPartition.size NC g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadNC, haC, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadNC, haC, records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadNC, haC, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (SourceBandBankData.first bankHeader : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadFirst, SourceBandBankData.first, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadFirst, SourceBandBankData.first, records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadFirst, SourceBandBankData.first, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (SourceBandBankLayout.span h J (2*h*J) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadSpan, haSpan, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadSpan, haSpan, records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadSpan, haSpan, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hdepthCall := ((ReportingHostRelocation.meets
    (LightSwitchDepth.program_meets (μ := μ) (d := d+1) R.depthWord (by omega))
    LightSharedReportingBank.program).append countMap).append [body 67 69 66]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hdepthCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hdepthCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro resultDepth νt ⟨hresultDepth,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst νt
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (levels J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresultDepth, levels, ]; first | omega | (ring_nf; omega)) | omega | (simp [hresultDepth, levels] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hresultDepth, levels] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (records free : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hcountCall := (ReportingHostRelocation.meets
    (LightSharedReportingCounts.program_meets (μ := μ) (d := d+1) (h := h) (dst := free+7)
      (work := records free) hw (by unfold records; omega) hconstants hpascal R.powers R.pairs (by omega))
    depthPrefix).append [body 67 69 66]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcountCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcountCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, records] <;> omega)
      on_goal -1 => (rintro resultPairs ν₁ ⟨hresultPairs,hcounts,hkeepCounts⟩; try with_unfolding_none refine Ends.skip ?_))
  have hreadH : ν₁ (free+7)=(localChoose h : ℤ) := by
    simpa [SegN] using hcounts.getD (i := 0) (by simp [SegN]) 0
  have hreadE : ν₁ (free+8)=(localPairs h : ℤ) := by
    simpa [SegN,Nat.add_assoc] using hcounts.getD (i := 1) (by simp [SegN]) 0
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localChoose h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hreadH, haH, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [hreadH, haH, records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hreadH, haH, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (total h J NB NC g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, total, SharedReportingBankRows.pairs, ]; first | omega | (ring_nf; omega)) | omega | (simp [total, SharedReportingBankRows.pairs] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, total, SharedReportingBankRows.pairs] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (payload free h J NB NC g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, payload, ]; first | omega | (ring_nf; omega)) | omega | (simp [payload] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, payload] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hkeptFree : Kept μ ν₁ free := fun a ha => hkeepCounts a (by omega)
  have hbankNow := Hbank.of_kept hkeptFree hocc hsource
  have hbankCall := (((LightSharedReportingBank.program_meets (μ := ν₁) (d := d+1)
    (record := records free) (base := payload free h J NB NC g) hbankNow hw (levels_pos J)
    (by rfl) hocc (hsource.trans (by unfold records; omega)) le_rfl hfinish R.control R.bank).append
      (LightSwitchDepth.program.map (ReportingHostRelocation.relocate LightSharedReportingBank.program.length))).append
      countMap).append [body 67 69 66]
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hbankCall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hbankCall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresultPairs, ]; first | omega | (ring_nf; omega)) | omega | (simp [hresultPairs] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hresultPairs] <;> omega)
      on_goal -1 => (rintro result ν₂ ⟨hresult,hrows,hkeepBank,_⟩; try with_unfolding_none refine Ends.skip ?_))
  have hresultFinish : result=(finish free h J NB NC g : ℤ) := hresult
  have hreadH₂ : ν₂ (free+7)=(localChoose h : ℤ) :=
    (hkeepBank _ (by unfold records; omega)).trans hreadH
  have hreadE₂ : ν₂ (free+8)=(localPairs h : ℤ) :=
    (hkeepBank _ (by unfold records; omega)).trans hreadE
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (finish free h J NB NC g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresultFinish, ]; first | omega | (ring_nf; omega)) | omega | (simp [hresultFinish] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hresultFinish] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen free (records free : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+1) (payload free h J NB NC g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+2) (levels J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+3) (LightBlockSourceCatalog.count h J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+4) (BandPartition.size NB g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+5) (BandPartition.size NC g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+6) (finish free h J NB NC g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, records, ]; first | omega | (ring_nf; omega)) | omega | (simp [records] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, records] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (finish free h J NB NC g : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,⟨?_,?_⟩,?_⟩
  · intro i hi
    have hi' : i < 9 := by simpa [SegN,header] using hi
    interval_cases i <;> simp [SegN,header,hreadH₂,hreadE₂]
  · apply done_of_after hrows ?_ le_rfl (records_le_payload _ _ _ _ _ _)
    intro a ha
    have h0 : a ≠ free := by unfold records at ha; omega
    have h1 : a ≠ free+1 := by unfold records at ha; omega
    have h2 : a ≠ free+2 := by unfold records at ha; omega
    have h3 : a ≠ free+3 := by unfold records at ha; omega
    have h4 : a ≠ free+4 := by unfold records at ha; omega
    have h5 : a ≠ free+5 := by unfold records at ha; omega
    have h6 : a ≠ free+6 := by unfold records at ha; omega
    simp [Function.update_of_ne,h0,h1,h2,h3,h4,h5,h6]
  · intro a ha
    have h0 : a ≠ free := by omega
    have h1 : a ≠ free+1 := by omega
    have h2 : a ≠ free+2 := by omega
    have h3 : a ≠ free+3 := by omega
    have h4 : a ≠ free+4 := by omega
    have h5 : a ≠ free+5 := by omega
    have h6 : a ≠ free+6 := by omega
    simp only [Function.update_of_ne h6,Function.update_of_ne h5,Function.update_of_ne h4,
      Function.update_of_ne h3,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
    exact (hkeepBank _ (by unfold records; omega)).trans (hkeptFree a ha)

end ThreeSum.LightSharedReportingHost
end

section
/-! unit: Submission.ThreeSum.ReportingHostCatalogCosts (from Submission/Submission/ThreeSum/ReportingHostCatalogCosts.lean) -/

/-!
# Charging the actual shared suffix catalog to the original finite ledger

The bound uses the exact physically constructed local table size and the
proved full prefix-key cardinality. Physical enumeration and lookup of those
prefix keys remain separate executable components.
-/

namespace ThreeSum.ReportingHostCatalogCosts

set_option maxRecDepth 8000

open ThreeSum.SubsetAddress ThreeSum.LightBlockQuery ThreeSum.BlockIndexedQuery
open ReportingHostPrefixCatalog ReportingHostSuffixCosts

theorem prefix_card_pos (h k : ℕ) : 0 < Fintype.card (Prefix h k) := by
  rw [prefix_card]
  exact Nat.pow_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))

theorem catalog_time_le_layer {W V offset cut n : ℕ} (hfit : offset+V ≤ W)
    (hhalf : cut ≤ V/2) (hn : 0 < n) :
    LightReportingSuffixCatalogSetup.time W V cut offset n ≤
      100000*(W+1)^5*n*V.choose cut := by
  have hcut : cut ≤ V := hhalf.trans (Nat.div_le_self _ _)
  have ht := LightReportingSuffixCatalogSetup.time_bound (n := n) hfit hcut
  have hc := downsetCap_add_one_le_layer hhalf
  have hv : V+2 ≤ 2*(W+1) := by omega
  have hn' : n+1 ≤ 2*n := by omega
  calc
    _ ≤ 23000*(W+1)^4*((V+2)*V.choose cut)*(n+1) :=
      ht.trans (Nat.mul_le_mul_right (n+1) (Nat.mul_le_mul_left (23000*(W+1)^4) hc))
    _ ≤ 23000*(W+1)^4*((2*(W+1))*V.choose cut)*(2*n) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left (23000*(W+1)^4) (Nat.mul_le_mul_right _ hv)) hn'
    _ = 92000*(W+1)^5*n*V.choose cut := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem block_catalog_time_le_layer {h J k cut : ℕ} (hk : k ≤ J)
    (hcut : cut ≤ residualSize h J k) :
    LightReportingSuffixCatalogSetup.time (width h J) (suffixStage J (512*h) k) cut (k*(512*h))
      (Fintype.card (Prefix h k)) ≤
      100000*(width h J+1)^5*(((512*h).choose (2*h)*(2*h).choose h)^k)*
        (256*residualSize h J k).choose cut := by
  have hhalf : cut ≤ suffixStage J (512*h) k/2 := by
    rw [suffix_width_eq]
    omega
  calc
    _ ≤ 100000*(width h J+1)^5*(Fintype.card (Prefix h k))*
        (suffixStage J (512*h) k).choose cut :=
      catalog_time_le_layer (W := width h J) (V := suffixStage J (512*h) k)
        (offset := k*(512*h)) (ReportingHostSuffix.block_fit hk) hhalf (prefix_card_pos h k)
    _ = _ := by rw [prefix_card,suffix_width_eq]

theorem prefix_card_eq_ledger {n h k : ℕ} (hsize : 2*h = Scales.muZero n) :
    Fintype.card (Prefix h k) = CostLedger.prefixChoices n k := by
  have hhalf : Scales.muZero n/2 = h := by omega
  have hwidth : 512*h = 256*Scales.muZero n := by omega
  rw [prefix_card,CostLedger.prefixChoices,CostLedger.microOutputs,CostLedger.microPartitions,
    hwidth,hsize,hhalf]

theorem catalog_time_le_prefixBoxes {n h J k : ℕ}
    (hsize : 2*h = Scales.muZero n) (hblocks : J = Scales.blockCount (Scales.inputBits n))
    (hk : k ≤ J) :
    LightReportingSuffixCatalogSetup.time (width h J) (suffixStage J (512*h) k)
      (Switch.residualSize n k-Switch.actualSwitch n k) (k*(512*h))
      (Fintype.card (Prefix h k)) ≤ 100000*(width h J+1)^5*CostLedger.prefixBoxes n k := by
  have hres : residualSize h J k = Switch.residualSize n k := by
    simp only [residualSize,Switch.residualSize,hsize,hblocks]
  have hcount : (((512*h).choose (2*h)*(2*h).choose h)^k) = CostLedger.prefixChoices n k :=
    (prefix_card h k).symm.trans (prefix_card_eq_ledger hsize)
  have hcut : Switch.residualSize n k-Switch.actualSwitch n k ≤ residualSize h J k := by
    rw [hres]
    exact Nat.sub_le _ _
  have ht := block_catalog_time_le_layer hk hcut
  calc
    _ ≤ 100000*(width h J+1)^5*(((512*h).choose (2*h)*(2*h).choose h)^k)*
        (256*residualSize h J k).choose (Switch.residualSize n k-Switch.actualSwitch n k) := ht
    _ = _ := by rw [hcount,hres]; simp only [CostLedger.prefixBoxes,CostLedger.suffixBoxes,Nat.mul_assoc]

theorem actual_catalog_time_le_prefixBoxes {n k : ℕ}
    (hk : k ≤ Scales.blockCount (Scales.inputBits n)) :
    LightReportingSuffixCatalogSetup.time
      (width (Scales.microHalf (Scales.inputBits n)) (Scales.blockCount (Scales.inputBits n)))
      (suffixStage (Scales.blockCount (Scales.inputBits n))
        (512*Scales.microHalf (Scales.inputBits n)) k)
      (Switch.residualSize n k-Switch.actualSwitch n k)
      (k*(512*Scales.microHalf (Scales.inputBits n)))
      (Fintype.card (Prefix (Scales.microHalf (Scales.inputBits n)) k)) ≤
      100000*(width (Scales.microHalf (Scales.inputBits n)) (Scales.blockCount (Scales.inputBits n))+1)^5*
        CostLedger.prefixBoxes n k :=
  catalog_time_le_prefixBoxes rfl rfl hk

end ThreeSum.ReportingHostCatalogCosts
end

section
/-! unit: Submission.ThreeSum.SharedReportingCosts (from Submission/Submission/ThreeSum/SharedReportingCosts.lean) -/

/-!
# Charge the complete shared reporting catalog constructor

The actual prefix constructor enumerates the local balanced pairs even at
level zero. That additive local cost is included explicitly and bounded by
the existing local-search factor. Prefix generation, suffix tables and the
sorted physical lookup index are all charged in the complete bound below.
-/

namespace ThreeSum.SharedReportingCosts

open Scales CostLedger ReportingHostPrefixCatalog

set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

def half (n : ℕ) : ℕ := microHalf (inputBits n)
def blocks (n : ℕ) : ℕ := blockCount (inputBits n)
def localWidth (n : ℕ) : ℕ := 512*half n
def width (n : ℕ) : ℕ := blocks n*localWidth n
def localCount (n : ℕ) : ℕ := LightReportingPrefixArrays.localCount (localWidth n) (half n)

def overhead (n : ℕ) : ℕ :=
  100000*(width n+1)^5+5000*(localWidth n+1)^2*(localSearch 257 n+1)+
    1200*(blocks n+1)+2000*(width n+1)+1050

def time (n k : ℕ) : ℕ := LightReportingCatalogIndex.time (half n) (blocks n) k
  (Switch.residualSize n k-Switch.actualSwitch n k)

/-- The complete local row-pair enumeration is a subpolynomial microblock
factor, including at level zero where the prefix count itself is one. -/
theorem local_count_le_search (n : ℕ) : localCount n ≤ localSearch 257 n := by
  have hsize : 2*half n=muZero n := rfl
  unfold localCount LightReportingPrefixArrays.localCount localWidth
  calc
    _ ≤ 2^(512*half n)*2^(2*half n) :=
      Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
    _ = 2^(257*(2*half n)) := by rw [← pow_add]; congr 1; ring
    _ = 2^(257*muZero n) := by rw [hsize]
    _ ≤ localSearch 257 n :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 257 (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _))

theorem prefix_count_eq (n k : ℕ) :
    LightReportingPrefixCatalog.count (half n) k=prefixChoices n k := by
  have hcard : LightReportingPrefixCatalog.count (half n) k=Fintype.card (Prefix (half n) k) := by
    rw [prefix_card]
    rfl
  exact hcard.trans (ReportingHostCatalogCosts.prefix_card_eq_ledger rfl)

theorem prefix_count_le_boxes (n k : ℕ) :
    LightReportingPrefixCatalog.count (half n) k ≤ prefixBoxes n k := by
  rw [prefix_count_eq]
  exact Nat.le_mul_of_pos_right _ (suffixBoxes_pos n k)

/-- Every operation in the closed52-procedure constructor is included. -/
theorem time_le_boxes {n k : ℕ} (hk : k ≤ blocks n) :
    time n k ≤ overhead n*prefixBoxes n k := by
  let N := LightReportingPrefixCatalog.count (half n) k
  let X := prefixBoxes n k
  have hX : 0 < X := prefixBoxes_pos n k
  have hN : N ≤ X := prefix_count_le_boxes n k
  have hN1 : N+1 ≤ 2*X := by omega
  have hlocal := LightReportingPrefixArrays.time_bound (L := localWidth n) (h := half n) (k := k)
    (by unfold localWidth; omega)
  have hE := local_count_le_search n
  have hlocalTerm := Nat.mul_le_mul_left (5000*(localWidth n+1)^2) (Nat.add_le_add_right hE 1)
  have hlocalTermX := (Nat.le_mul_of_pos_right
    (5000*(localWidth n+1)^2*(localSearch 257 n+1)) hX)
  have hprefixTerm := Nat.mul_le_mul (Nat.mul_le_mul_left 600 (Nat.add_le_add_right hk 1)) hN1
  have hprefixTime : LightReportingPrefixArrays.time (localWidth n) (half n) k ≤
      (5000*(localWidth n+1)^2*(localSearch 257 n+1))*X+1200*(blocks n+1)*X+300 := by
    change LightReportingPrefixArrays.time (localWidth n) (half n) k ≤
      5000*(localWidth n+1)^2*(localCount n+1)+600*(k+1)*(N+1)+300 at hlocal
    have hprefixTerm' : 600*(k+1)*(N+1) ≤ 1200*(blocks n+1)*X := by
      convert hprefixTerm using 1 <;> ring
    omega
  have hsuffix := ReportingHostCatalogCosts.actual_catalog_time_le_prefixBoxes hk
  have hcard : Fintype.card (Prefix (half n) k)=N := by rw [prefix_card]; rfl
  change LightReportingSuffixCatalogSetup.time (width n) ((blocks n-k)*localWidth n)
    (Switch.residualSize n k-Switch.actualSwitch n k) (k*localWidth n)
    (Fintype.card (Prefix (half n) k)) ≤ 100000*(width n+1)^5*X at hsuffix
  rw [hcard] at hsuffix
  change LightReportingSuffixCatalogSetup.time (width n) ((blocks n-k)*localWidth n)
    (Switch.residualSize n k-Switch.actualSwitch n k) (k*localWidth n) N ≤
    100000*(width n+1)^5*X at hsuffix
  have hsort := ReportingHostCatalogIndexCosts.prefix_index_setup_time_le
    (h := half n) (J := blocks n) hk
  change LightReportingSortedCatalog.time (width n) N ≤ 1000*(width n+1)*(N+1) at hsort
  have hsortX : LightReportingSortedCatalog.time (width n) N ≤ 2000*(width n+1)*X := by
    calc
      _ ≤ 1000*(width n+1)*(N+1) := hsort
      _ ≤ 1000*(width n+1)*(2*X) := Nat.mul_le_mul_left _ hN1
      _ = _ := by ring
  have hconstant : 1050 ≤ 1050*X := Nat.le_mul_of_pos_right _ hX
  unfold time LightReportingCatalogIndex.time LightReportingPrefixCatalog.time
  change LightReportingPrefixArrays.time (localWidth n) (half n) k+
    LightReportingSuffixCatalogSetup.time (width n) ((blocks n-k)*localWidth n)
      (Switch.residualSize n k-Switch.actualSwitch n k) (k*localWidth n) N+500+
    LightReportingSortedCatalog.time (width n) N+250 ≤ overhead n*X
  unfold overhead
  simp only [Nat.add_mul]
  omega

theorem terminal_le_blocks (n : ℕ) : Switch.terminalDepth n ≤ blocks n := by
  have hh := Switch.actual_depth_condition (n := n) (le_refl (Switch.terminalDepth n))
  change 20*Switch.terminalDepth n ≤ 13*blocks n at hh
  omega

def levelsTime (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (Switch.terminalDepth n+1), time n k

def sharedTime (n : ℕ) : ℕ :=
  3*CostLedger.bandCount n^2*TrimScales.scheduleCount n*levelsTime n

def budget (n : ℕ) : ℕ := overhead n*StageBounds.boxCount n

theorem levels_time_le (n : ℕ) : levelsTime n ≤ overhead n*allPrefixBoxes n := by
  unfold levelsTime allPrefixBoxes
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  apply time_le_boxes
  exact (Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (terminal_le_blocks n)

theorem shared_time_le (n : ℕ) : sharedTime n ≤ budget n := by
  have hh := Nat.mul_le_mul_left
    (3*CostLedger.bandCount n^2*TrimScales.scheduleCount n) (levels_time_le n)
  unfold sharedTime budget StageBounds.boxCount
  convert hh using 1 <;> ring

end ThreeSum.SharedReportingCosts
end

section
/-! unit: Submission.ThreeSum.SharedReportingCostBounds (from Submission/Submission/ThreeSum/SharedReportingCostBounds.lean) -/

/-!
# Exponent of the complete shared-catalog invocation budget

The local balanced-pair enumeration and all polynomial factors in the
concrete52-procedure constructor have exponent zero. Multiplying the
existing box ledger by this overhead therefore preserves its exponent.
This charges catalog invocations; the surrounding bank iterator is separate.
-/

namespace ThreeSum.SharedReportingCosts

open Filter Real Scales Parameters StageBounds ArithmeticStageBounds
open scoped Topology

set_option maxHeartbeats 1500000

noncomputable section

theorem bits_powerBound : PowerBound inputBits 0 := by
  have hh : PowerBound (fun n => primeWindow n^2) 0 := by
    simpa only [mul_zero] using window_powerBound.pow 2
  exact powerBound_mono hh (Eventually.of_forall fun n => by
    have h := bits_le_window_square n
    omega)

theorem half_powerBound : PowerBound half 0 :=
  powerBound_mono bits_powerBound (Eventually.of_forall fun n =>
    LightScales.microHalf_le_self (inputBits n))

theorem blocks_powerBound : PowerBound blocks 0 := by
  have hh : PowerBound (fun n => 20*inputBits n) 0 := by
    simpa only [zero_add] using (PowerBound.const 20).mul bits_powerBound
  exact powerBound_mono hh (Eventually.of_forall fun n =>
    LightScales.blockCount_le (inputBits n))

theorem local_width_powerBound : PowerBound localWidth 0 := by
  change PowerBound (fun n => 512*half n) 0
  simpa only [zero_add] using (PowerBound.const 512).mul half_powerBound

theorem width_powerBound : PowerBound width 0 := by
  change PowerBound (fun n => blocks n*localWidth n) 0
  simpa only [zero_add] using blocks_powerBound.mul local_width_powerBound

theorem overhead_powerBound : PowerBound overhead 0 := by
  have hw := width_powerBound.add_same (PowerBound.const 1)
  have hl := local_width_powerBound.add_same (PowerBound.const 1)
  have hj := blocks_powerBound.add_same (PowerBound.const 1)
  have hs : PowerBound (localSearch 257) 0 :=
    PowerBound.of_rate (localSearch_log_ratio_tendsto_zero 257)
  have ht1 : PowerBound (fun n => 100000*(width n+1)^5) 0 := by
    simpa only [mul_zero, zero_add] using (PowerBound.const 100000).mul (hw.pow 5)
  have ht2 : PowerBound (fun n => 5000*(localWidth n+1)^2*(localSearch 257 n+1)) 0 := by
    simpa only [mul_zero, zero_add] using
      ((PowerBound.const 5000).mul (hl.pow 2)).mul (hs.add_same (PowerBound.const 1))
  have ht3 : PowerBound (fun n => 1200*(blocks n+1)) 0 := by
    simpa only [zero_add] using (PowerBound.const 1200).mul hj
  have ht4 : PowerBound (fun n => 2000*(width n+1)) 0 := by
    simpa only [zero_add] using (PowerBound.const 2000).mul hw
  exact (((ht1.add_same ht2).add_same ht3).add_same ht4).add_same (PowerBound.const 1050)

theorem budget_powerBound : PowerBound budget (2-epsilon*boxSaving) := by
  change PowerBound (fun n => overhead n*boxCount n) (2-epsilon*boxSaving)
  simpa only [zero_add] using overhead_powerBound.mul boxes_powerBound

theorem budget_certificate : PowerBound budget certificateExponent :=
  budget_powerBound.mono_exponent (all_costs_le_certificate _ (by simp [costLedger]))

theorem budget_eventually_target :
    ∀ᶠ n : ℕ in atTop, (budget n : ℝ) ≤ (n : ℝ)^targetExponent := by
  have hh := budget_certificate (targetExponent-certificateExponent)
    (sub_pos.mpr certificate_lt_target)
  simpa only [add_sub_cancel] using hh

theorem budget_endStatementBigO : EndStatement.BigO budget (981/500 : Rat) := by
  apply BudgetTime.endStatementBigO_of_eventually_le_rpow (by norm_num)
  simpa [targetExponent] using budget_eventually_target

theorem shared_time_powerBound : PowerBound sharedTime (2-epsilon*boxSaving) :=
  powerBound_mono budget_powerBound (Eventually.of_forall shared_time_le)

end
end ThreeSum.SharedReportingCosts
end

section
/-! unit: Submission.ThreeSum.LightSwitchCosts (from Submission/Submission/ThreeSum/LightSwitchCosts.lean) -/

/-! # Uniform finite and exponent bounds for the actual switch controls -/

namespace ThreeSum.LightSwitchCosts

open Scales StageBounds ArithmeticStageBounds Filter
open scoped Topology

def timeBudget (n : ℕ) : ℕ := 100*(inputBits n+1)+50
def depthBudget (n : ℕ) : ℕ := 5200*inputBits n+90
def wordBudget (n : ℕ) : ℕ := (300*inputBits n+1001)^64
def allTimeBudget (n : ℕ) : ℕ :=
  depthBudget n+(20*inputBits n+1)*timeBudget n

theorem residual_le_bits (n j : ℕ) : Switch.residualSize n j ≤ inputBits n := by
  calc
    _ ≤ blockCount (inputBits n)*muZero n :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ inputBits n := LightScales.totalSize_le_self (inputBits n)

theorem time_le_budget (n j : ℕ) :
    LightSwitch.time (Switch.residualSize n j) ≤ timeBudget n := by
  have hh := residual_le_bits n j
  unfold LightSwitch.time timeBudget
  omega

theorem depth_time_le_budget (n : ℕ) :
    LightSwitchDepth.time (blockCount (inputBits n)) ≤ depthBudget n := by
  have hh := LightSwitchDepth.time_bound (blockCount (inputBits n))
  have hJ := LightScales.blockCount_le (inputBits n)
  unfold depthBudget
  omega

theorem word_le_budget (n j : ℕ) :
    LightSwitch.word (blockCount (inputBits n)) (Switch.residualSize n j) ≤ wordBudget n := by
  have hr := residual_le_bits n j
  have hJ := LightScales.blockCount_le (inputBits n)
  exact Nat.pow_le_pow_left (by omega) 64

theorem depth_word_le_budget (n : ℕ) :
    LightSwitchDepth.word (blockCount (inputBits n)) ≤ wordBudget n := by
  have hJ := LightScales.blockCount_le (inputBits n)
  have hbase : 300*inputBits n+1001 ≤ wordBudget n :=
    Nat.le_self_pow (by decide : (64 : ℕ) ≠ 0) _
  unfold LightSwitchDepth.word
  omega

theorem all_time_le_budget (n : ℕ) :
    LightSwitchDepth.time (blockCount (inputBits n))+
      (∑ j ∈ Finset.range (Switch.terminalDepth n+1), LightSwitch.time (Switch.residualSize n j)) ≤
        allTimeBudget n := by
  have ht : (∑ j ∈ Finset.range (Switch.terminalDepth n+1),
      LightSwitch.time (Switch.residualSize n j)) ≤
      (Switch.terminalDepth n+1)*timeBudget n := by
    calc
      _ ≤ ∑ _j ∈ Finset.range (Switch.terminalDepth n+1), timeBudget n :=
        Finset.sum_le_sum (fun j _ => time_le_budget n j)
      _ = _ := by simp
  have hJ := (SharedReportingCosts.terminal_le_blocks n).trans
    (LightScales.blockCount_le (inputBits n))
  have hm := Nat.mul_le_mul_right (timeBudget n) (Nat.add_le_add_right hJ 1)
  have hd := depth_time_le_budget n
  unfold allTimeBudget
  omega

noncomputable section

theorem time_powerBound : PowerBound timeBudget 0 := by
  have hh := ((PowerBound.const 100).mul
    (SharedReportingCosts.bits_powerBound.add_same (PowerBound.const 1)))
  have hh' : PowerBound (fun n => 100*(inputBits n+1)) 0 := by
    simpa only [zero_add] using hh
  exact hh'.add_same (PowerBound.const 50)

theorem depth_powerBound : PowerBound depthBudget 0 := by
  have hh : PowerBound (fun n => 5200*inputBits n) 0 := by
    simpa only [zero_add] using (PowerBound.const 5200).mul SharedReportingCosts.bits_powerBound
  exact hh.add_same (PowerBound.const 90)

theorem word_powerBound : PowerBound wordBudget 0 := by
  have hh : PowerBound (fun n => 300*inputBits n) 0 := by
    simpa only [zero_add] using (PowerBound.const 300).mul SharedReportingCosts.bits_powerBound
  change PowerBound (fun n => (300*inputBits n+1001)^64) 0
  simpa only [mul_zero] using (hh.add_same (PowerBound.const 1001)).pow 64

theorem all_time_powerBound : PowerBound allTimeBudget 0 := by
  have hj : PowerBound (fun n => 20*inputBits n) 0 := by
    simpa only [zero_add] using (PowerBound.const 20).mul SharedReportingCosts.bits_powerBound
  have hh : PowerBound (fun n => (20*inputBits n+1)*timeBudget n) 0 := by
    simpa only [zero_add] using (hj.add_same (PowerBound.const 1)).mul time_powerBound
  exact depth_powerBound.add_same hh

end
end ThreeSum.LightSwitchCosts
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankCosts (from Submission/Submission/ThreeSum/SharedReportingBankCosts.lean) -/

/-!
# Charge the executed shared catalog bank, including every surrounding loop

The exact sum of level costs is preserved. Actual switch evaluation,
downset sizing, address arithmetic, row iteration, and the one-time depth
and Pascal initializers add only a factor of exponent zero to the existing
shared-box ledger. The bank is indexed by occurrence and two bands alone.
-/

namespace ThreeSum.SharedReportingBankCosts

open Scales Parameters StageBounds ArithmeticStageBounds CostLedger Filter
open SharedReportingCosts
open scoped Topology

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def roundExtra (n : ℕ) : ℕ :=
  LightSwitchCosts.timeBudget n+1400*(width n+1)^2+2808
def roundOverhead (n : ℕ) : ℕ := SharedReportingCosts.overhead n+roundExtra n
def setup (n : ℕ) : ℕ :=
  LightSwitchCosts.depthBudget n+1500*(localWidth n+1)^2+3300
def overhead (n : ℕ) : ℕ := roundOverhead n+1600+setup n
def budget (n : ℕ) : ℕ := overhead n*(boxCount n+1)

theorem residual_eq (n k : ℕ) :
    SharedReportingBankLevels.residual (half n) (blocks n) k=Switch.residualSize n k := by
  unfold SharedReportingBankLevels.residual half blocks Switch.residualSize muZero microSize microHalf
  ring

theorem cut_eq (n k : ℕ) :
    SharedReportingBankLevels.boxCut (half n) (blocks n) k=
      Switch.residualSize n k-Switch.actualSwitch n k := by
  unfold SharedReportingBankLevels.boxCut SharedReportingBankLevels.switch
  rw [residual_eq]
  rfl

theorem levels_eq (n : ℕ) : SharedReportingBankHeader.levels (blocks n)=Switch.terminalDepth n+1 := rfl

theorem round_time_le {n k : ℕ} (hk : k ≤ blocks n) :
    LightSharedReportingLevels.roundTime (half n) (blocks n) k+8 ≤
      roundOverhead n*prefixBoxes n k := by
  have hV : (blocks n-k)*(512*half n) ≤ width n :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hdownset := (LightDownsetSize.time_bound ((blocks n-k)*(512*half n))).trans
    (Nat.mul_le_mul_left 1400 (Nat.pow_le_pow_left (Nat.add_le_add_right hV 1) 2))
  have hswitch := LightSwitchCosts.time_le_budget n k
  rw [← residual_eq] at hswitch
  have hcatalog := SharedReportingCosts.time_le_boxes hk
  have hextra : LightSwitch.time (SharedReportingBankLevels.residual (half n) (blocks n) k)+
      LightDownsetSize.time ((blocks n-k)*(512*half n))+2808 ≤ roundExtra n := by
    unfold roundExtra
    omega
  have hextraBoxes := Nat.le_mul_of_pos_right (roundExtra n) (prefixBoxes_pos n k)
  unfold LightSharedReportingLevels.roundTime LightSharedReportingCell.time LightSharedReportingEntry.time
  rw [cut_eq]
  change _ ≤ (SharedReportingCosts.overhead n+roundExtra n)*prefixBoxes n k
  change LightReportingCatalogIndex.time (half n) (blocks n) k
    (Switch.residualSize n k-Switch.actualSwitch n k) ≤
    SharedReportingCosts.overhead n*prefixBoxes n k at hcatalog
  rw [Nat.add_mul]
  omega

theorem all_prefix_pos (n : ℕ) : 0 < allPrefixBoxes n := by
  have h0 : 0 ∈ Finset.range (Switch.terminalDepth n+1) := by simp
  have hh := Finset.single_le_sum (f := fun k => prefixBoxes n k) (fun k _ => Nat.zero_le _) h0
  exact (prefixBoxes_pos n 0).trans_le hh

theorem pair_time_le (n : ℕ) :
    LightSharedReportingPair.time (half n) (blocks n) (SharedReportingBankHeader.levels (blocks n))+1000 ≤
      (roundOverhead n+1600)*allPrefixBoxes n := by
  have hsum : (∑ k ∈ Finset.range (Switch.terminalDepth n+1),
      (LightSharedReportingLevels.roundTime (half n) (blocks n) k+8)) ≤
      roundOverhead n*allPrefixBoxes n := by
    unfold allPrefixBoxes
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k hk => round_time_le
      ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans (terminal_le_blocks n)))
  have hconstant := Nat.le_mul_of_pos_right 1600 (all_prefix_pos n)
  unfold LightSharedReportingPair.time LightSharedReportingLevels.time
  rw [levels_eq,Nat.add_mul]
  omega

theorem total_le {NB NC n : ℕ} (hB : NB ≤ n) (hC : NC ≤ n) :
    SharedReportingBankRows.total (half n) (blocks n) NB NC (BandScales.bandSize n) ≤
      3*bandCount n^2*TrimScales.scheduleCount n := by
  have hb := SourceBandCosts.size_le_bandCount hB
  have hc := SourceBandCosts.size_le_bandCount hC
  unfold SharedReportingBankRows.total SharedReportingBankRows.pairs
  rw [show LightBlockSourceCatalog.count (half n) (blocks n)=TrimScales.scheduleCount n from
    BlockSourceCatalogCosts.count_eq_scheduleCount n]
  calc
    _ ≤ TrimScales.scheduleCount n*bandCount n*bandCount n :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hc
    _ = bandCount n^2*TrimScales.scheduleCount n := by ring
    _ ≤ 3*bandCount n^2*TrimScales.scheduleCount n := by nlinarith

theorem host_time_le {NB NC n : ℕ} (hB : NB ≤ n) (hC : NC ≤ n) :
    LightSharedReportingHost.time (half n) (blocks n) NB NC (BandScales.bandSize n) ≤ budget n := by
  have hproduct := Nat.mul_le_mul (total_le hB hC) (pair_time_le n)
  have hmain : SharedReportingBankRows.total (half n) (blocks n) NB NC (BandScales.bandSize n)*
      (LightSharedReportingPair.time (half n) (blocks n) (SharedReportingBankHeader.levels (blocks n))+1000) ≤
      (roundOverhead n+1600)*boxCount n := by
    convert hproduct using 1 <;> unfold boxCount <;> ring
  have hdepth := LightSwitchCosts.depth_time_le_budget n
  have hcounts := LightSharedReportingCounts.time_bound (half n)
  change LightSharedReportingCounts.time (half n) ≤ 1500*(localWidth n+1)^2 at hcounts
  change LightSwitchDepth.time (blocks n) ≤ LightSwitchCosts.depthBudget n at hdepth
  unfold LightSharedReportingHost.time LightSharedReportingBank.time
  unfold budget overhead setup
  nlinarith

noncomputable section

theorem round_extra_powerBound : PowerBound roundExtra 0 := by
  have hw := SharedReportingCosts.width_powerBound.add_same (PowerBound.const 1)
  have hpoly : PowerBound (fun n => 1400*(width n+1)^2) 0 := by
    simpa only [mul_zero,zero_add] using (PowerBound.const 1400).mul (hw.pow 2)
  exact (LightSwitchCosts.time_powerBound.add_same hpoly).add_same (PowerBound.const 2808)

theorem round_overhead_powerBound : PowerBound roundOverhead 0 :=
  SharedReportingCosts.overhead_powerBound.add_same round_extra_powerBound

theorem setup_powerBound : PowerBound setup 0 := by
  have hw := SharedReportingCosts.local_width_powerBound.add_same (PowerBound.const 1)
  have hpoly : PowerBound (fun n => 1500*(localWidth n+1)^2) 0 := by
    simpa only [mul_zero,zero_add] using (PowerBound.const 1500).mul (hw.pow 2)
  exact (LightSwitchCosts.depth_powerBound.add_same hpoly).add_same (PowerBound.const 3300)

theorem overhead_powerBound : PowerBound overhead 0 :=
  (round_overhead_powerBound.add_same (PowerBound.const 1600)).add_same setup_powerBound

theorem budget_powerBound : PowerBound budget (2-epsilon*boxSaving) := by
  have hconst : PowerBound (fun _ : ℕ => 1) (2-epsilon*boxSaving) :=
    (PowerBound.const 1).mono_exponent (by norm_num [epsilon,boxSaving])
  change PowerBound (fun n => overhead n*(boxCount n+1)) (2-epsilon*boxSaving)
  simpa only [zero_add] using overhead_powerBound.mul (boxes_powerBound.add_same hconst)

theorem budget_certificate : PowerBound budget certificateExponent :=
  budget_powerBound.mono_exponent (all_costs_le_certificate _ (by simp [costLedger]))

theorem budget_endStatementBigO : EndStatement.BigO budget (981/500 : Rat) := by
  have hh := budget_certificate (targetExponent-certificateExponent) (sub_pos.mpr certificate_lt_target)
  apply BudgetTime.endStatementBigO_of_eventually_le_rpow (by norm_num)
  simpa [targetExponent] using hh

end
end ThreeSum.SharedReportingBankCosts
end

section
/-! unit: Submission.ThreeSum.PolynomialResources (from Submission/Submission/ThreeSum/PolynomialResources.lean) -/

/-!
# From proved resource envelopes to the compiler's polynomial limits

An eventual power bound supplies a single polynomial valid at every input
size, by explicitly absorbing its finitely many exceptions. Multiplying
by a fixed power of the input magnitude then gives the exact two-parameter
`Light.PolyNeed` required by the verified compiler. These lemmas do not
supply resource envelopes for an algorithm; callers must prove those.
-/

namespace ThreeSum.PolynomialResources

open StageBounds Filter Real
open scoped Topology

noncomputable section

theorem natural_polynomial_of_powerBound {f : ℕ → ℕ} {a : ℝ} (hf : PowerBound f a) :
    ∃ C k : ℕ, ∀ n : ℕ, f n ≤ C*(n+1)^k := by
  let k : ℕ := ⌈a+1⌉₊
  have hk : a+1 ≤ (k : ℝ) := Nat.le_ceil _
  have he : ∀ᶠ n : ℕ in atTop, f n ≤ n^k := by
    filter_upwards [hf 1 (by norm_num),eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hh := hn.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hk)
    rw [Real.rpow_natCast] at hh
    exact_mod_cast hh
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  let C : ℕ := 1+∑ i ∈ Finset.range N, f i
  have hC : 1 ≤ C := by dsimp [C]; omega
  refine ⟨C,k,fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact ((hN n hn).trans (Nat.pow_le_pow_left (by omega) k)).trans
      (Nat.le_mul_of_pos_left _ hC)
  · have hh : f n ≤ ∑ i ∈ Finset.range N, f i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hsmall : f n ≤ C := by dsimp [C]; omega
    exact hsmall.trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))

theorem polyBound_of_powerBound {f : ℕ → ℕ} {a : ℝ} (hf : PowerBound f a) :
    ∃ s k : ℕ, ∀ n : ℕ, f n ≤ Light.polyBound s k [n] := by
  obtain ⟨C,k,h⟩ := natural_polynomial_of_powerBound hf
  exact ⟨Nat.size C,k,fun n => by
    simpa only [zero_add] using Light.le_polyBound_of_le_pow (s := 0) le_rfl (h n)⟩

theorem pair_polyBound_of_powerBound {f : ℕ → ℕ} {a : ℝ} (hf : PowerBound f a) (e : ℕ) :
    ∃ s k : ℕ, ∀ n U : ℕ, f n*(U+1)^e ≤ Light.polyBound s k [n,U] := by
  obtain ⟨s,k,h⟩ := polyBound_of_powerBound hf
  refine ⟨s,k+e,fun n U => ?_⟩
  have hn : (n+1)^k ≤ (n+1)^(k+e) := Nat.pow_le_pow_right (by omega) (by omega)
  have hU : (U+1)^e ≤ (U+1)^(k+e) := Nat.pow_le_pow_right (by omega) (by omega)
  have hf' : f n ≤ 2^s*(n+1)^k := by simpa only [Light.polyBound,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one] using h n
  calc
    _ ≤ (2^s*(n+1)^k)*(U+1)^e := Nat.mul_le_mul_right _ hf'
    _ ≤ (2^s*(n+1)^(k+e))*(U+1)^(k+e) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hU
    _ = Light.polyBound s (k+e) [n,U] := by simp [Light.polyBound,mul_pow,mul_assoc]

theorem polyNeed_of_envelope {need : ℕ → ℕ → Light.Need} {f : ℕ → ℕ} {a : ℝ}
    (hf : PowerBound f a) (e : ℕ)
    (hword : ∀ n U, (need n U).word ≤ f n*(U+1)^e)
    (hcells : ∀ n U, (need n U).cells ≤ f n*(U+1)^e)
    (hdepth : ∀ n U, (need n U).depth ≤ f n*(U+1)^e) : Light.PolyNeed need := by
  obtain ⟨s,k,h⟩ := pair_polyBound_of_powerBound hf e
  exact ⟨s,k,fun n U => ⟨(hword n U).trans (h n U),
    (hcells n U).trans (h n U),(hdepth n U).trans (h n U)⟩⟩

theorem polyNeed_of_separate_envelopes {need : ℕ → ℕ → Light.Need}
    {fw fc fd : ℕ → ℕ} {aw ac ad : ℝ}
    (hw : PowerBound fw aw) (hc : PowerBound fc ac) (hd : PowerBound fd ad)
    (ew ec ed : ℕ)
    (hword : ∀ n U, (need n U).word ≤ fw n*(U+1)^ew)
    (hcells : ∀ n U, (need n U).cells ≤ fc n*(U+1)^ec)
    (hdepth : ∀ n U, (need n U).depth ≤ fd n*(U+1)^ed) : Light.PolyNeed need := by
  obtain ⟨sw,kw,hwb⟩ := pair_polyBound_of_powerBound hw ew
  obtain ⟨sc,kc,hcb⟩ := pair_polyBound_of_powerBound hc ec
  obtain ⟨sd,kd,hdb⟩ := pair_polyBound_of_powerBound hd ed
  refine ⟨sw+sc+sd,kw+kc+kd,fun n U => ⟨?_,?_,?_⟩⟩
  · exact ((hword n U).trans (hwb n U)).trans (Light.polyBound_mono (by omega) (by omega) _)
  · exact ((hcells n U).trans (hcb n U)).trans (Light.polyBound_mono (by omega) (by omega) _)
  · exact ((hdepth n U).trans (hdb n U)).trans (Light.polyBound_mono (by omega) (by omega) _)

end
end ThreeSum.PolynomialResources
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankResourceBounds (from Submission/Submission/ThreeSum/SharedReportingBankResourceBounds.lean) -/

/-!
# Explicit finite resource envelopes for the executed shared reporting bank

The envelopes below include the entire header and metadata slab, every
compact payload and construction scratch region, all prefix/local counts,
packed keys, switch intermediates, and both independent source lengths.
They are derived from the actual finite host contract.
-/

namespace ThreeSum.SharedReportingBankResourceBounds

open Light SubsetAddress SharedReportingBankLayout SharedReportingBankLevels
open SharedReportingBankHeader SharedReportingBankRows

set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

def prefixCount (h J : ℕ) : ℕ := 2^(2*((J+1)*(512*h)))
def prefixStorage (h J : ℕ) : ℕ := (levels J+1)*(prefixCount h J+1)
def cellBound (h J : ℕ) : ℕ :=
  2^(512*h)+2*2^(2*(512*h))+2*prefixStorage h J+3*prefixCount h J+
    prefixCount h J*(width h J+1)*2^(width h J)+2^(width h J)+2*(512*h)+3+
    (width h J+1)^2+(width h J+1)
def extent (h J n : ℕ) : ℕ :=
  9+(512*h+1)^2+LightBlockSourceCatalog.count h J*n*n*
    (5*levels J+levels J*cellBound h J)
def depth (h J : ℕ) : ℕ := 512*h+levels J+2*width h J+30
def control (h J n : ℕ) : ℕ :=
  LightBlockSourceCatalog.count h J*n+LightBlockSourceCatalog.count h J+n+n+J+levels J+512
def stateWord (h J : ℕ) : ℕ := J+levels J+512+prefixStorage h J+prefixCount h J
def word (h J n g : ℕ) : ℕ :=
  control h J n+SourceBandBankLayout.span h J (2*h*J)+2^(512*h+1)+2^(2*(512*h))+
    LightSwitchDepth.word J+stateWord h J+LightRadixKeys.word (2^(512*h)) (2^(512*h)) J+
    (width h J+1)*2^(width h J+1)+
    LightReportingSortedCatalog.word (width h J) (2^(2*width h J))+
    2^(width h J)*((2^(width h J)*g)*(2^(width h J)*g))+
    (J+2*h*J+1001)^64

theorem downset_le_pow (W cut : ℕ) : downsetCap W cut ≤ 2^W := by
  have hn := enumerateDownset_nodup W cut
  have hsub : (enumerateDownset W cut).toFinset ⊆ Finset.range (2^W) := by
    intro m hm
    exact Finset.mem_range.mpr ((mem_enumerateDownset W cut m).mp (List.mem_toFinset.mp hm)).1
  have hc := Finset.card_le_card hsub
  simpa [List.toFinset_card_of_nodup hn,enumerateDownset_length] using hc

theorem levels_le (J : ℕ) : levels J ≤ J+1 := by
  have hh := level_le (show LightSwitchDepth.depth J ≤ LightSwitchDepth.depth J from le_rfl)
  unfold levels
  omega

theorem count_le {h J k : ℕ} (hk : k ≤ levels J) :
    LightReportingPrefixCatalog.count h k ≤ prefixCount h J :=
  ReportingHostPackedCatalog.prefix_count_le_pow (hk.trans (levels_le J))

theorem storage_le {h J k : ℕ} (hk : k ≤ levels J) : prefixSpan h k ≤ prefixStorage h J := by
  have hE : 1 ≤ localPairs h := by
    have hh := LightReportingPrefixCatalog.count_pos h 1
    exact Nat.succ_le_of_lt (by
      simpa only [LightReportingPrefixCatalog.count,pow_one,localPairs,localWidth] using hh)
  have hspace := LightRadixKeys.space_bound 0 (localPairs h) k hE
  have hcount := count_le (h := h) hk
  change (localPairs h)^k ≤ prefixCount h J at hcount
  have hspace' : prefixSpan h k ≤ (k+1)*((localPairs h)^k+1) := by
    simpa only [LightRadixKeys.space,Nat.zero_add,prefixSpan,LightReportingPrefixCatalog.count,localPairs,localWidth] using hspace
  exact hspace'.trans (Nat.mul_le_mul (Nat.add_le_add_right hk 1) (Nat.add_le_add_right hcount 1))

theorem local_pairs_le (h : ℕ) : localPairs h ≤ 2^(2*(512*h)) := by
  simpa only [LightReportingPrefixCatalog.count,pow_one,localPairs,localWidth,Nat.one_mul] using
    (ReportingHostPackedCatalog.prefix_count_le_pow (h := h) (J := 1) (k := 1) le_rfl)

theorem cell_le {h J k cut : ℕ} (hk : k < levels J) : cellSize h J k cut ≤ cellBound h J := by
  have hc := count_le (h := h) hk.le
  have hs := storage_le (h := h) hk.le
  have he := local_pairs_le h
  have hh : localChoose h ≤ 2^(512*h) := Nat.choose_le_two_pow _ _
  have hv : (J-k)*(512*h) ≤ width h J := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hcap : cap h J k cut ≤ 2^(width h J) :=
    (downset_le_pow _ _).trans (Nat.pow_le_pow_right (by decide) hv)
  have hbox := Nat.mul_le_mul hc
    (Nat.mul_le_mul (Nat.add_le_add_right hv 1) hcap)
  unfold cellSize SharedReportingBankLayout.finish work masks boxes pointers stageR stageL pairR pairL
    LightReportingSuffixCatalog.stride LightPascal.tableSize cellBound
  change _ ≤ _ at hbox
  simp only [Nat.zero_add]
  dsimp only [suffixWidth,cap,localWidth] at *
  nlinarith

theorem offset_le (h J : ℕ) : offset h J (levels J) ≤ levels J*cellBound h J := by
  have haux : ∀ k, k ≤ levels J → offset h J k ≤ k*cellBound h J := by
    intro k
    induction k with
    | zero => simp [offset,levelOffset]
    | succ k ih =>
      intro hk
      have hh := ih (by omega)
      have hc := cell_le (h := h) (cut := boxCut h J k) (show k < levels J by omega)
      change offset h J k+cellSize h J k (boxCut h J k) ≤ _
      nlinarith
  exact haux _ le_rfl

theorem total_le {NB NC n h J g : ℕ} (hB : NB ≤ n) (hC : NC ≤ n) :
    total h J NB NC g ≤ LightBlockSourceCatalog.count h J*n*n :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ ((BandPartition.size_le NB g).trans hB))
    ((BandPartition.size_le NC g).trans hC)

theorem space_le {free h J NB NC g n : ℕ} (hB : NB ≤ n) (hC : NC ≤ n) :
    LightSharedReportingHost.space free h J NB NC g ≤ free+extent h J n := by
  have hP := total_le (h := h) (J := J) (g := g) hB hC
  have ho := offset_le h J
  have hm := Nat.mul_le_mul_left (total h J NB NC g) ho
  have hp := Nat.mul_le_mul_right (5*levels J+levels J*cellBound h J) hP
  unfold LightSharedReportingHost.space
  apply max_le
  · unfold records LightPascal.tableSize extent
    omega
  · unfold SharedReportingBankHeader.finish rowBase payload records extent
    nlinarith

theorem index_word_mono {W a b : ℕ} (hab : a ≤ b) :
    LightReportingSortedCatalog.word W a ≤ LightReportingSortedCatalog.word W b := by
  have hm := Nat.mul_le_mul_left ((2^W)^2) (Nat.add_le_add_right hab 1)
  unfold LightReportingSortedCatalog.word LightReportingPackKeys.word
  omega

theorem resources {lim : Limits} {free h J NB NC g n d : ℕ}
    (hB : NB ≤ n) (hC : NC ≤ n)
    (hspace : free+extent h J n ≤ lim.space)
    (hword : (word h J n g : ℤ) ≤ lim.word)
    (hdepth : d+depth h J ≤ lim.depth) :
    LightSharedReportingHost.Resources lim free h J NB NC g d := by
  have budget (x : ℕ) (hx : x ≤ word h J n g) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hs := (space_le (free := free) (h := h) (J := J) (g := g) hB hC).trans hspace
  have hend : SharedReportingBankHeader.finish free h J NB NC g ≤ lim.space := (le_max_right _ _).trans hs
  have hNB := (BandPartition.size_le NB g).trans hB
  have hNC := (BandPartition.size_le NC g).trans hC
  have hmul := Nat.mul_le_mul_left (LightBlockSourceCatalog.count h J) hNB
  have hcount := count_le (h := h) (J := J) (k := levels J) le_rfl
  have hstorage := storage_le (h := h) (J := J) (k := levels J) le_rfl
  have hpowNonneg : (0 : ℤ) ≤ ((2^(512*h) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hpairPowNonneg : (0 : ℤ) ≤ ((2^(2*(512*h)) : ℕ) : ℤ) := Int.natCast_nonneg _
  refine ⟨hs,budget _ ?_,budget _ ?_,budget _ ?_,budget _ ?_,budget _ ?_,?_,?_⟩
  · unfold LightSharedReportingBank.controlWord word control
    omega
  · unfold word; omega
  · unfold word; omega
  · have he := local_pairs_le h
    unfold word
    omega
  · unfold word; omega
  · unfold depth at hdepth
    omega
  · intro q hq
    refine ⟨budget _ ?_,?_,budget _ ?_,?_,budget _ ?_,?_,?_,?_,?_,?_,?_⟩
    · unfold word stateWord
      omega
    · rw [rowBase_next]
      exact (rowBase_mono _ h J (levels J) (show q+1 ≤ total h J NB NC g from hq)).trans hend
    · unfold word; omega
    · intro k hk
      have hkJ : k ≤ J := level_le (show k ≤ LightSwitchDepth.depth J by unfold levels at hk; omega)
      apply budget
      have hh := LightRadixKeys.word_mono (p := 2^(512*h)) (U := 2^(512*h)) hkJ
      unfold word
      omega
    · unfold word width localWidth
      omega
    · intro k hk
      have hkJ : k ≤ J := level_le (show k ≤ LightSwitchDepth.depth J by unfold levels at hk; omega)
      have hc := index_word_mono (W := width h J) (ReportingHostPackedCatalog.prefix_count_le_pow (h := h) hkJ)
      apply budget
      change LightReportingSortedCatalog.word (width h J) (LightReportingPrefixCatalog.count h k) ≤ _
      change LightReportingSortedCatalog.word (width h J) (LightReportingPrefixCatalog.count h k) ≤
        LightReportingSortedCatalog.word (width h J) (2^(2*width h J)) at hc
      unfold word
      omega
    · intro k hk
      have hv : (J-k)*(512*h) ≤ width h J := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have hp := Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hv
      have hm := Nat.mul_le_mul hp (Nat.mul_le_mul (Nat.mul_le_mul_right g hp) (Nat.mul_le_mul_right g hp))
      apply budget
      unfold word
      omega
    · intro k hk
      have hr : SharedReportingBankLevels.residual h J k ≤ 2*h*J := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have ht := Nat.pow_le_pow_left (show J+SharedReportingBankLevels.residual h J k+1001 ≤ J+2*h*J+1001 by omega) 64
      apply budget
      change (J+SharedReportingBankLevels.residual h J k+1001)^64 ≤ _
      unfold word
      omega
    · unfold depth at hdepth
      omega
    · unfold depth width localWidth at hdepth
      omega
    · intro k hk
      have hkJ : k ≤ J := level_le (show k ≤ LightSwitchDepth.depth J by unfold levels at hk; omega)
      have hc := ReportingHostCatalogIndexCosts.sort_clog_le (ReportingHostPackedCatalog.prefix_count_le_pow (h := h) hkJ)
      unfold depth width localWidth at hdepth
      omega

end ThreeSum.SharedReportingBankResourceBounds
end

section
/-! unit: Submission.ThreeSum.LocalParameterBounds (from Submission/Submission/ThreeSum/LocalParameterBounds.lean) -/

/-!
# Local parameter construction fits the uniform subpolynomial budget

These bounds apply to the actual operational contracts, including the
primality scans and integer division. The deliberately loose envelope is
only used for a microblock whose half-size is a cube root of `log n`.
-/

namespace ThreeSum.LocalParameterBounds

open LocalCoverBounds

set_option maxHeartbeats 1000000

def base (h : ℕ) : ℕ := 2^(2048*(h+1))
def envelope (h : ℕ) : ℕ := 2^(2048*(h+1)+2)

theorem pow_pos (e : ℕ) : 1 ≤ (2 : ℕ)^e := Nat.pos_iff_ne_zero.mpr (pow_ne_zero _ (by decide))

theorem threshold_bound (h : ℕ) : localThreshold h ≤ 2^(514*h) := by
  calc
    localThreshold h ≤ 2^(512*h)*2^(2*h) :=
      Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
    _ = 2^(514*h) := by rw [← pow_add]; congr 1 <;> omega

theorem vertex_bound (h : ℕ) : vertexCount (512*h) h ≤ 2^(514*h) :=
  (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem root_bound (h : ℕ) : rootCeiling (localThreshold h) ≤ 2*2^(514*h) := by
  have hs := Nat.sqrt_le_self (localThreshold h-1)
  have ht := threshold_bound h
  have hp := pow_pos (514*h)
  unfold rootCeiling
  omega

theorem prime_bound (h : ℕ) : localPrime h ≤ 2^(514*h+2) := by
  have hp := (selectedPrime_spec (localThreshold h)).2.2
  have hr := root_bound h
  change localPrime h ≤ _ at hp
  rw [pow_add]
  norm_num
  omega

theorem width_bound (h : ℕ) : 512*h+1 ≤ 2^(h+10) := by
  have hh : h < 2^h := Nat.lt_two_pow_self
  have hp := pow_pos h
  rw [pow_add]
  norm_num
  omega

theorem count_time_bound (h : ℕ) : LightLocalCounts.time h ≤ 2^(2*h+31) := by
  calc
    LightLocalCounts.time h ≤ 1700*(512*h+1)^2 := LightLocalCounts.time_bound h
    _ ≤ 2^11*(2^(h+10))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (width_bound h) 2)
    _ = 2^(2*h+31) := by rw [← pow_mul,← pow_add]; congr 1 <;> omega

theorem selected_time_bound (h : ℕ) :
    LightSelectedPrime.time (localThreshold h) ≤ 2^(1542*h+19) := by
  have ht := threshold_bound h
  have hx := pow_pos (514*h)
  have ha : localThreshold h+2 ≤ 2^(514*h+2) := by
    rw [pow_add]
    norm_num
    omega
  calc
    _ ≤ 6000*(localThreshold h+2)^3 := LightSelectedPrime.time_bound _
    _ ≤ 2^13*(2^(514*h+2))^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left ha 3)
    _ = 2^(1542*h+19) := by rw [← pow_mul,← pow_add]; congr 1 <;> omega

theorem cap_time_bound (h : ℕ) :
    LightSmallDivide.time (LightLocalParameters.numerator h) (localPrime h) ≤ 2^(514*h+10) := by
  have hp := prime_bound h
  have hv := vertex_bound h
  have hx := pow_pos (514*h)
  rw [pow_add] at hp
  norm_num at hp
  have hn : LightLocalParameters.numerator h ≤ 24*2^(514*h) := by
    unfold LightLocalParameters.numerator
    omega
  have hq := Nat.div_le_self (LightLocalParameters.numerator h) (localPrime h)
  unfold LightSmallDivide.time
  rw [pow_add]
  norm_num
  omega

theorem time_bound (h : ℕ) : LightLocalParameters.time h ≤ envelope h := by
  have hc : LightLocalCounts.time h ≤ base h :=
    (count_time_bound h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : LightSelectedPrime.time (localThreshold h) ≤ base h :=
    (selected_time_bound h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : LightSmallDivide.time (LightLocalParameters.numerator h) (localPrime h) ≤ base h :=
    (cap_time_bound h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hk : 200 ≤ base h := (by decide : 200 ≤ 2^8).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have he : envelope h = 4*base h := by unfold envelope base; rw [pow_add]; norm_num; omega
  unfold LightLocalParameters.time
  rw [he]
  omega

theorem count_word_bound (h : ℕ) : LightLocalCounts.word h ≤ 2^(1024*h+11) := by
  have ha : (1024 : ℕ) ≤ 2^(1024*h+10) := by
    exact (by decide : 1024 ≤ 2^10).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : 4*(2^(512*h+1))^2 = 2^(1024*h+4) := by
    change 2^2*(2^(512*h+1))^2 = _
    rw [← pow_mul,← pow_add]
    congr 1 <;> omega
  have hc : 2^(1024*h+4) ≤ 2^(1024*h+10) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd : 2^(1024*h+11) = 2*2^(1024*h+10) := by
    rw [show 1024*h+11 = (1024*h+10)+1 by omega,pow_succ]
    omega
  unfold LightLocalCounts.word
  rw [hb,hd]
  omega

theorem selected_word_bound (h : ℕ) :
    LightSelectedPrime.word (localThreshold h) ≤ 2^(514*h+8) := by
  have ht := threshold_bound h
  have hx := pow_pos (514*h)
  unfold LightSelectedPrime.word
  rw [pow_add]
  norm_num
  omega

theorem cap_word_bound (h : ℕ) :
    20*(localPrime h+vertexCount (512*h) h+1) ≤ 2^(514*h+7) := by
  have hp := prime_bound h
  have hv := vertex_bound h
  have hx := pow_pos (514*h)
  rw [pow_add] at hp
  norm_num at hp
  rw [pow_add]
  norm_num
  omega

theorem word_bound (h : ℕ) : LightLocalParameters.word h ≤ envelope h := by
  have hc : LightLocalCounts.word h ≤ base h :=
    (count_word_bound h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : LightSelectedPrime.word (localThreshold h) ≤ base h :=
    (selected_word_bound h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : 20*(localPrime h+vertexCount (512*h) h+1) ≤ base h :=
    (cap_word_bound h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have he : envelope h = 4*base h := by unfold envelope base; rw [pow_add]; norm_num; omega
  unfold LightLocalParameters.word
  rw [he]
  omega

theorem space_bound (work h : ℕ) : LightLocalParameters.space work h ≤ work+envelope h := by
  have hw := width_bound h
  have hs : (512*h+1)^2 ≤ 2^(2*h+20) := by
    have hp := Nat.pow_le_pow_left hw 2
    simpa only [← pow_mul,show (h+10)*2 = 2*h+20 by omega] using hp
  have hw' : 512*h+1 ≤ 2^(2*h+20) := hw.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : LightLocalCounts.space work h ≤ work+base h := by
    have hsum : (512*h+1)^2+(512*h+1) ≤ 2^(2*h+21) := by
      have he : (2 : ℕ)^(2*h+21) = 2*2^(2*h+20) := by
        rw [show 2*h+21 = (2*h+20)+1 by omega,pow_succ]
        omega
      rw [he]
      omega
    have hb : 2^(2*h+21) ≤ base h := Nat.pow_le_pow_right (by decide) (by omega)
    unfold LightLocalCounts.space LightPascal.tableSize
    omega
  have hr := root_bound h
  have hx := pow_pos (514*h)
  have hl := Nat.log_le_self 2 (4*rootCeiling (localThreshold h)+1)
  have hp : LightSelectedPrime.space work (localThreshold h) ≤ work+base h := by
    have hp' : LightSelectedPrime.space work (localThreshold h) ≤ work+2^(514*h+5) := by
      unfold LightSelectedPrime.space LightPrimePool.space
      rw [pow_add]
      norm_num
      omega
    exact hp'.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) work)
  unfold LightLocalParameters.space
  exact (max_le hc hp).trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (by omega)) work)

theorem envelope_le_search {n : ℕ} (hh : 1 ≤ Scales.microHalf (Scales.inputBits n)) :
    envelope (Scales.microHalf (Scales.inputBits n)) ≤ Scales.localSearch 2000 n := by
  unfold envelope Scales.localSearch
  rw [Scales.muZero_eq_twice_half]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem time_le_search {n : ℕ} (hh : 1 ≤ Scales.microHalf (Scales.inputBits n)) :
    LightLocalParameters.time (Scales.microHalf (Scales.inputBits n)) ≤ Scales.localSearch 2000 n :=
  (time_bound _).trans (envelope_le_search hh)

theorem word_le_search {n : ℕ} (hh : 1 ≤ Scales.microHalf (Scales.inputBits n)) :
    LightLocalParameters.word (Scales.microHalf (Scales.inputBits n)) ≤ Scales.localSearch 2000 n :=
  (word_bound _).trans (envelope_le_search hh)

theorem space_le_search {n work : ℕ} (hh : 1 ≤ Scales.microHalf (Scales.inputBits n)) :
    LightLocalParameters.space work (Scales.microHalf (Scales.inputBits n)) ≤
      work+Scales.localSearch 2000 n :=
  (space_bound _ _).trans (Nat.add_le_add_left (envelope_le_search hh) work)

end ThreeSum.LocalParameterBounds
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverMagnitude (from Submission/Submission/ThreeSum/LightLocalCoverMagnitude.lean) -/

/-! # One uniform exponential bound for all finite local-cover dimensions -/

namespace ThreeSum.LightLocalCoverMagnitude

open LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverLayout

def magnitude (h : ℕ) : ℕ := 2^(600000*(h+1)^2)

structure Bounds (h B : ℕ) : Prop where
  positive : 1 ≤ B
  width : 512*h+1 ≤ B
  vertices : LightLocalCoverLayout.vertices h+1 ≤ B
  prime : localPrime h+1 ≤ B
  cap : localBucketCap h+1 ≤ B
  candidates : rows h+1 ≤ B
  rounds : scheduleSize h+1 ≤ B
  decodePower : (localPrime h)^(2*(512*h)+1)+1 ≤ B
  maskPower : 2^(512*h+1)+1 ≤ B

theorem succ_pow_bound {x e : ℕ} (hx : x ≤ 2^e) : x+1 ≤ 2^(e+1) := by
  have hp := Nat.two_pow_pos e
  rw [pow_succ]
  omega

theorem cap_bound (h : ℕ) : localBucketCap h ≤ 2^(514*h+6) := by
  have hp := LocalParameterBounds.prime_bound h
  have hv : LightLocalCoverLayout.vertices h ≤ 2^(514*h+2) :=
    (LocalParameterBounds.vertex_bound h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : localBucketCap h ≤ 5*localPrime h+4*LightLocalCoverLayout.vertices h := by
    unfold localBucketCap bucketCap
    exact (Nat.div_le_self _ _).trans (by
      change 4*(localPrime h+LightLocalCoverLayout.vertices h)+localPrime h-1 ≤ _
      omega)
  calc
    localBucketCap h ≤ 16*2^(514*h+2) := by omega
    _ = 2^(514*h+6) := by
      simp only [pow_add]
      norm_num <;> ring

theorem rounds_bound (h : ℕ) : scheduleSize h ≤ 2^(1029*h+16) := by
  have hp := LocalParameterBounds.prime_bound h
  have hp2 : localPrime h^2 ≤ 2^(2*(514*h+2)) := by
    calc
      _ ≤ (2^(514*h+2))^2 := Nat.pow_le_pow_left hp 2
      _ = _ := by rw [← pow_mul]; congr 1 <;> omega
  have hl : Nat.log2 (localPrime h^2) ≤ localPrime h^2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_le_self 2 _
  have hlog : Nat.log2 (localPrime h^2)+1 ≤ 2^(2*(514*h+2)+1) :=
    (Nat.add_le_add_right hl 1).trans (succ_pow_bound hp2)
  have hlin : 2*h+1 ≤ 2^(h+2) := by
    have hh := Nat.lt_two_pow_self (n := h)
    have hpow := Nat.two_pow_pos h
    rw [pow_add]
    norm_num
    omega
  calc
    scheduleSize h = 320*(2*h+1)*(Nat.log2 (localPrime h^2)+1) := rfl
    _ ≤ (2^9)*(2^(h+2))*(2^(2*(514*h+2)+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) hlin) hlog
    _ = 2^(1029*h+16) := by
      rw [← pow_add,← pow_add]
      congr 1
      omega

theorem bounds (h : ℕ) : Bounds h (magnitude h) := by
  have hs : 0 ≤ h*h := Nat.zero_le _
  have raise (e : ℕ) (he : e ≤ 600000*(h+1)^2) : 2^e ≤ magnitude h :=
    Nat.pow_le_pow_right (by decide) he
  have hp := LocalParameterBounds.prime_bound h
  have hN : rows h ≤ 2^((514*h+2)*(2*(512*h))) := by
    unfold rows
    calc
      _ ≤ (2^(514*h+2))^(2*(512*h)) := Nat.pow_le_pow_left hp _
      _ = _ := by rw [← pow_mul]
  have hP : (localPrime h)^(2*(512*h)+1) ≤ 2^((514*h+2)*(2*(512*h)+1)) := by
    calc
      _ ≤ (2^(514*h+2))^(2*(512*h)+1) := Nat.pow_le_pow_left hp _
      _ = _ := by rw [← pow_mul]
  refine ⟨by exact Nat.two_pow_pos _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (LocalParameterBounds.width_bound h).trans (raise _ (by nlinarith only [hs]))
  · have hv : LightLocalCoverLayout.vertices h ≤ 2^(512*h) := Nat.choose_le_two_pow _ _
    exact (succ_pow_bound hv).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound hp).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound (cap_bound h)).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound hN).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound (rounds_bound h)).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound hP).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound (le_rfl : 2^(512*h+1) ≤ 2^(512*h+1))).trans
      (raise _ (by nlinarith only [hs]))

end ThreeSum.LightLocalCoverMagnitude
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankResourceBoundsScales (from Submission/Submission/ThreeSum/SharedReportingBankResourceBoundsScales.lean) -/

/-! # Finite scale bounds for every shared-bank resource component -/

namespace ThreeSum.SharedReportingBankResourceBounds

open Scales Light SubsetAddress SharedReportingBankLayout SharedReportingBankHeader

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def half (n : ℕ) : ℕ := microHalf (inputBits n)
def blocks (n : ℕ) : ℕ := blockCount (inputBits n)
def magnitude (n : ℕ) : ℕ := 2^(2048*(inputBits n+1))
def polynomialPart (n : ℕ) : ℕ := 5000*(magnitude n+1)^5*(n+1)^2
def envelope (n : ℕ) : ℕ := polynomialPart n+(magnitude n)^64
def scaledWord (n : ℕ) : ℕ := word (half n) (blocks n) n (BandScales.bandSize n)
def scaledExtent (n : ℕ) : ℕ := extent (half n) (blocks n) n
def scaledDepth (n : ℕ) : ℕ := depth (half n) (blocks n)

structure Components (n : ℕ) : Prop where
  positive : 1 ≤ magnitude n
  localWidthBound : 512*half n+1 ≤ magnitude n
  blocksBound : blocks n+1 ≤ magnitude n
  levelsBound : levels (blocks n)+1 ≤ magnitude n
  widthBound : width (half n) (blocks n)+1 ≤ magnitude n
  prefixBound : prefixCount (half n) (blocks n) ≤ magnitude n
  localPower : 2^(512*half n+1) ≤ magnitude n
  pairsPower : 2^(2*(512*half n)) ≤ magnitude n
  widthPower : 2^(width (half n) (blocks n)+1) ≤ magnitude n
  indexPower : 2^(2*width (half n) (blocks n)) ≤ magnitude n
  occurrence : LightBlockSourceCatalog.count (half n) (blocks n) ≤ magnitude n
  prime : LocalCoverBounds.localPrime (half n) ≤ magnitude n
  primePower : LocalCoverBounds.localPrime (half n)^(blocks n)*LocalCoverBounds.localPrime (half n) ≤ magnitude n
  radixPower : (2^(512*half n)+1)^(blocks n) ≤ magnitude n
  switchBase : blocks n+2*half n*blocks n+1001 ≤ magnitude n
  depthWord : LightSwitchDepth.word (blocks n) ≤ magnitude n

theorem primitive_bounds (n : ℕ) :
    half n ≤ inputBits n ∧ blocks n ≤ 20*inputBits n ∧
    2*half n*blocks n ≤ inputBits n ∧
    width (half n) (blocks n) ≤ 256*inputBits n := by
  have hh := LightScales.microHalf_le_self (inputBits n)
  have hj := LightScales.blockCount_le (inputBits n)
  have ht := LightScales.totalSize_le_self (inputBits n)
  change blocks n*(2*half n) ≤ inputBits n at ht
  refine ⟨hh,hj,by nlinarith,?_⟩
  unfold width localWidth
  nlinarith

theorem linear_le_magnitude (n : ℕ) : 2048*(inputBits n+1) ≤ magnitude n := by
  have hh : inputBits n+1 ≤ 2^(inputBits n) := Nat.lt_two_pow_self
  calc
    _ ≤ 2048*2^(inputBits n) := Nat.mul_le_mul_left _ hh
    _ = 2^(inputBits n+11) := by rw [pow_add]; norm_num; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem components (n : ℕ) : Components n := by
  obtain ⟨hh,hJ,ht,hW⟩ := primitive_bounds n
  have hlin := linear_le_magnitude n
  have hk := levels_le (blocks n)
  have hprod : half n*blocks n ≤ inputBits n := by nlinarith
  have raise (e : ℕ) (he : e ≤ 2048*(inputBits n+1)) : 2^e ≤ magnitude n :=
    Nat.pow_le_pow_right (by decide) he
  refine ⟨by exact Nat.two_pow_pos _,by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,by omega,?_⟩
  · unfold prefixCount
    apply raise
    have he : 2*((blocks n+1)*(512*half n))=
        2*width (half n) (blocks n)+2*(512*half n) := by unfold width localWidth; ring
    rw [he]
    omega
  · exact raise _ (by omega)
  · exact raise _ (by omega)
  · exact raise _ (by omega)
  · exact raise _ (by omega)
  · have hs := LightLocalCoverMagnitude.rounds_bound (half n)
    calc
      _ ≤ (2^(1029*half n+16))^(blocks n) := Nat.pow_le_pow_left hs _
      _ = 2^((1029*half n+16)*blocks n) := by rw [pow_mul]
      _ ≤ _ := raise _ (by nlinarith)
  · exact (LocalParameterBounds.prime_bound (half n)).trans (raise _ (by omega))
  · rw [← pow_succ]
    calc
      _ ≤ (2^(514*half n+2))^(blocks n+1) := Nat.pow_le_pow_left (LocalParameterBounds.prime_bound (half n)) _
      _ = 2^((514*half n+2)*(blocks n+1)) := by rw [pow_mul]
      _ ≤ _ := raise _ (by nlinarith)
  · calc
      _ ≤ (2^(512*half n+1))^(blocks n) :=
        Nat.pow_le_pow_left (LightLocalCoverMagnitude.succ_pow_bound le_rfl) _
      _ = 2^((512*half n+1)*blocks n) := by rw [pow_mul]
      _ ≤ _ := raise _ (by
        have he : (512*half n+1)*blocks n=width (half n) (blocks n)+blocks n := by unfold width localWidth; ring
        rw [he]
        omega)
  · unfold LightSwitchDepth.word
    omega

theorem band_le_magnitude (n : ℕ) : BandScales.bandSize n ≤ magnitude n := by
  have hB := SourceBandCosts.bandSize_le_fullOutputs n
  have hfull : TrimScales.fullOutputs n ≤ 2^(width (half n) (blocks n)) := by
    rw [show width (half n) (blocks n)=256*mu n from BlockSourceSharing.width_eq n]
    exact Nat.choose_le_two_pow _ _
  exact (hB.trans hfull).trans ((Nat.pow_le_pow_right (by decide) (by omega : width (half n) (blocks n) ≤
    width (half n) (blocks n)+1)).trans (components n).widthPower)

theorem prefix_storage_le_magnitude (n : ℕ) :
    prefixStorage (half n) (blocks n) ≤ (magnitude n+1)^2 := by
  have H := components n
  have hmul := Nat.mul_le_mul (H.levelsBound.trans (Nat.le_succ _)) (Nat.add_le_add_right H.prefixBound 1)
  simpa only [prefixStorage,pow_two] using hmul

theorem source_span_le_magnitude (n : ℕ) :
    SourceBandBankLayout.span (half n) (blocks n) (2*half n*blocks n) ≤ 100*(magnitude n+1)^3 := by
  have H := components n
  have hW := H.widthBound
  have hL := H.localWidthBound
  have hJ := H.blocksBound
  have hS := H.occurrence
  have hP := H.prime
  have hPP := H.primePower
  have hM := H.positive
  have hpower : 2^(width (half n) (blocks n)) ≤ magnitude n :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans H.widthPower
  have hcap := (downset_le_pow (width (half n) (blocks n)) (2*half n*blocks n)).trans hpower
  have hlogP : Nat.log 2 ((512*half n)*LocalCoverBounds.localPrime (half n)+1) ≤ (magnitude n+1)^2 := by
    have hm := Nat.mul_le_mul (show 512*half n ≤ magnitude n by omega) hP
    exact (Nat.log_le_self _ _).trans (by nlinarith)
  have hlogE : Nat.log 2 (LightBlockSourceBuild.endpointBound (half n) (blocks n)+1) ≤ (magnitude n+1)^2 := by
    have hm := Nat.mul_le_mul (show width (half n) (blocks n) ≤ magnitude n by omega) hPP
    unfold LightBlockSourceBuild.endpointBound
    change Nat.log 2 (width (half n) (blocks n)*
      (LocalCoverBounds.localPrime (half n)^(blocks n)*LocalCoverBounds.localPrime (half n))+1) ≤ _
    exact (Nat.log_le_self _ _).trans (by nlinarith)
  have hscratch := SourceBandBanksCosts.overhead_bound (half n) (blocks n)
  change LightBlockSourceRetainedHost.space 0 (half n) (blocks n) ≤
    blocks n+2*width (half n) (blocks n)+(width (half n) (blocks n)+1)^2+
    Nat.log 2 ((512*half n)*LocalCoverBounds.localPrime (half n)+1)+
    Nat.log 2 (LightBlockSourceBuild.endpointBound (half n) (blocks n)+1)+20 at hscratch
  have hquad := Nat.pow_le_pow_left hW 2
  have hwork : LightBlockSourceRetainedHost.space 0 (half n) (blocks n) ≤ 30*(magnitude n+1)^2 := by
    nlinarith
  have hstride : LightBlockSourceBatchLayout.stride (width (half n) (blocks n)) (2*half n*blocks n)+2 ≤
      12*(magnitude n+1)^2 := by
    have hfamily := Nat.mul_le_mul hW hcap
    unfold LightBlockSourceBatchLayout.stride LightBlockSourceBatchLayout.family
    nlinarith
  have hprod := Nat.mul_le_mul hS hstride
  rw [SourceBandBanksCosts.span_eq]
  change LightBlockSourceCatalog.count (half n) (blocks n)*
    (LightBlockSourceBatchLayout.stride (width (half n) (blocks n)) (2*half n*blocks n)+2)+
    downsetCap (width (half n) (blocks n)) (2*half n*blocks n)+width (half n) (blocks n)+2+
    LightBlockSourceRetainedHost.space 0 (half n) (blocks n) ≤ _
  nlinarith

theorem cell_le_magnitude (n : ℕ) : cellBound (half n) (blocks n) ≤ 20*(magnitude n+1)^3 := by
  have H := components n
  have hM := H.positive
  have hL := H.localWidthBound
  have hW := H.widthBound
  have hN := H.prefixBound
  have hE := H.pairsPower
  have hS := prefix_storage_le_magnitude n
  have hlocal : 2^(512*half n) ≤ magnitude n :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans H.localPower
  have hpower : 2^(width (half n) (blocks n)) ≤ magnitude n :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans H.widthPower
  have hquad := Nat.pow_le_pow_left hW 2
  have hbox := Nat.mul_le_mul (Nat.mul_le_mul hN hW) hpower
  unfold cellBound
  nlinarith

theorem scaled_extent_le (n : ℕ) : scaledExtent n ≤ polynomialPart n := by
  have H := components n
  have hK : levels (blocks n) ≤ magnitude n+1 := by have hh := H.levelsBound; omega
  have hc := cell_le_magnitude n
  have hp4 : magnitude n+1 ≤ (magnitude n+1)^4 := Nat.le_self_pow (by decide) _
  have hlevels := Nat.mul_le_mul hK hc
  have hterm : 5*levels (blocks n)+levels (blocks n)*cellBound (half n) (blocks n) ≤
      25*(magnitude n+1)^4 := by nlinarith
  have hrows := Nat.mul_le_mul (H.occurrence.trans (Nat.le_succ _))
    (show n*n ≤ (n+1)^2 by nlinarith)
  have hprod : LightBlockSourceCatalog.count (half n) (blocks n)*n*n*
      (5*levels (blocks n)+levels (blocks n)*cellBound (half n) (blocks n)) ≤
      25*(magnitude n+1)^5*(n+1)^2 := by
    have hh := Nat.mul_le_mul hrows hterm
    nlinarith only [hh]
  have hquad : (512*half n+1)^2 ≤ (magnitude n+1)^5 := by
    simpa only [Nat.succ_eq_add_one] using
      (Nat.pow_le_pow_left (H.localWidthBound.trans (Nat.le_succ _)) 2).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 5))
  have hp : 1 ≤ (magnitude n+1)^5 := Nat.one_le_pow _ _ (by omega)
  have hinit : 9+(512*half n+1)^2 ≤ 10*(magnitude n+1)^5 := by omega
  have hn : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hinit' := hinit.trans (Nat.le_mul_of_pos_right _ hn)
  unfold scaledExtent extent polynomialPart
  calc
    _ ≤ 10*(magnitude n+1)^5*(n+1)^2+25*(magnitude n+1)^5*(n+1)^2 :=
      Nat.add_le_add hinit' hprod
    _ = 35*(magnitude n+1)^5*(n+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 35 ≤ 5000))

theorem scaled_depth_le (n : ℕ) : scaledDepth n ≤ polynomialPart n := by
  have H := components n
  have hM := H.positive
  have hL := H.localWidthBound
  have hW := H.widthBound
  have hK := H.levelsBound
  have hp : magnitude n+1 ≤ (magnitude n+1)^5 := Nat.le_self_pow (by decide) _
  have hn : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hm := Nat.le_mul_of_pos_right (5000*(magnitude n+1)^5) hn
  unfold scaledDepth depth polynomialPart
  nlinarith

theorem scaled_word_le (n : ℕ) : scaledWord n ≤ envelope n := by
  have H := components n
  have hM := H.positive
  have hL := H.localWidthBound
  have hW := H.widthBound
  have hJ := H.blocksBound
  have hK := H.levelsBound
  have hN := H.prefixBound
  have hC := H.occurrence
  have hP := H.localPower
  have hE := H.pairsPower
  have hWP := H.widthPower
  have hIP := H.indexPower
  have hD := H.depthWord
  have hG := band_le_magnitude n
  have hS := prefix_storage_le_magnitude n
  have hspan := source_span_le_magnitude n
  have hpower : 2^(width (half n) (blocks n)) ≤ magnitude n :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans hWP
  have hlocal : 2^(512*half n) ≤ magnitude n :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans hP
  have hv := Nat.mul_le_mul hlocal H.radixPower
  have hkeyMul := Nat.mul_le_mul hlocal hv
  have hkeys : LightRadixKeys.word (2^(512*half n)) (2^(512*half n)) (blocks n) ≤
      (magnitude n)^3+2*magnitude n+1 := by
    unfold LightRadixKeys.word LightRadixRows.word
    nlinarith
  have hindexMul := Nat.mul_le_mul (Nat.pow_le_pow_left hpower 2) (Nat.add_le_add_right hIP 1)
  have hindex : LightReportingSortedCatalog.word (width (half n) (blocks n))
      (2^(2*width (half n) (blocks n))) ≤ (magnitude n)^2*(magnitude n+1)+3*magnitude n+2 := by
    unfold LightReportingSortedCatalog.word LightReportingPackKeys.word
    omega
  have hwidth := Nat.mul_le_mul hW hWP
  have hv1 := Nat.mul_le_mul hpower hG
  have hv2 := Nat.mul_le_mul hv1 hv1
  have hv3 := Nat.mul_le_mul hpower hv2
  have hcontrol := Nat.mul_le_mul_right n hC
  have hswitch := Nat.pow_le_pow_left H.switchBase 64
  let R := (magnitude n+1)^5*(n+1)^2
  have hn : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hp : 1 ≤ (magnitude n+1)^5 := Nat.one_le_pow _ _ (by omega)
  have dominates {e : ℕ} (he : e ≤ 5) : (magnitude n+1)^e ≤ R :=
    (Nat.pow_le_pow_right (by omega) he).trans (Nat.le_mul_of_pos_right _ hn)
  have smaller {e : ℕ} (he : e ≤ 5) : (magnitude n)^e ≤ R :=
    (Nat.pow_le_pow_left (Nat.le_succ _) e).trans (dominates he)
  have oneR : 1 ≤ R := by simpa only [pow_zero] using dominates (e := 0) (by decide)
  have magR : magnitude n ≤ R := by simpa only [pow_one] using smaller (e := 1) (by decide)
  have nquad : n ≤ (n+1)^2 := by nlinarith only [Nat.zero_le n]
  have nR : n ≤ R := nquad.trans (Nat.le_mul_of_pos_left _ hp)
  have mnR : magnitude n*n ≤ R := Nat.mul_le_mul
    ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)) nquad
  have controlR := hcontrol.trans mnR
  have storageR := hS.trans (dominates (e := 2) (by decide))
  have spanR := hspan.trans (Nat.mul_le_mul_left 100 (dominates (e := 3) (by decide)))
  have cubeR := smaller (e := 3) (by decide)
  have keysR : LightRadixKeys.word (2^(512*half n)) (2^(512*half n)) (blocks n) ≤ 4*R := by omega
  have indexProductR : (magnitude n)^2*(magnitude n+1) ≤ R := by
    calc
      _ ≤ (magnitude n+1)^2*(magnitude n+1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) 2)
      _ = (magnitude n+1)^3 := by ring
      _ ≤ R := dominates (by decide)
  have indexR : LightReportingSortedCatalog.word (width (half n) (blocks n))
      (2^(2*width (half n) (blocks n))) ≤ 6*R := by omega
  have widthR : (width (half n) (blocks n)+1)*2^(width (half n) (blocks n)+1) ≤ R := by
    exact hwidth.trans (by simpa only [pow_two] using smaller (e := 2) (by decide))
  have valuesR : 2^(width (half n) (blocks n))*
      ((2^(width (half n) (blocks n))*BandScales.bandSize n)*
       (2^(width (half n) (blocks n))*BandScales.bandSize n)) ≤ R := by
    exact hv3.trans (by simpa only [show magnitude n*((magnitude n*magnitude n)*(magnitude n*magnitude n))=
      (magnitude n)^5 by ring] using smaller (e := 5) (by decide))
  unfold scaledWord word envelope
  apply Nat.add_le_add _ hswitch
  rw [show polynomialPart n=5000*R by dsimp [R,polynomialPart]; ring]
  unfold control stateWord
  omega

end ThreeSum.SharedReportingBankResourceBounds
end

section
/-! unit: Submission.ThreeSum.SharedReportingBankResourceBoundsPolynomial (from Submission/Submission/ThreeSum/SharedReportingBankResourceBoundsPolynomial.lean) -/

/-!
# Polynomial limits for the actual shared reporting host

The finite word, cell, and depth formulas are bounded at every input size.
The resulting `Need` includes the complete executed host, while its time
bound remains the exact shared-box budget proved separately.
-/

namespace ThreeSum.SharedReportingBankResourceBounds

open Scales StageBounds Filter Light
open scoped Topology

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

noncomputable section

theorem bits_power_powerBound : PowerBound (fun n => 2^(inputBits n)) 1 := by
  apply ArithmeticStageBounds.powerBound_mono ArithmeticStageBounds.identity_powerBound
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  simpa only [inputBits,Nat.log2_eq_log_two] using
    Nat.pow_log_le_self 2 (by omega : n ≠ 0)

theorem magnitude_powerBound : PowerBound magnitude 2048 := by
  have hh := (PowerBound.const (2^2048)).mul (bits_power_powerBound.pow 2048)
  have he : magnitude = fun n => 2^2048*(2^(inputBits n))^2048 := by
    funext n
    unfold magnitude
    rw [show 2048*(inputBits n+1)=2048+inputBits n*2048 by omega,pow_add,pow_mul]
  rw [he]
  simpa only [Nat.cast_ofNat,mul_one,zero_add] using hh

theorem polynomial_part_powerBound : PowerBound polynomialPart 10242 := by
  have hm := magnitude_powerBound.add_same
    ((PowerBound.const 1).mono_exponent (by norm_num : (0 : ℝ) ≤ 2048))
  have hn := ArithmeticStageBounds.identity_powerBound.add_same
    ((PowerBound.const 1).mono_exponent (by norm_num : (0 : ℝ) ≤ 1))
  have hh := ((PowerBound.const 5000).mul (hm.pow 5)).mul (hn.pow 2)
  convert hh using 1 <;> (first | rfl | norm_num [polynomialPart])

theorem envelope_powerBound : PowerBound envelope 131072 := by
  have hp := polynomial_part_powerBound.mono_exponent
    (by norm_num : (10242 : ℝ) ≤ 131072)
  have hm : PowerBound (fun n => (magnitude n)^64) 131072 := by
    convert magnitude_powerBound.pow 64 using 1 <;> norm_num
  exact hp.add_same hm

theorem scaled_extent_le_envelope (n : ℕ) : scaledExtent n ≤ envelope n :=
  (scaled_extent_le n).trans (Nat.le_add_right _ _)

theorem scaled_depth_le_envelope (n : ℕ) : scaledDepth n ≤ envelope n :=
  (scaled_depth_le n).trans (Nat.le_add_right _ _)

theorem resource_polynomials : ∃ s k : ℕ, ∀ n : ℕ,
    scaledWord n ≤ Light.polyBound s k [n] ∧
    scaledExtent n ≤ Light.polyBound s k [n] ∧
    scaledDepth n ≤ Light.polyBound s k [n] := by
  obtain ⟨s,k,h⟩ := PolynomialResources.polyBound_of_powerBound envelope_powerBound
  exact ⟨s,k,fun n => ⟨(scaled_word_le n).trans (h n),
    (scaled_extent_le_envelope n).trans (h n),
    (scaled_depth_le_envelope n).trans (h n)⟩⟩

def need (n _U : ℕ) : Light.Need := ⟨scaledWord n,scaledExtent n,scaledDepth n⟩

theorem poly_need : Light.PolyNeed need := by
  apply PolynomialResources.polyNeed_of_envelope envelope_powerBound 0
  · intro n U; simpa only [need,pow_zero,mul_one] using scaled_word_le n
  · intro n U; simpa only [need,pow_zero,mul_one] using scaled_extent_le_envelope n
  · intro n U; simpa only [need,pow_zero,mul_one] using scaled_depth_le_envelope n

theorem resources_of_ok {lim : Light.Limits} {n U free NB NC d : ℕ}
    (hB : NB ≤ n) (hC : NC ≤ n) (hok : (need n U).Ok lim free d) :
    LightSharedReportingHost.Resources lim free (half n) (blocks n)
      NB NC (BandScales.bandSize n) d :=
  resources hB hC hok.cells hok.word hok.depth

end
end ThreeSum.SharedReportingBankResourceBounds
end


