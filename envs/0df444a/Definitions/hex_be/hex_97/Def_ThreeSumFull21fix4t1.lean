-- Prove2me | Definitions.hex_be.hex_97.Def_ThreeSumFull21fix4t1
-- name    : ThreeSumFull21fix4t1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:08:01.173778+00:00
-- url     : https://prove2.me/theorems/be975f8b-e754-5ae3-9399-734da60ceee3
-- title:
--   ThreeSumFull21fix4t1
-- statement:
--   ThreeSumFull21fix4t1 is the first chunk of the cont24 repair of the three-sum development, importing the published Def_ThreeSumFull20fix4ss module. It contains the LightColorParameters, LightColorParametersCosts, and LightBandRawAResourcesScales units, splitting the former monolith at section boundaries for server-feasible verification.

import Definitions.hex_19.hex_9c.Def_ThreeSumFull20fix4ss
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightColorParameters (from Submission/Submission/ThreeSum/LightColorParameters.lean) -/

/-!
# Execute one coloring-parameter slot

Five exact scalar divisions recover the two binary coordinates and four
ternary colors. Only six output cells are written, so the outer color loop
can reuse this record. The complete family has only polynomially many slots
in the binary index width.
-/

namespace ThreeSum.LightColorParameters

open Light ColorParameters

set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

def body (pDivide : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDivide [v 1,k 3] 3 ) (Stmt.seq (
  .call pDivide [v 3,k 3] 4 ) (Stmt.seq (
  .call pDivide [v 4,k 3] 5 ) (Stmt.seq (
  .call pDivide [v 5,k 3] 6 ) (Stmt.seq (
  .call pDivide [v 6,v 0] 7 ) (Stmt.seq (
  .set 8 ((Expr.op Op.sub (v 6 ) ( (Expr.op Op.mul (v 7 ) ( v 0))))) ) (Stmt.seq (
  .set 9 ((Expr.op Op.sub (v 5 ) ( (Expr.op Op.mul (v 6 ) ( k 3))))) ) (Stmt.seq (
  .set 10 ((Expr.op Op.sub (v 4 ) ( (Expr.op Op.mul (v 5 ) ( k 3))))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.sub (v 3 ) ( (Expr.op Op.mul (v 4 ) ( k 3))))) ) (Stmt.seq (
  .set 12 ((Expr.op Op.sub (v 1 ) ( (Expr.op Op.mul (v 3 ) ( k 3))))) ) (Stmt.seq (
  .store (v 2) (v 7) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 2 ) ( k 1))) (v 8) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 2 ) ( k 2))) (v 9) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 2 ) ( k 3))) (v 10) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 2 ) ( k 4))) (v 11) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 2 ) ( k 5))) (v 12) ) (
  .set 0 (v 2)
)))))))))))))))))

def time (t : ℕ) : ℕ := 100*t+2000

theorem remainder (a b : ℕ) :
    (a : ℤ)-((a/b : ℕ) : ℤ)*(b : ℤ)=((a%b : ℕ) : ℤ) := by
  have hh : (a/b)*b+a%b=a := by simpa only [Nat.mul_comm] using Nat.div_add_mod a b
  have hz : ((a/b : ℕ) : ℤ)*(b : ℤ)+((a%b : ℕ) : ℤ)=(a : ℤ) := by exact_mod_cast hh
  omega

variable {lim : Limits} {P : Program} {d W t free : ℕ} {μ : ℕ → ℤ}

theorem meets {pMain pDivide : ℕ} (hp : P[pMain]?=some (body pDivide))
    (hdiv : P[pDivide]?=some LightSmallDivide.body)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : free+6 ≤ lim.space)
    (hword : ((t+W+10 : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P pMain d [W,t,free] μ (time t)
      (fun result ν => result=(free : ℤ) ∧ Seg ν free (data W t) ∧ SameOutside μ ν free 6) := by
  have hq3 : t/3 ≤ t := Nat.div_le_self _ _
  have hq9 : t/9 ≤ t := Nat.div_le_self _ _
  have hq27 : t/27 ≤ t := Nat.div_le_self _ _
  have hq81 : t/81 ≤ t := Nat.div_le_self _ _
  have hiLe : t/81/W ≤ t := (Nat.div_le_self _ _).trans hq81
  have call (a b : ℕ) (ha : a ≤ t) (hb : b ≤ W+3) :
      Meets lim P pDivide (d+1) [a,b] μ (20*t+40)
        (fun result ν => result=((a/b : ℕ) : ℤ) ∧ ν=μ) :=
    (LightSmallDivide.meets hdiv μ ((Int.ofNat_le.mpr (by omega)).trans hword)).mono_time
      ((LightSmallDivide.time_bound a b).trans (by omega))
  have prodFit (a b : ℕ) (ha : a ≤ t) :
      ((a/b : ℕ) : ℤ)*(b : ℤ) ≤ lim.word := by
    have hh := (Nat.div_mul_le_self a b).trans ha
    have hh' : ((a/b : ℕ) : ℤ)*(b : ℤ) ≤ (t : ℤ) := by exact_mod_cast hh
    omega
  have hprodW := prodFit (t/81) W hq81
  have hprod3 := prodFit t 3 le_rfl
  have hprod9 := prodFit (t/3) 3 hq3
  have hprod27 := prodFit (t/9) 3 hq9
  have hprod81 := prodFit (t/27) 3 hq27
  have hremW := remainder (t/81) W
  have hrem3 := remainder t 3
  have hrem9 := remainder (t/3) 3
  have hrem27 := remainder (t/9) 3
  have hrem81 := remainder (t/27) 3
  norm_num only [Nat.div_div_eq_div_mul] at hprod9 hprod27 hprod81 hrem9 hrem27 hrem81
  have hnW : (0 : ℤ) ≤ ((t/81/W : ℕ) : ℤ)*(W : ℤ) := by positivity
  have hn3 : (0 : ℤ) ≤ ((t/3 : ℕ) : ℤ)*3 := by positivity
  have hn9 : (0 : ℤ) ≤ ((t/9 : ℕ) : ℤ)*3 := by positivity
  have hn27 : (0 : ℤ) ≤ ((t/27 : ℕ) : ℤ)*3 := by positivity
  have hn81 : (0 : ℤ) ≤ ((t/81 : ℕ) : ℤ)*3 := by positivity
  have hprodWI : (t : ℤ)/81/(W : ℤ)*(W : ℤ) ≤ lim.word := by
    simpa only [Int.natCast_ediv,Nat.cast_ofNat] using hprodW
  have hnWI : (0 : ℤ) ≤ (t : ℤ)/81/(W : ℤ)*(W : ℤ) := by
    exact mul_nonneg (Int.ediv_nonneg
      (Int.ediv_nonneg (Int.natCast_nonneg _) (by decide)) (Int.natCast_nonneg _))
      (Int.natCast_nonneg _)
  have hremWI : (t : ℤ)/81-(t : ℤ)/81/(W : ℤ)*(W : ℤ)=(t : ℤ)/81%(W : ℤ) := by
    simpa only [Int.natCast_ediv,Int.natCast_emod,Nat.cast_ofNat] using hremW
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((call t 3 le_rfl (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (call t 3 le_rfl (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro q3 μ₁ ⟨hq3',hμ₁⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((call (t/3) 3 hq3 (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (call (t/3) 3 hq3 (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq3', ]; first | omega | (ring_nf; omega)) | omega | (simp [hq3'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hq3'] <;> omega)
      on_goal -1 => (rintro q9 μ₂ ⟨hq9',hμ₂⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  norm_num only [Nat.div_div_eq_div_mul] at hq9'
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((call (t/9) 3 hq9 (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (call (t/9) 3 hq9 (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq9', ]; first | omega | (ring_nf; omega)) | omega | (simp [hq9'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hq9'] <;> omega)
      on_goal -1 => (rintro q27 μ₃ ⟨hq27',hμ₃⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  norm_num only [Nat.div_div_eq_div_mul] at hq27'
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((call (t/27) 3 hq27 (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (call (t/27) 3 hq27 (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq27', ]; first | omega | (ring_nf; omega)) | omega | (simp [hq27'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hq27'] <;> omega)
      on_goal -1 => (rintro q81 μ₄ ⟨hq81',hμ₄⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₄
  norm_num only [Nat.div_div_eq_div_mul] at hq81'
  have hq81ZI : q81=(t : ℤ)/81 := by simpa only [Int.natCast_ediv,Nat.cast_ofNat] using hq81'
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((call (t/81) W hq81 (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (call (t/81) W hq81 (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq81', ]; first | omega | (ring_nf; omega)) | omega | (simp [hq81'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hq81'] <;> omega)
      on_goal -1 => (rintro i μ₅ ⟨hi,hμ₅⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₅
  have hiZI : i=(t : ℤ)/81/(W : ℤ) := by
    simpa only [Int.natCast_ediv,Nat.cast_ofNat] using hi
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (t/81%W : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq81', hi, hremW, hremWI, hq81ZI, hiZI, ]; first | omega | (ring_nf; omega)) | omega | (simp [hq81', hi, hremW, hremWI, hq81ZI, hiZI] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hq81', hi, hremW, hremWI, hq81ZI, hiZI] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (t/27%3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq27', hq81', hrem81, ]; first | omega | (ring_nf; omega)) | omega | (simp [hq27', hq81', hrem81] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hq27', hq81', hrem81] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (t/9%3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq9', hq27', hrem27, ]; first | omega | (ring_nf; omega)) | omega | (simp [hq9', hq27', hrem27] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hq9', hq27', hrem27] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (t/3%3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq3', hq9', hrem9, ]; first | omega | (ring_nf; omega)) | omega | (simp [hq3', hq9', hrem9] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hq3', hq9', hrem9] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (t%3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hq3', hrem3, ]; first | omega | (ring_nf; omega)) | omega | (simp [hq3', hrem3] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hq3', hrem3] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen free (t/81/W : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hi, ]; first | omega | (ring_nf; omega)) | omega | (simp [hi] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hi] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+1) (t/81%W : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+2) (t/27%3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+3) (t/9%3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+4) (t/3%3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (free+5) (t%3 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (free : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,?_,by ((try refine SameOn.cell ?_) <;> intro x hx <;> (first | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | (simp [] at hx; (repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; omega) | ((repeat ((with_reducible rename SameOn _ _ _ => h); (try have := h x (by omega)); revert h)) <;> intros <;> simp only [Function.update_apply, wrote] at *; fail "The cell x may have changed.")))⟩
  intro j hj
  have hj' : j < 6 := by simpa only [data,List.length_cons,List.length_nil] using hj
  interval_cases j <;> simp [data]

def program : Program := [body 1,LightSmallDivide.body]

theorem program_meets (hw : (lim.space : ℤ) ≤ lim.word) (hspace : free+6 ≤ lim.space)
    (hword : ((t+W+10 : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim program 0 d [W,t,free] μ (time t)
      (fun result ν => result=(free : ℤ) ∧ Seg ν free (data W t) ∧ SameOutside μ ν free 6) :=
  meets rfl rfl hw hspace hword hd

theorem parameter_meets (ht : t < count W)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : free+6 ≤ lim.space)
    (hword : ((t+W+10 : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim program 0 d [W,t,free] μ (time t)
      (fun result ν => result=(free : ℤ) ∧ Seg ν free (fields (parameter ht)) ∧ SameOutside μ ν free 6) := by
  simpa only [fields_parameter] using program_meets hw hspace hword hd

end ThreeSum.LightColorParameters
end
section
/-! unit: Submission.ThreeSum.LightColorParametersCosts (from Submission/Submission/ThreeSum/LightColorParametersCosts.lean) -/

/-! # Finite and asymptotic cost of executing the small coloring family -/

namespace ThreeSum.LightColorParametersCosts

open ColorParameters Scales StageBounds

def width (n : ℕ) : ℕ := inputBits n+1

theorem width_sufficient (n : ℕ) : n ≤ 2^width n := Nat.lt_log2_self.le

def allTime (W : ℕ) : ℕ := count W*(100*count W+3000)+100
def timeBudget (n : ℕ) : ℕ := allTime (width n)
def wordBudget (n : ℕ) : ℕ := count (width n)+width n+10

theorem sum_time_le (W : ℕ) :
    (∑ t ∈ Finset.range (count W), LightColorParameters.time t) ≤ allTime W := by
  calc
    _ ≤ ∑ _t ∈ Finset.range (count W), (100*count W+2000) := by
      apply Finset.sum_le_sum
      intro t ht
      have hh := Finset.mem_range.mp ht
      unfold LightColorParameters.time
      omega
    _ ≤ _ := by simp only [Finset.sum_const,Finset.card_range,smul_eq_mul]; unfold allTime; nlinarith

theorem slot_word_le {n t : ℕ} (ht : t < count (width n)) :
    t+width n+10 ≤ wordBudget n := by unfold wordBudget; omega

open Filter Real
open scoped Topology

noncomputable section

theorem width_powerBound : PowerBound width 0 :=
  SharedReportingCosts.bits_powerBound.add_same (PowerBound.const 1)

theorem count_powerBound : PowerBound (fun n => count (width n)) 0 := by
  simpa only [count,mul_zero,zero_add] using (PowerBound.const 81).mul (width_powerBound.pow 2)

theorem timeBudget_powerBound : PowerBound timeBudget 0 := by
  have ht : PowerBound (fun n => 100*count (width n)+3000) 0 := by
    have hh := (PowerBound.const 100).mul count_powerBound
    have hh' : PowerBound (fun n => 100*count (width n)) 0 := by simpa only [zero_add] using hh
    exact hh'.add_same (PowerBound.const 3000)
  have hp : PowerBound (fun n => count (width n)*(100*count (width n)+3000)) 0 := by
    simpa only [zero_add] using count_powerBound.mul ht
  exact hp.add_same (PowerBound.const 100)

theorem wordBudget_powerBound : PowerBound wordBudget 0 :=
  (count_powerBound.add_same width_powerBound).add_same (PowerBound.const 10)

end
end ThreeSum.LightColorParametersCosts
end
section
/-! unit: Submission.ThreeSum.LightBandRawAResourcesScales (from Submission/Submission/ThreeSum/LightBandRawAResourcesScales.lean) -/

/-! # Proved polynomial limits for original-input band and incidence preprocessing -/

namespace ThreeSum.LightBandRawAResources

open Light Scales BandScales StageBounds

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def base (n : ℕ) : ℕ := (SharedReportingBankResourceBounds.magnitude n+1)*(n+1)^2
def envelope (n : ℕ) : ℕ := 1000*base n

def need (n U : ℕ) : Light.Need :=
  ⟨LightBandRawAColor.word (inputBits n+1) n (bandSize n) U,
    cells (inputBits n+1) n (bandSize n),
    LightBandRawAColor.depth (inputBits n+1) n (bandSize n)⟩

theorem factor_bounds (n : ℕ) :
    1 ≤ base n ∧ n+1 ≤ base n ∧ n^2 ≤ base n ∧
      SharedReportingBankResourceBounds.magnitude n ≤ base n ∧
      SharedReportingBankResourceBounds.magnitude n*n^2 ≤ base n := by
  have hq : 1 ≤ (n+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hbase : (n+1)^2 ≤ base n := Nat.le_mul_of_pos_left _ (by omega)
  have hn : n+1 ≤ (n+1)^2 := Nat.le_self_pow (by decide) _
  refine ⟨hq.trans hbase,hn.trans hbase,
    (Nat.pow_le_pow_left (Nat.le_succ _) 2).trans hbase,?_,?_⟩
  · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ hq)
  · exact Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left (Nat.le_succ _) 2)

theorem color_power_le (n : ℕ) : 2^((inputBits n+1)+1) ≤ 4*(n+1) := by
  have hp : 2^(inputBits n) ≤ n+1 := by
    simpa only [inputBits,Nat.log2_eq_log_two] using Nat.pow_log_le_add_one 2 n
  calc
    _ = 4*2^(inputBits n) := by
      rw [show inputBits n+1+1=inputBits n+2 by omega,pow_add]
      norm_num
      ring
    _ ≤ _ := Nat.mul_le_mul_left 4 hp

theorem word_bound (n U : ℕ) :
    LightBandRawAColor.word (inputBits n+1) n (bandSize n) U ≤ envelope n*(U+1) := by
  obtain ⟨h1,hn,hn2,hm,_⟩ := factor_bounds n
  have hg := (SharedReportingBankResourceBounds.band_le_magnitude n).trans hm
  have hp := (color_power_le n).trans (Nat.mul_le_mul_left 4 hn)
  have hh := word_le (inputBits n+1) n (bandSize n) U
  have hsum : LightBandRawAColor.word (inputBits n+1) n (bandSize n) U ≤ 138*base n+9*U := by omega
  have hb : base n ≤ base n*(U+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hU : U ≤ base n*(U+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h1)
  rw [show envelope n*(U+1)=1000*(base n*(U+1)) by unfold envelope; ring]
  omega

theorem cells_bound (n : ℕ) : cells (inputBits n+1) n (bandSize n) ≤ envelope n := by
  obtain ⟨h1,hn,hn2,_,hmn2⟩ := factor_bounds n
  have hcount := count_le n (bandSize n)
  have hcountBase := hcount.trans (Nat.mul_le_mul_left 3 hn2)
  have hwidth := width_le n (bandSize n)
  have hW : inputBits n+1 ≤ base n := (Nat.add_le_add_right (LightScales.inputBits_le_self n) 1).trans hn
  have hg := SharedReportingBankResourceBounds.band_le_magnitude n
  have hproduct : 3*bandSize n*ColorBandBounds.count n (bandSize n) ≤ 9*base n := by
    calc
      _ = 3*(bandSize n*ColorBandBounds.count n (bandSize n)) := by ring
      _ ≤ 3*(SharedReportingBankResourceBounds.magnitude n*(3*n^2)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul hg hcount)
      _ = 9*(SharedReportingBankResourceBounds.magnitude n*n^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 9 hmn2
  rw [cells_eq]
  unfold envelope
  apply max_le <;> omega

theorem depth_bound (n : ℕ) : LightBandRawAColor.depth (inputBits n+1) n (bandSize n) ≤ envelope n := by
  obtain ⟨h1,hn,_,_,_⟩ := factor_bounds n
  have hW : inputBits n+1 ≤ base n := (Nat.add_le_add_right (LightScales.inputBits_le_self n) 1).trans hn
  have hh := depth_le (inputBits n+1) n (bandSize n)
  unfold envelope
  omega

noncomputable section

theorem base_powerBound : PowerBound base 2050 := by
  have hm := SharedReportingBankResourceBounds.magnitude_powerBound.add_same
    ((PowerBound.const 1).mono_exponent (by norm_num : (0 : ℝ) ≤ 2048))
  have hn := ArithmeticStageBounds.identity_powerBound.add_same
    ((PowerBound.const 1).mono_exponent (by norm_num : (0 : ℝ) ≤ 1))
  have hh := hm.mul (hn.pow 2)
  convert hh using 1 <;> (first | rfl | norm_num [base])

theorem envelope_powerBound : PowerBound envelope 2050 := by
  change PowerBound (fun n => 1000*base n) 2050
  simpa only [zero_add] using (PowerBound.const 1000).mul base_powerBound

theorem poly_need : Light.PolyNeed need := by
  apply PolynomialResources.polyNeed_of_envelope envelope_powerBound 1
  · intro n U; simpa only [need,pow_one] using word_bound n U
  · intro n U
    simpa only [need,pow_one] using
      (cells_bound n).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < U+1))
  · intro n U
    simpa only [need,pow_one] using
      (depth_bound n).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < U+1))

end
end ThreeSum.LightBandRawAResources
end


