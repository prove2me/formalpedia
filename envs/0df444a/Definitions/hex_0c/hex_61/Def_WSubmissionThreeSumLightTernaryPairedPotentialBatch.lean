-- Prove2me | Definitions.hex_0c.hex_61.Def_WSubmissionThreeSumLightTernaryPairedPotentialBatch
-- name    : WSubmissionThreeSumLightTernaryPairedPotentialBatch
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:45:12.516978+00:00
-- url     : https://prove2.me/theorems/0c612c3a-9d63-5b56-a60d-f0afee16c36b
-- title:
--   W module Submission.ThreeSum.LightTernaryPairedPotentialBatch
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_98.hex_da.Def_WSubmissionThreeSumLightTernaryPairedPotential
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.LightTernaryPairedPotentialBatch
open Light LightTernaryPairedPotential
open scoped BigOperators
set_option maxHeartbeats 2000000

def body (pPotential : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .for 6 (v 2) (
    .call pPotential [v 0 +' v 6 *' (v 1 *' v 1 *' v 1 *' v 1),v 1,v 3,v 4] 7 ;;
    .set 5 (v 5 +' v 7)) ;;
  .set 0 (v 5)

def time (K Λ H : ℕ) : ℕ := H*(LightTernaryPairedPotential.time K Λ+100)+50

def term (K base Λ : ℕ) (μ : ℕ→ℤ) (i : ℕ) : ℤ :=
  LightTernaryPairedPotential.prefixSum K (base+i*Λ^4) Λ μ (Λ^TernaryPairedColumnEnumeration.width K)

def total (K base Λ : ℕ) (μ : ℕ→ℤ) (H : ℕ) : ℤ := ∑ i∈Finset.range H, term K base Λ μ i

def Inv (K base Λ H cols powers cutoff : ℕ) (μ : ℕ→ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (ret : ℤ) (ν : ℕ→ℤ),
    σ=⟨frame [base,Λ,H,cols,powers,total K base Λ μ i,i,ret],ν⟩ ∧ Kept μ ν cutoff

theorem meets {lim : Limits} {P : Program} {pMain pPotential pPowers pRow pDigit pDivide pPoly d : ℕ}
    (K base Λ H cols powers cutoff : ℕ) (μ : ℕ→ℤ)
    (hmain : P[pMain]?=some (body pPotential))
    (hPotential : P[pPotential]?=some (LightTernaryPairedPotential.body K pPowers pRow pPoly))
    (hPowers : P[pPowers]?=some powTableBody)
    (hRow : P[pRow]?=some (LightWeightRow.body pDigit))
    (hDigit : P[pDigit]?=some (LightRadixDigit.body pDivide))
    (hDivide : P[pDivide]?=some LightSmallDivide.body)
    (hPoly : P[pPoly]?=some (LightTernaryPairedPolynomial.body K))
    (hΛ : 1≤Λ) (hw : (lim.space : ℤ)≤lim.word) (hd : d+3<lim.depth)
    (hcut : base+H*Λ^4≤cutoff) (hcutSpace : cutoff≤lim.space)
    (hcols : cols+TernaryPairedColumnEnumeration.width K≤lim.space)
    (hpowers : powers+(TernaryPairedColumnEnumeration.width K+1)≤lim.space)
    (hcutCols : cutoff≤cols) (hcutPowers : cutoff≤powers)
    (hApart : Apart powers (TernaryPairedColumnEnumeration.width K+1) cols (TernaryPairedColumnEnumeration.width K))
    (U : ℤ) (hU : 0≤U) (hread : ∀ i<H, ∀ q<Λ^4, |μ (base+i*Λ^4+q)|≤U)
    (hKernelWord : LightTernaryPairedPotential.word K Λ U≤lim.word)
    (hPolyWord : (LightTernaryPairedPolynomial.polynomial K).coefficient*
      (U+1)^(LightTernaryPairedPolynomial.polynomial K).degree≤lim.word)
    (hSumWord : (H : ℤ)*(Λ^TernaryPairedColumnEnumeration.width K : ℕ)*
      (LightTernaryPairedPolynomial.polynomial K).bound U≤lim.word)
    (hHword : (H : ℤ)≤lim.word) :
    Meets lim P pMain d [base,Λ,H,cols,powers] μ (time K Λ H)
      (fun r ν => r=total K base Λ μ H ∧ Kept μ ν cutoff) := by
  let E : ℤ := (Λ^TernaryPairedColumnEnumeration.width K : ℕ)*
    (LightTernaryPairedPolynomial.polynomial K).bound U
  have hPolyBound : 1≤(LightTernaryPairedPolynomial.polynomial K).bound U :=
    (LightTernaryPairedPolynomial.polynomial K).bound_pos hU
  have hE : 0≤E := mul_nonneg (Int.natCast_nonneg _) (by omega)
  have hterm (i : ℕ) (hi : i<H) : |term K base Λ μ i|≤E :=
    LightTernaryPairedPotential.prefixSum_abs_le K (base+i*Λ^4) Λ μ U hU hΛ (hread i hi) _
  have htotal (i : ℕ) (hi : i≤H) : |total K base Λ μ i|≤lim.word := by
    have hh : |total K base Λ μ i|≤(i : ℤ)*E := by
      unfold total
      calc
        _ ≤ ∑ j∈Finset.range i, |term K base Λ μ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j∈Finset.range i, E := Finset.sum_le_sum fun j hj => hterm j (by have := Finset.mem_range.mp hj; omega)
        _ = _ := by simp
    have hb : (i : ℤ)*E≤(H : ℤ)*E := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hE
    exact hh.trans (hb.trans (by simpa [E,mul_assoc] using hSumWord))
  have hΛword : (Λ : ℤ)≤lim.word := by
    have hp : 0≤LightTernaryPairedPotential.word K Λ U := by
      unfold LightTernaryPairedPotential.word
      have := (LightTernaryPairedPolynomial.polynomial K).bound_pos hU
      positivity
    unfold LightTernaryPairedPotential.word at hKernelWord
    have := (LightTernaryPairedPolynomial.polynomial K).bound_pos hU
    push_cast at hKernelWord
    nlinarith [Nat.zero_le (Λ^(TernaryPairedColumnEnumeration.width K+1)),Nat.zero_le (Λ^TernaryPairedColumnEnumeration.width K)]
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℤ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := H*(LightTernaryPairedPotential.time K Λ+90)+20)
    (Q := Inv K base Λ H cols powers cutoff μ H)
    (Inv K base Λ H cols powers cutoff μ) H (LightTernaryPairedPotential.time K Λ+80)
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  · refine ⟨0,μ,?_,by intro x hx; rfl⟩
    simp [Inv,total,update_frame_setLocal]
    exact (frame_append_zeros ([base,Λ,H,cols,powers,0,0] : List ℤ) 1).symm
  · rintro i _ hi _ ⟨ret,ν,rfl,hkeep⟩
    have hiM : i*Λ^4+Λ^4≤H*Λ^4 := by nlinarith [Nat.mul_le_mul_right (Λ^4) (by omega : i+1≤H)]
    have hcurrent (q : ℕ) (hq : q<Λ^4) : ν (base+i*Λ^4+q)=μ (base+i*Λ^4+q) := hkeep _ (by omega)
    have hp := LightTernaryPairedPotential.meets K (base+i*Λ^4) Λ cols powers ν
      hPotential hPowers hRow hDigit hDivide hPoly hΛ hw (by omega) (by omega) hcols hpowers
      (Or.inl (by omega)) (Or.inl (by omega)) hApart U hU
      (by intro q hq; rw [hcurrent q hq]; exact hread i hi q hq) hKernelWord hPolyWord
    have hΛ4Nat : Λ^4≤lim.space := by
      have hh : Λ^4≤H*Λ^4 := by
        simpa only [one_mul] using Nat.mul_le_mul_right (Λ^4) (by omega : 1≤H)
      omega
    have hΛ4Word : (Λ : ℤ)^4≤lim.word := (by exact_mod_cast hΛ4Nat : (Λ : ℤ)^4≤lim.space).trans hw
    have hΛ2Word : (Λ : ℤ)^2≤lim.word := (by exact_mod_cast Nat.pow_le_pow_right hΛ (by decide : 2≤4) : (Λ : ℤ)^2≤(Λ : ℤ)^4).trans hΛ4Word
    have hΛ3Word : (Λ : ℤ)^3≤lim.word := (by exact_mod_cast Nat.pow_le_pow_right hΛ (by decide : 3≤4) : (Λ : ℤ)^3≤(Λ : ℤ)^4).trans hΛ4Word
    have hΛ2Pos : 0≤(Λ : ℤ)^2 := by positivity
    have hΛ3Pos : 0≤(Λ : ℤ)^3 := by positivity
    have hΛ4Pos : 0≤(Λ : ℤ)^4 := by positivity
    have hΛ2mul : (Λ : ℤ)*Λ≤lim.word := by simpa only [pow_two] using hΛ2Word
    have hΛ3mul : (Λ : ℤ)*Λ*Λ≤lim.word := by simpa only [pow_succ,pow_zero,one_mul] using hΛ3Word
    have hΛ4mul : (Λ : ℤ)*Λ*Λ*Λ≤lim.word := by simpa only [pow_succ,pow_zero,one_mul] using hΛ4Word
    have hΛ2mulPos : 0≤(Λ : ℤ)*Λ := by positivity
    have hΛ3mulPos : 0≤(Λ : ℤ)*Λ*Λ := by positivity
    have hΛ4mulPos : 0≤(Λ : ℤ)*Λ*Λ*Λ := by positivity
    have hProdEq : (Λ : ℤ)*Λ*Λ*Λ=(Λ : ℤ)^4 := by ring
    have hiProdPos : 0≤(i : ℤ)*((Λ : ℤ)*Λ*Λ*Λ) := by positivity
    have hiProdWord : (i : ℤ)*((Λ : ℤ)*Λ*Λ*Λ)≤lim.word := by
      rw [hProdEq]
      have hh : i*Λ^4≤lim.space := by omega
      exact (by exact_mod_cast hh : (i : ℤ)*(Λ : ℤ)^4≤lim.space).trans hw
    have haddrWord : (base : ℤ)+(i : ℤ)*((Λ : ℤ)*Λ*Λ*Λ)≤lim.word := by
      rw [hProdEq]
      have hh : base+i*Λ^4≤lim.space := by omega
      exact (by exact_mod_cast hh : (base : ℤ)+(i : ℤ)*(Λ : ℤ)^4≤lim.space).trans hw
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hp) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_succ] <;> first | omega | (ring_nf; omega)) | omega | (simp [pow_succ] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, pow_succ] <;> omega)
      on_goal -1 => (rintro result ξ ⟨hresult,hTkeep,hprefix⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hkeep' : Kept μ ξ cutoff := by
      intro x hx
      exact (hprefix x (by omega)).trans (hkeep x hx)
    have he : result=term K base Λ μ i := by
      rw [hresult]
      unfold term LightTernaryPairedPotential.prefixSum
      apply Finset.sum_congr rfl
      intro j hj
      unfold LightTernaryPairedPotential.term
      congr 1
      funext q
      exact hcurrent _ (LightTernaryPairedPolynomial.tensorIndex_lt
        (WeightEnumeration.digit_lt (by omega)) (WeightEnumeration.digit_lt (by omega))
        (WeightEnumeration.digit_lt (by omega)) (WeightEnumeration.digit_lt (by omega)))
    have ha := htotal i (by omega)
    have hb := hterm i hi
    have hbWord : |term K base Λ μ i|≤lim.word := by
      have hpE : E≤(H : ℤ)*E := by nlinarith
      exact hb.trans (hpE.trans (by simpa [E,mul_assoc] using hSumWord))
    have hn := htotal (i+1) (by omega)
    have ⟨haLo,haHi⟩ := abs_le.mp ha
    have ⟨hbLo,hbHi⟩ := abs_le.mp hbWord
    have ⟨hnLo,hnHi⟩ := abs_le.mp hn
    have hsucc : total K base Λ μ (i+1)=total K base Λ μ i+term K base Λ μ i := Finset.sum_range_succ _ _
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (total K base Λ μ (i+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, he,hsucc] <;> first | omega | (ring_nf; omega)) | omega | (simp [he,hsucc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, he,hsucc] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,result,ξ,?_,hkeep'⟩
    simp [update_frame_setLocal]
  · intro σ hcounter hinv
    exact hinv
  · rintro i _ hi _ ⟨ret,ν,rfl,hkeep⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · rintro σ ⟨ret,ν,rfl,hkeep⟩
    have ha := htotal H le_rfl
    have ⟨haLo,haHi⟩ := abs_le.mp ha
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (total K base Λ μ H) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,hkeep⟩

end ThreeSum.LightTernaryPairedPotentialBatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


