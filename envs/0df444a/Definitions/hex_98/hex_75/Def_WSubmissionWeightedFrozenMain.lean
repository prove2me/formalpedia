-- Prove2me | Definitions.hex_98.hex_75.Def_WSubmissionWeightedFrozenMain
-- name    : WSubmissionWeightedFrozenMain
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:37:36.468931+00:00
-- url     : https://prove2.me/theorems/9875f3d0-8a42-584f-875d-b11782e1288b
-- title:
--   W module Submission.Weighted.FrozenMain
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_b4.hex_8d.Def_WSubmissionWeightedFrozenTime
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_b9.hex_89.Def_WSubmissionThreeSumTernaryQuery
import Definitions.hex_da.hex_1a.Def_WSubmissionWeightedEnumeration
import Definitions.hex_52.hex_25.Def_WSubmissionWeightedFrozenQueryCost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! Full recursive execution of the frozen query, with actual coordinate primitives. -/
namespace ThreeSum.LightWeightedFrozenQuery
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.WeightedFrozenQueryCost (cacheCost cost_update_drop)
open ThreeSum.WeightedEnumeration (digitCost)
open ThreeSum.TernaryQuery ThreeSum.TernaryFrozenQueryStages ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

variable {lim : Limits} {P : Program}

/-- The leaf assumptions are specifications of the physical binary-search/load
procedure, instantiated from real arrays by `meets` in the physical layer. -/
theorem meets_core {N pMain pLookup pDigit pZero pErase : ℕ}
    (hmain : P[pMain]?=some (body pMain pLookup pDigit pZero pErase))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (hzero : P[pZero]?=some (LightTernaryCodes.zeroBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (T bankCodes bankCount bankValues nearCodes nearCount nearValues powers L U : ℕ)
    (H : TritWord N→ℤ) (Q : TritWord N) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (hspace : powers+(2*N+1)≤lim.space)
    (hword : ((2^(2*N+1) : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word)
    (hcutWord : (T : ℤ)+1≤lim.word)
    (hvalueWord : 4*((4^N : ℕ) : ℤ)*(U : ℤ)+3≤lim.word)
    (hpowers : Powers μ powers (2*N))
    (hH : ∀ R, |H R|≤(U : ℤ))
    (hargs : ∀ K≤N, ∀ R : TritWord N,
      ∀ x∈inputs N K (cacheCost R) T (address R) bankCodes bankCount bankValues
        nearCodes nearCount nearValues powers L, |x|≤lim.word)
    (hbankLeaf : ∀ K≤N, ∀ R : TritWord N, Below R Q → cacheCost R≤T →
      ∀ d, d+L+1≤lim.depth →
      Meets lim P pLookup d [bankCodes,bankCount,address R,bankValues,powers,L,K] μ
        (LightTernaryQueryLookup.time L)
        (fun v μ' => v=stageValue K H R ∧ μ'=μ))
    (hnearLeaf : ∀ R : TritWord N, Below R Q → T<cacheCost R →
      ∀ d, d+L+1≤lim.depth →
      Meets lim P pLookup d [nearCodes,nearCount,address R,nearValues,powers,L,0] μ
        (LightTernaryQueryLookup.time L)
        (fun v μ' => v=H R ∧ μ'=μ)) :
    ∀ K≤N, ∀ R : TritWord N, Below R Q → ∀ d, d+K+2*N+L+3≤lim.depth →
      Meets lim P pMain d
        (inputs N K (cacheCost R) T (address R) bankCodes bankCount bankValues
          nearCodes nearCount nearValues powers L) μ (queryTime L T K R)
        (fun v μ' => v=stageValue K H R ∧ μ'=μ) := by
  have hone : 1≤lim.word := by omega
  have hBnonneg : 0≤((4^N : ℕ) : ℤ)*(U : ℤ) := by positivity
  have hBword : ((4^N : ℕ) : ℤ)*(U : ℤ)≤lim.word := by nlinarith
  have hbound (K : ℕ) (hKN : K≤N) (R : TritWord N) :
      |stageValue K H R|≤((4^N : ℕ) : ℤ)*(U : ℤ) := by
    have hs := stageValue_abs K hKN H U hH R
    have hp : ((4^K : ℕ) : ℤ)≤((4^N : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1≤4) hKN
    exact hs.trans (mul_le_mul_of_nonneg_right hp (by positivity))
  intro K
  induction K with
  | zero =>
    intro hKN R hRQ d hd
    by_cases hb : cacheCost R≤T
    · have hl := hbankLeaf 0 hKN R hRQ hb (d+1) (by omega)
      exact (bank_exit_meets hmain N 0 (cacheCost R) T bankCodes bankCount bankValues nearCodes
        nearCount nearValues powers L (address R) (stageValue 0 H R) μ hb hone hcutWord
        (hargs 0 hKN R) (by omega) hl).mono_time
        ((queryTime_lookup L T 0 R).trans' (by omega))
    · have hl := hnearLeaf R hRQ (by omega) (d+1) (by omega)
      simpa only [stageValue_zero] using
        (memo_exit_meets hmain N (cacheCost R) T bankCodes bankCount bankValues nearCodes
          nearCount nearValues powers L (address R) (H R) μ (by omega) hone hcutWord
          (hargs 0 hKN R) (by omega) hl).mono_time (queryTime_lookup L T 0 R)
  | succ K ih =>
    intro hKN R hRQ d hd
    by_cases hb : cacheCost R≤T
    · have hl := hbankLeaf (K+1) hKN R hRQ hb (d+1) (by omega)
      exact (bank_exit_meets hmain N (K+1) (cacheCost R) T bankCodes bankCount bankValues nearCodes
        nearCount nearValues powers L (address R) (stageValue (K+1) H R) μ hb hone hcutWord
        (hargs (K+1) hKN R) (by omega) hl).mono_time
        ((queryTime_lookup L T (K+1) R).trans' (by omega))
    · have hK : K<N := by omega
      let i : Fin N :=⟨K,hK⟩
      let q : Fin 3 :=R i
      let c0 : ℕ :=LightTernaryCodes.zeroCode (2*N) (2*(N-(K+1))) (2*(N-(K+1))+1) (address R)
      let c1 : ℕ :=LightTernaryCodes.oneCode (2*N) (2*(N-(K+1))+1) (address R)
      let f : Fin 3→ℤ :=fun r => stageValue K H (Function.update R i r)
      let t : Fin 3→ℕ :=fun r => if r≤q then queryTime L T K (Function.update R i r) else 0
      have hlow : low i=2*(N-(K+1)) := low_step hK
      have hhigh : high i=2*(N-(K+1))+1 := high_step hK
      have hcode (r : Fin 3) (hr : r≤q) :
          (if r=0 then (c0 : ℤ) else if r=1 then (c1 : ℤ) else (address R : ℤ))=
            (address (Function.update R i r) : ℤ) := by
        have hc := lowerCode_eq_update R i r hr
        simp only [lowerCode,hlow,hhigh] at hc
        dsimp only [c0,c1]
        split_ifs at hc ⊢ <;> exact_mod_cast hc
      have hchildren : ∀ r : Fin 3, r≤q →
          Meets lim P pMain (d+1)
            (inputs N K (cacheCost R-(digitCost q.val-digitCost r.val)) T
              (if r=0 then (c0 : ℤ) else if r=1 then (c1 : ℤ) else (address R : ℤ))
              bankCodes bankCount bankValues nearCodes nearCount nearValues powers L) μ (t r)
            (fun v μ' => v=f r ∧ μ'=μ) := by
        intro r hr
        have hchildRQ : Below (Function.update R i r) Q := by
          intro j
          exact (update_below R i r hr j).trans (hRQ j)
        have hc := ih (by omega) (Function.update R i r) hchildRQ (d+1) (by omega)
        simpa only [t,if_pos hr,f,cost_update_drop R i r hr,q,hcode r hr] using hc
      have hargsPrepared : ∀ x∈preparedInputs N K (cacheCost R) T (address R) bankCodes bankCount bankValues
          nearCodes nearCount nearValues powers L q c0 c1, |x|≤lim.word := by
        intro x hx
        simp only [preparedInputs,List.mem_append,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hx
        rcases hx with hx|hx
        · exact hargs (K+1) hKN R x hx
        · rcases hx with rfl|rfl|rfl|rfl
          · have hq : q.val≤2 := by omega
            rw [abs_of_nonneg (by positivity : (0 : ℤ)≤q.val)]
            omega
          · have hc := ThreeSum.MaskErase.eraseMask_le
              ((ThreeSum.MaskErase.eraseMask_le (a := 2*(N-(K+1))+1) (address_lt_pow_two R)).trans_lt
                (address_lt_pow_two R)) (a := 2*(N-(K+1)))
            have hm := address_lt_pow_two R
            unfold c0 LightTernaryCodes.zeroCode
            rw [abs_of_nonneg (by positivity)]
            have hz : (LightTernaryCodes.zeroCode (2*N) (2*(N-(K+1))) (2*(N-(K+1))+1) (address R) : ℤ)≤
                (address R : ℤ) := by
              have hh := ThreeSum.MaskErase.eraseMask_le (a := 2*(N-(K+1))+1) hm
              exact_mod_cast hc.trans hh
            exact hz.trans (abs_le.mp (hargs (K+1) hKN R (address R) (by simp [inputs]))).2
          · have hm := address_lt_pow_two R
            have hc := ThreeSum.MaskErase.eraseMask_le (a := 2*(N-(K+1))+1) hm
            unfold c1 LightTernaryCodes.oneCode
            rw [abs_of_nonneg (by positivity)]
            exact (by exact_mod_cast hc :
              (ThreeSum.MaskErase.eraseMask (2*N) (2*(N-(K+1))+1) (address R) : ℤ)≤address R).trans
              (abs_le.mp (hargs (K+1) hKN R (address R) (by simp [inputs]))).2
          · exact hargs K (by omega) R K (by simp [inputs])
      have hchildbound : ∀ r, |f r|≤((4^N : ℕ) : ℤ)*(U : ℤ) :=fun r => hbound K (by omega) _
      have hbranchWord : 4*max (|f 0|) (max (|f 1|) (|f 2|))+3≤lim.word := by
        have hm := max_le (hchildbound 0) (max_le (hchildbound 1) (hchildbound 2))
        nlinarith
      have hqrank : digitCost q.val≤cacheCost R := by
        change digitCost (R i).val≤WeightedCache.cost WeightedFrozenQueryCost.c R
        rw [WeightedFrozenQueryCost.digitCost_eq]
        exact Finset.single_le_sum (fun j _ => Nat.zero_le (WeightedFrozenQueryCost.c (R j))) (Finset.mem_univ i)
      have hbr := branches_meets N K (cacheCost R) T bankCodes bankCount bankValues nearCodes nearCount nearValues
        powers L (address R) c0 c1 q f t μ hargsPrepared hbranchWord hqrank (by omega) hchildren
      have hvalue : stageValue (K+1) H R=inverseDigit f q := stageValue_succ hK H R
      rw [←hvalue] at hbr
      have hdi : LightTernaryCodes.digit (2*N) (2*(N-(K+1))) (2*(N-(K+1))+1) (address R)=q.val := by
        have hh := digit_eq R i
        rw [hlow,hhigh] at hh
        exact hh
      have hm := step_meets hmain hdigit hzero herase N K (cacheCost R) T (address R) bankCodes bankCount bankValues
        nearCodes nearCount nearValues powers L q (stageValue (K+1) H R) μ hK (by omega) hw hspace hword
        hNword hcutWord hpowers (address_lt_pow_two R) (hargs (K+1) hKN R) hdi (by omega) hbr
      exact hm.mono_time (queryTime_step L T R hK (by omega))

end ThreeSum.LightWeightedFrozenQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


