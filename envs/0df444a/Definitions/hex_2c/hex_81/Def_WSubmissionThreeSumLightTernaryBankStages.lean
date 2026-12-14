-- Prove2me | Definitions.hex_2c.hex_81.Def_WSubmissionThreeSumLightTernaryBankStages
-- name    : WSubmissionThreeSumLightTernaryBankStages
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:57:30.369797+00:00
-- url     : https://prove2.me/theorems/2c813ecf-d307-5439-bc0e-084dca6d4ec6
-- title:
--   W module Submission.ThreeSum.LightTernaryBankStages
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_b2.hex_4c.Def_WSubmissionThreeSumLightTernaryBankSweep
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_82.hex_eb.Def_WSubmissionThreeSumTernaryBankStageModel
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_d7.hex_e9.Def_WSubmissionThreeSumTernaryFrozenQueryStages
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_b9.hex_89.Def_WSubmissionThreeSumTernaryQuery
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Concrete retained-stage sweeps. Every coordinate call uses the actual
metadata constructor and compact lookup pass. -/
namespace ThreeSum.LightTernaryBankStages
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBankStageModel
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryQuery ThreeSum.TernaryFrozenQueryStages
open ThreeSum.LightTernaryBankSweep
set_option maxHeartbeats 5000000
variable {lim : Limits} {P : Program}

theorem forward_bound {N : ℕ} (k : ℕ) (hk : k≤N)
    (F : TritWord N→ℤ) (V : ℕ) (hF : ∀ R, |F R|≤(V : ℤ)) (R : TritWord N) :
    |forwardStage k F R|≤((4^N*V : ℕ) : ℤ) := by
  have hb := forwardStage_abs k hk F V hF R
  have hp : 4^k≤4^N := Nat.pow_le_pow_right (by omega) hk
  have hm := Nat.mul_le_mul_right V hp
  have hmz : ((4^k : ℕ) : ℤ)*(V : ℤ)≤((4^N*V : ℕ) : ℤ) := by exact_mod_cast hm
  exact hb.trans hmz

theorem inverse_bound {N : ℕ} (k : ℕ) (hk : k≤N)
    (H : TritWord N→ℤ) (V : ℕ) (hH : ∀ R, |H R|≤(V : ℤ)) (R : TritWord N) :
    |stageValue k H R|≤((4^N*V : ℕ) : ℤ) := by
  have hb := stageValue_abs k hk H V hH R
  have hp : 4^k≤4^N := Nat.pow_le_pow_right (by omega) hk
  have hm := Nat.mul_le_mul_right V hp
  have hmz : ((4^k : ℕ) : ℤ)*(V : ℤ)≤((4^N*V : ℕ) : ℤ) := by exact_mod_cast hm
  exact hb.trans hmz

theorem zeta_meets {N T n pMain pCoord pMeta pZero pDigit pErase pPass pCell pSearch pValue
    a powers L keyBase base d V : ℕ}
    (hmain : P[pMain]?=some (LightTernaryBankSweep.body pCoord))
    (hcoord : P[pCoord]?=some (LightTernaryBankCoordinate.body pMeta pPass))
    (hmetaProg : P[pMeta]?=some (LightTernaryMetadata.body pZero pDigit pErase))
    (hzero : P[pZero]?=some (LightTernaryCodes.zeroBody pErase))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (hpass : P[pPass]?=some (LightTernaryPass.body pCell))
    (hcell : P[pCell]?=some (LightTernaryLookup.body pSearch pValue))
    (hsearch : P[pSearch]?=some (LightBandLookup.searchBody pSearch))
    (hvalue : P[pValue]?=some LightTernaryCell.zetaBody)
    (E : Enumeration N T n) (F : TritWord N→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+n≤keyBase) (hmeta : keyBase+4*n≤powers)
    (hpows : powers+(2*N+1)≤base) (hspace : base+(N+1)*n≤lim.space)
    (hword : ((n+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word)
    (hcodes : ∀ j<n, μ (a+j)=(address (E.word j) : ℤ))
    (hsource : ∀ j<n, μ (base+j)=F (E.word j))
    (hpowers : Powers μ powers (2*N))
    (hsorted : ∀ j k, j<k → k<n → address (E.word j)<address (E.word k))
    (hF : ∀ R, |F R|≤(V : ℤ)) (hvalword : 4*((4^N*V : ℕ) : ℤ)+3≤lim.word)
    (hL : L≤2*N) (hn : n<2^L) (hd : d+2*N+L+5≤lim.depth) :
    Meets lim P pMain d [N,a,n,powers,L,keyBase,base] μ (time N L n)
      (fun _ μ' => Stages E (fun s => forwardStage s F) base N μ' ∧
        Preserved μ μ' keyBase n base N ∧ Powers μ' powers (2*N)) := by
  apply meets_core hmain E (fun s => forwardStage s F) μ hw ha hmeta hpows hspace
    hNword hL hcodes (by simpa using hsource) hpowers (by omega)
  intro k hk μ' hcodes' hpowers' hsource'
  have hmul := Nat.mul_le_mul_right n (show k+2≤N+1 by omega)
  have hcc := LightTernaryBankCoordinate.zeta_meets (d := d+1) (src := base+k*n) (dst := base+(k+1)*n)
    hcoord hmetaProg hzero hdigit herase hpass hcell hsearch hvalue
    E ⟨k,hk⟩ (forwardStage k F) μ' hw ha hmeta
    (by omega) (by nlinarith) (by nlinarith)
    hword hNword hcodes' hsource' hpowers' hsorted
    (fun j _ => forward_bound k (by omega) F V hF (E.word j)) hvalword hL hn (by omega)
  simpa only [forwardStage_succ hk,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hcc

theorem inverse_meets {N T n pMain pCoord pMeta pZero pDigit pErase pPass pCell pSearch pValue
    a powers L keyBase base d V : ℕ}
    (hmain : P[pMain]?=some (LightTernaryBankSweep.body pCoord))
    (hcoord : P[pCoord]?=some (LightTernaryBankCoordinate.body pMeta pPass))
    (hmetaProg : P[pMeta]?=some (LightTernaryMetadata.body pZero pDigit pErase))
    (hzero : P[pZero]?=some (LightTernaryCodes.zeroBody pErase))
    (hdigit : P[pDigit]?=some (LightTernaryCodes.digitBody pErase))
    (herase : P[pErase]?=some (LightMaskErase.body pErase))
    (hpass : P[pPass]?=some (LightTernaryInversePass.body pCell))
    (hcell : P[pCell]?=some (LightTernaryLookup.body pSearch pValue))
    (hsearch : P[pSearch]?=some (LightBandLookup.searchBody pSearch))
    (hvalue : P[pValue]?=some LightTernaryCell.inverseBody)
    (E : Enumeration N T n) (H : TritWord N→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+n≤keyBase) (hmeta : keyBase+4*n≤powers)
    (hpows : powers+(2*N+1)≤base) (hspace : base+(N+1)*n≤lim.space)
    (hword : ((n+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word)
    (hcodes : ∀ j<n, μ (a+j)=(address (E.word j) : ℤ))
    (hsource : ∀ j<n, μ (base+j)=H (E.word j))
    (hpowers : Powers μ powers (2*N))
    (hsorted : ∀ j k, j<k → k<n → address (E.word j)<address (E.word k))
    (hH : ∀ R, |H R|≤(V : ℤ)) (hvalword : 4*((4^N*V : ℕ) : ℤ)+3≤lim.word)
    (hL : L≤2*N) (hn : n<2^L) (hd : d+2*N+L+5≤lim.depth) :
    Meets lim P pMain d [N,a,n,powers,L,keyBase,base] μ (time N L n)
      (fun _ μ' => Stages E (fun s => stageValue s H) base N μ' ∧
        Preserved μ μ' keyBase n base N ∧ Powers μ' powers (2*N)) := by
  apply meets_core hmain E (fun s => stageValue s H) μ hw ha hmeta hpows hspace
    hNword hL hcodes (by simpa using hsource) hpowers (by omega)
  intro k hk μ' hcodes' hpowers' hsource'
  have hmul := Nat.mul_le_mul_right n (show k+2≤N+1 by omega)
  have hcc := LightTernaryBankCoordinate.inverse_meets (d := d+1) (src := base+k*n) (dst := base+(k+1)*n)
    hcoord hmetaProg hzero hdigit herase hpass hcell hsearch hvalue
    E ⟨k,hk⟩ (stageValue k H) μ' hw ha hmeta
    (by omega) (by nlinarith) (by nlinarith)
    hword hNword hcodes' hsource' hpowers' hsorted
    (fun j _ => inverse_bound k (by omega) H V hH (E.word j)) hvalword hL hn (by omega)
  simpa only [stageValue_succ hk,coordinateInverse,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hcc

/-- Ten procedures, including real metadata, binary compact lookup, and the
arithmetic value kernel. The argument toggles only the finite value/pass code. -/
def program (inverse : Bool) : Program :=
  [LightTernaryBankSweep.body 1,
   LightTernaryBankCoordinate.body 2 6,
   LightTernaryMetadata.body 3 4 5,
   LightTernaryCodes.zeroBody 5,
   LightTernaryCodes.digitBody 5,
   LightMaskErase.body 5,
   if inverse then LightTernaryInversePass.body 7 else LightTernaryPass.body 7,
   LightTernaryLookup.body 8 9,
   LightBandLookup.searchBody 8,
   if inverse then LightTernaryCell.inverseBody else LightTernaryCell.zetaBody]

@[simp] theorem program_length (inverse : Bool) : (program inverse).length=10 := by rfl

theorem zeta_program_meets {N T n a powers L keyBase base d V : ℕ}
    (E : Enumeration N T n) (F : TritWord N→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+n≤keyBase) (hmeta : keyBase+4*n≤powers)
    (hpows : powers+(2*N+1)≤base) (hspace : base+(N+1)*n≤lim.space)
    (hword : ((n+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word)
    (hcodes : ∀ j<n, μ (a+j)=(address (E.word j) : ℤ))
    (hsource : ∀ j<n, μ (base+j)=F (E.word j))
    (hpowers : Powers μ powers (2*N))
    (hsorted : ∀ j k, j<k → k<n → address (E.word j)<address (E.word k))
    (hF : ∀ R, |F R|≤(V : ℤ)) (hvalword : 4*((4^N*V : ℕ) : ℤ)+3≤lim.word)
    (hL : L≤2*N) (hn : n<2^L) (hd : d+2*N+L+5≤lim.depth) :
    Meets lim (program false) 0 d [N,a,n,powers,L,keyBase,base] μ (time N L n)
      (fun _ μ' => Stages E (fun s => forwardStage s F) base N μ' ∧
        Preserved μ μ' keyBase n base N ∧ Powers μ' powers (2*N)) := by
  exact zeta_meets (pMain := 0) (pCoord := 1) (pMeta := 2) (pZero := 3)
    (pDigit := 4) (pErase := 5) (pPass := 6) (pCell := 7) (pSearch := 8) (pValue := 9)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    E F μ hw ha hmeta hpows hspace hword hNword hcodes hsource hpowers hsorted
    hF hvalword hL hn hd

theorem inverse_program_meets {N T n a powers L keyBase base d V : ℕ}
    (E : Enumeration N T n) (H : TritWord N→ℤ) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (ha : a+n≤keyBase) (hmeta : keyBase+4*n≤powers)
    (hpows : powers+(2*N+1)≤base) (hspace : base+(N+1)*n≤lim.space)
    (hword : ((n+2^(2*N+1)+16 : ℕ) : ℤ)≤lim.word)
    (hNword : 2*(N : ℤ)+3≤lim.word)
    (hcodes : ∀ j<n, μ (a+j)=(address (E.word j) : ℤ))
    (hsource : ∀ j<n, μ (base+j)=H (E.word j))
    (hpowers : Powers μ powers (2*N))
    (hsorted : ∀ j k, j<k → k<n → address (E.word j)<address (E.word k))
    (hH : ∀ R, |H R|≤(V : ℤ)) (hvalword : 4*((4^N*V : ℕ) : ℤ)+3≤lim.word)
    (hL : L≤2*N) (hn : n<2^L) (hd : d+2*N+L+5≤lim.depth) :
    Meets lim (program true) 0 d [N,a,n,powers,L,keyBase,base] μ (time N L n)
      (fun _ μ' => Stages E (fun s => stageValue s H) base N μ' ∧
        Preserved μ μ' keyBase n base N ∧ Powers μ' powers (2*N)) := by
  exact inverse_meets (pMain := 0) (pCoord := 1) (pMeta := 2) (pZero := 3)
    (pDigit := 4) (pErase := 5) (pPass := 6) (pCell := 7) (pSearch := 8) (pValue := 9)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    E H μ hw ha hmeta hpows hspace hword hNword hcodes hsource hpowers hsorted
    hH hvalword hL hn hd

end ThreeSum.LightTernaryBankStages
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


