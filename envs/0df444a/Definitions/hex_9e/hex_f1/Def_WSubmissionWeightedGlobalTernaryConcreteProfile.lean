-- Prove2me | Definitions.hex_9e.hex_f1.Def_WSubmissionWeightedGlobalTernaryConcreteProfile
-- name    : WSubmissionWeightedGlobalTernaryConcreteProfile
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:17:56.75918+00:00
-- url     : https://prove2.me/theorems/9ef1303c-256a-5990-a40b-36e7acf7cdbb
-- title:
--   W module Submission.Weighted.Global.TernaryConcreteProfile
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_5c.hex_fe.Def_WSubmissionWeightedGlobalTernaryArenaFixedParameters
import Definitions.hex_78.hex_ba.Def_WSubmissionWeightedGlobalTernaryExecutableParameters
import Definitions.hex_36.hex_df.Def_WSubmissionWeightedGlobalTernaryColoredSolverNeed
import Definitions.hex_44.hex_98.Def_WSubmissionWeightedGlobalTernaryFastProgramResources
import Definitions.hex_64.hex_39.Def_WSubmissionWeightedGlobalTernaryActualRuntimeParameters
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ae.hex_c2.Def_WSubmissionThreeSumApspLangLibSqrt
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

noncomputable section
namespace ThreeSum.WeightedGlobalConcreteProfile
open Light WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps WeightedGlobalCoverScale
open WeightedGlobalOversizePrime WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalSignedPadding
open WeightedGlobalArenaFixedParameters WeightedGlobalArenaBudgetExistence
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

/-- All parameters are chosen once for the original magnitude exponent κ.
None depends on input values, color classes, or the field polynomial found
at runtime. -/
structure Profile (κ : ℕ) where
  K : ℕ
  t : ℕ
  m : ℕ
  cutoff : ℕ
  large : 10000000000000000000000000000000000000≤K
  basePositive : 0<t
  blockPositive : 0<m
  good : GoodBlock K m
  overhead : overheadCharge (selectedMoment K) 19 3 m<microAllowance K
  carry : carryExponent m (2^t) (κ : ℝ)<microAllowance K
  minor : (2*K).factorial*(2^t)^(2*K)<nativePrime K m
  basePrime : 2*(2^t)<nativePrime K m
  driftBound : (9*pairFactor m (familyLength K m) K)^4*(outputSize m)^(4*K+3)≤
    ((nativePrime K m)^(2*K))^4
  primeLarge : 9<nativePrime K m
  collisionRate : WeightedGlobalPairedCollisionRate.charge K m<(7483/10000 : ℝ)
  inputGuards : ∀n≥cutoff, InputGuards K m (2^t) κ n

theorem exists_profile (κ : ℕ) : Nonempty (Profile κ) := by
  have hKex : ∃K : ℕ, 10000000000000000000000000000000000000≤K := ⟨10000000000000000000000000000000000000,le_rfl⟩
  let K := Classical.choose hKex
  have hK : 10000000000000000000000000000000000000≤K := Classical.choose_spec hKex
  obtain ⟨t,m,n0,ht,hm,hg,ho,hc,hd,hp,hdrift,hp9,hcharge,hinputs⟩ :=
    simultaneous_cutoff hK κ 19 3 1
  exact ⟨⟨K,t,m,n0,hK,ht,by omega,hg,ho,hc,hd,hp,hdrift,hp9,hcharge,hinputs⟩⟩

def profile (κ : ℕ) : Profile κ := Classical.choice (exists_profile κ)

namespace Profile
variable {κ : ℕ}

def p (P : Profile κ) := nativePrime P.K P.m
def M (P : Profile κ) := outputSize P.m
def radix (P : Profile κ) := 2^P.t
def k (P : Profile κ) := selectedMoment P.K
def F (P : Profile κ) := WeightedGlobalExecutableParameters.F P.K P.m P.k
def cap (P : Profile κ) := WeightedGlobalExecutableParameters.cap P.K P.m
def threshold (P : Profile κ) := WeightedGlobalExecutableParameters.threshold P.K P.m P.k

instance (P : Profile κ) : Fact P.p.Prime := inferInstanceAs (Fact (nativePrime P.K P.m).Prime)

def maps (P : Profile κ) : Fin P.F→Weight P.m P.p :=
  WeightedGlobalExecutableParameters.maps P.K P.m P.k

def H (P : Profile κ) := 2*P.p^P.K
def drift (P : Profile κ) := 9*P.F*P.M*(WeightedGlobalGoodOutputCatalog.Rbar P.m)^P.K
def scale (P : Profile κ) := 2^((fixedPi P.m 2)*P.K)

theorem K_pos (P : Profile κ) : 0<P.K := by have := P.large; omega
theorem M_gt_one (P : Profile κ) : 1<P.M := by
  have hh := outputSize_ge_sixteen P.blockPositive
  exact lt_of_lt_of_le (by decide : 1<16) hh
theorem radix_gt_one (P : Profile κ) : 1<P.radix := by
  have hh := Nat.pow_le_pow_right (by decide : 0<(2 : ℕ)) (show 1≤P.t by have := P.basePositive; omega)
  exact lt_of_lt_of_le (by decide : 1<2) hh
theorem k_pos (P : Profile κ) : 0<P.k := selectedMoment_pos P.K_pos
theorem F_gt_one (P : Profile κ) : 1<P.F := WeightedGlobalExecutableParameters.family_gt_one P.K_pos P.m P.k

def output (P : Profile κ) : WeightedGlobalGoodOutputCatalog.Output P.m :=
  WeightedGlobalExecutableParameters.output P.K_pos P.blockPositive P.k_pos

def allocation (P : Profile κ) :
    WeightedGlobalArenaAllocation.Allocation P.maps P.threshold P.cap P.M P.radix P.K P.H P.drift P.scale :=
  WeightedGlobalArenaAllocation.allocation P.maps P.threshold P.cap P.M P.radix P.K P.H P.drift P.scale
    P.M_gt_one P.radix_gt_one

def color (P : Profile κ) : Program :=
  WeightedGlobalExecutable.color P.maps P.threshold P.cap P.M P.radix P.K
    P.allocation.D P.allocation.E P.output

def program (P : Profile κ) : Program :=
  WeightedGlobalExecutable.program P.maps P.threshold P.cap P.M P.radix P.K
    P.allocation.D P.allocation.E κ P.output

def main (P : Profile κ) := WeightedGlobalExecutable.main (p:=P.p) P.K

def colorNeed (P : Profile κ) : ℕ→ℕ→Need := WeightedGlobalColoredSolverNeed.fixedNeed P.allocation κ
def need (P : Profile κ) : ℕ→ℕ→Need :=
  WeightedGlobalFastProgramResources.need P.M P.radix P.p P.K κ P.colorNeed

theorem color_polyNeed (P : Profile κ) : PolyNeed P.colorNeed :=
  WeightedGlobalColoredSolverNeed.fixed_polyNeed P.allocation P.M_gt_one P.radix_gt_one κ

theorem polyNeed (P : Profile κ) : PolyNeed P.need :=
  WeightedGlobalFastProgramResources.polyNeed P.M_gt_one P.radix_gt_one κ P.color_polyNeed

theorem program_length (P : Profile κ) : P.program.length=P.main+1 :=
  WeightedGlobalExecutable.program_length _ _ _ _ _ _ _ _ _ _

theorem local_nonempty (P : Profile κ) (right : Bool) :
    0<(WeightedGlobalNativeCompleteFrontend.localRecords P.maps P.cap right).length :=
  WeightedGlobalExecutableParameters.source_nonempty P.K_pos P.blockPositive P.k_pos right

theorem cover (P : Profile κ) (a b : ZMod P.p) :
    ∃i, WeightedGlobalCoverFrequency.Covers P.m P.p P.cap P.threshold (P.maps i) (a,b) :=
  WeightedGlobalExecutableParameters.cover P.K_pos P.blockPositive P.k_pos a b

theorem tag_bound (P : Profile κ) : P.radix≤2*(4^fixedLength P.m)+1 :=
  radix_tag_bound P.K_pos P.radix_gt_one.le P.minor

end Profile
end ThreeSum.WeightedGlobalConcreteProfile
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


