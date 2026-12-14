-- Prove2me | Definitions.hex_9e.hex_62.Def_WSubmissionWeightedBankResources
-- name    : WSubmissionWeightedBankResources
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:21:37.507911+00:00
-- url     : https://prove2.me/theorems/9e6285e7-eaf1-518b-bf19-d5e94f2da4f9
-- title:
--   W module Submission.Weighted.BankResources
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_27.hex_d8.Def_WSubmissionWeightedBankAssembly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Weighted-cache caller; ordinary homogeneous degree remains unchanged.
-/

/-! Explicit polynomial overhead and linear bank layout for the concrete
seventeen-procedure bank assembler. -/
namespace ThreeSum.LightWeightedBankCoordinate

theorem time_bound (N L n : ℕ) : time N L n≤3000*(N+L+1)*(n+1) := by
  have hm := LightTernaryMetadata.time_bound (2*N) n
  have hp := LightTernaryPass.time_bound L n
  unfold time
  nlinarith only [hm,hp]

end ThreeSum.LightWeightedBankCoordinate

namespace ThreeSum.LightWeightedBankSweep

theorem time_bound (N L n : ℕ) : time N L n≤4000*(N+1)*(N+L+1)*(n+1) := by
  have hc := LightWeightedBankCoordinate.time_bound N L n
  have hm := Nat.mul_le_mul_left N hc
  unfold time
  nlinarith only [hm]

end ThreeSum.LightWeightedBankSweep

namespace ThreeSum.LightWeightedBankAssembly

theorem time_bound (N L n : ℕ) : time N L n≤20000*(N+1)*(N+L+1)*(n+1) := by
  have hs := LightWeightedBankSweep.time_bound N L n
  have hscale : n+1≤(N+1)*(N+L+1)*(n+1) := by
    have hpos : 1≤(N+1)*(N+L+1) := Nat.succ_le_of_lt (by positivity)
    simpa using Nat.mul_le_mul_right (n+1) hpos
  unfold time LightTernaryProduct.time
  nlinarith only [hs,hscale]

def keyBase (a n : ℕ) : ℕ := a+n
def powersBase (a n : ℕ) : ℕ := keyBase a n+4*n
def fBase (a n N : ℕ) : ℕ := powersBase a n+(2*N+1)
def gBase (a n N : ℕ) : ℕ := fBase a n N+(N+1)*n
def hBase (a n N : ℕ) : ℕ := gBase a n N+(N+1)*n
def space (a n N : ℕ) : ℕ :=hBase a n N+(N+1)*n

theorem space_eq (a n N : ℕ) : space a n N=a+(3*N+8)*n+2*N+1 := by
  unfold space hBase gBase fBase powersBase keyBase
  ring

theorem layout (a n N : ℕ) :
    a+n≤keyBase a n ∧ keyBase a n+4*n≤powersBase a n ∧
    powersBase a n+(2*N+1)≤fBase a n N ∧
    fBase a n N+(N+1)*n≤gBase a n N ∧
    gBase a n N+(N+1)*n≤hBase a n N ∧
    hBase a n N+(N+1)*n≤space a n N := by
  exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

def word (a n N V : ℕ) : ℕ :=space a n N+n+2^(2*N+1)+2*N+
  4*(4^N*V)+4*(4^N*valueBound N V)+valueBound N V+100

def depth (d N L : ℕ) : ℕ := d+2*N+L+6

theorem word_bounds (a n N V : ℕ) :
    space a n N≤word a n N V ∧ n+2^(2*N+1)+16≤word a n N V ∧
    2*N+3≤word a n N V ∧ 4*(4^N*V)+3≤word a n N V ∧
    valueBound N V≤word a n N V ∧ 4*(4^N*valueBound N V)+3≤word a n N V := by
  unfold word
  generalize 2^(2*N+1)=p
  generalize 4^N=q
  generalize valueBound N V=b
  omega

end ThreeSum.LightWeightedBankAssembly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


