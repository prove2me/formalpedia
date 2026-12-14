-- Prove2me | Definitions.hex_c0.hex_13.Def_WSubmissionWeightedGlobalLightTernaryTensorHeader
-- name    : WSubmissionWeightedGlobalLightTernaryTensorHeader
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T09:47:15.364776+00:00
-- url     : https://prove2.me/theorems/c013386a-3e85-5127-8b7b-4ba2b58a81cc
-- title:
--   W module Submission.Weighted.Global.LightTernaryTensorHeader
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_1e.hex_ae.Def_WSubmissionWeightedGlobalBank
import Definitions.hex_86.hex_b5.Def_WSubmissionWeightedGlobalLightTernaryTensorDriverSyntax
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from proof-factory/3sum-bound, commit
8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Global caller migration for weighted caches and the new rational type.
This source is a proof obligation until it has passed Lean checking.
-/

namespace ThreeSum.LightWeightedGlobalTensorHeader
open Light LightWeightedGlobalTensorDriver

theorem args_safe {lim : Limits} (σ : State) (config : ℕ)
    (hconfig : σ.loc 0=(config : ℤ))
    (hspace : config+106≤lim.space) (hw : (lim.space : ℤ)≤lim.word) :
    ∀ e∈countArgs, e.Safe lim σ := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have hi' : i<106 := List.mem_range.mp hi
  simp only [Expr.Safe,Expr.val,Op.eval,hconfig]
  have hix : (i : ℤ)≤lim.word := by
    have hh : (i : ℤ)≤lim.space := by exact_mod_cast (by omega : i≤lim.space)
    omega
  have haddr : (config : ℤ)+(i : ℤ)<lim.space := by exact_mod_cast (by omega : config+i<lim.space)
  have hnon : 0≤(config : ℤ)+(i : ℤ) := by positivity
  exact ⟨⟨trivial,hix,(abs_of_nonneg hnon).symm ▸ (by omega)⟩,hnon,haddr⟩

theorem args_values (σ : State) (config : ℕ) (vals : List ℤ)
    (hconfig : σ.loc 0=(config : ℤ)) (hlen : vals.length=106)
    (hread : ∀ i<106, σ.mem (config+i)=vals.getD i 0) :
    countArgs.map (·.val σ)=vals := by
  apply List.ext_getElem (by simp [countArgs,hlen])
  intro i hi hi'
  have hir : i<106 := by simpa [countArgs] using hi
  have hr := hread i hir
  simpa [countArgs,Expr.val,Op.eval,hconfig,List.getD,List.getElem?_eq_getElem hi'] using hr

@[simp] theorem args_cost : (countArgs.map Expr.cost).sum=424 := by
  simp [countArgs,List.map_map,Function.comp_def,M,v,k,Expr.cost,List.map_const,List.sum_replicate]

end ThreeSum.LightWeightedGlobalTensorHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


