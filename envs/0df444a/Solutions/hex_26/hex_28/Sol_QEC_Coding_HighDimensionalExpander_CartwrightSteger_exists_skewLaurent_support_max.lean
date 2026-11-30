-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.exists_skewLaurent_support_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T12:29:46.63344+00:00
-- url     : https://prove2.me/submissions/e0351a20-3a10-4635-835a-1f05df92f59e

import Definitions.hex_fd.hex_1b.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Integral_SkewRing
import Definitions.hex_8e.hex_94.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_Integral_SkewUnits
import Theorems.hex_f4.hex_7c.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_mem_skewLaurentIntSupport
import Theorems.hex_1d.hex_fd.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_skewLaurentIntSupport_nonempty
import Theorems.hex_31.hex_9c.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_constantUnitMatrix_val
import Theorems.hex_27.hex_69.Thm_QEC_Coding_HighDimensionalExpander_CartwrightSteger_skewLaurentMonomialUnit_val
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.constantUnitMatrix_val
attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.skewLaurentMonomialUnit_val


attribute [local simp] QEC.Coding.HighDimensionalExpander.CartwrightSteger.mem_skewLaurentIntSupport

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open Multiplicative SkewMonoidAlgebra
namespace QEC.Coding.HighDimensionalExpander.CartwrightSteger
theorem _root_.solution
    (P : BasePrime) (r : Rank)
    {f : CartwrightStegerSkewLaurentRing P r} (hf : f ≠ 0) :
    ∃ a : ℤ, Multiplicative.ofAdd a ∈ f.support ∧
      ∀ x, Multiplicative.ofAdd x ∈ f.support → x ≤ a := by
  let s := skewLaurentIntSupport P r f
  have hs : s.Nonempty := skewLaurentIntSupport_nonempty P r hf
  let a := s.max' hs
  refine ⟨a, ?_, ?_⟩
  · exact (mem_skewLaurentIntSupport P r f a).mp (s.max'_mem hs)
  · intro x hx
    exact s.le_max' x ((mem_skewLaurentIntSupport P r f x).mpr hx)
end QEC.Coding.HighDimensionalExpander.CartwrightSteger
