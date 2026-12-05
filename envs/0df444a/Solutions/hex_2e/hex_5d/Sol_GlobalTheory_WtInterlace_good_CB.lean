-- Prove2me | solution 1 for GlobalTheory.WtInterlace.good_CB
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:26.321567+00:00
-- url     : https://prove2.me/submissions/b64079ed-27fd-4b2b-a4fd-c5893cf23e47

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_3c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightsTopGrid
import Theorems.hex_96.hex_4c.Thm_GlobalTheory_WtInterlace_Good_union
import Theorems.hex_24.hex_82.Thm_GlobalTheory_WtInterlace_block_ge
import Theorems.hex_6c.hex_48.Thm_GlobalTheory_WtInterlace_block_succ_bot
import Theorems.hex_44.hex_67.Thm_GlobalTheory_WtInterlace_good_blocks
import Theorems.hex_27.hex_67.Thm_GlobalTheory_WtInterlace_good_pair

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlace
open Finset GlobalTheory.SignedHC
theorem solution (c a : ℚ) (n : ℕ) (ha : a < c - (n : ℚ) / 2) :
    Good (-1) 0 0 (TPar.block c n ∪ {a}) (TPar.block c (n + 1)) := by
  rw [block_succ_bot]
  have h := (good_blocks n c).union (good_pair ha) ?_ (le_refl _) (le_refl _) (by norm_num) (by norm_num)
  · rwa [add_zero] at h
  · intro x hx y hy
    simp only [mem_union, mem_singleton] at hy
    have : c - (n : ℚ) / 2 < x := by
      rcases mem_union.1 hx with hx | hx
      · have := block_ge hx; linarith
      · have := block_ge hx; linarith
    rcases hy with rfl | rfl <;> linarith
