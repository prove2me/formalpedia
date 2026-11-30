-- Prove2me | solution 1 for HsVirial.matroidParitySign_eq_neg_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:24:19.152722+00:00
-- url     : https://prove2.me/submissions/0df3114c-742f-4b50-8a30-4e3597d46342

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_60.hex_e6.Thm_HsVirial_matroidParitySign_succ


set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution (n : Nat) :
    matroidParitySign n = (-1 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [matroidParitySign_succ, ih, pow_succ]
      ring
end HsVirial
