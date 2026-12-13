-- Prove2me | Definitions.hex_2c.hex_68.Def_YuHalf_CB206
-- name    : YuHalf_CB206
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T02:28:05.503599+00:00
-- url     : https://prove2.me/theorems/2c68a37b-e196-5d38-af0d-b55b6b91ccc6

import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Ring

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.LinearCombination

import Mathlib.Tactic.FunProp

import Mathlib.Order.Interval.Set.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Fin.Basic

import Mathlib.Tactic.FinCases

import Mathlib.Tactic.SplitIfs

import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Algebra.SkewMonoidAlgebra.Basic

import Mathlib.Algebra.SkewMonoidAlgebra.Single

import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Erase

import Mathlib.Data.Finset.Filter

import Mathlib.Data.Finset.Image

import Mathlib.Data.Finset.Range

import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.Defs

import Mathlib.Data.Multiset.Basic

import Mathlib.Logic.Equiv.Defs

import Mathlib.Logic.Function.Basic

import Mathlib.MeasureTheory.Measure.MeasureSpace

import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Tactic.NormNum.BigOperators

import Mathlib.Tactic.IntervalCases

import Mathlib.Algebra.Algebra.Operations

import Mathlib.Algebra.EuclideanDomain.Basic

import Mathlib.Algebra.Group.Action.Equidecomp

import Mathlib.Algebra.Order.AbsoluteValue.Basic

import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

import Mathlib.Algebra.Order.Ring.Canonical

import Mathlib.Algebra.Ring.Submonoid.Pointwise

import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Real.Pi.Bounds

import Mathlib.CategoryTheory.Abelian.NonPreadditive

import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive

import Mathlib.Computability.Primrec.Basic

import Mathlib.Data.Int.Cast.Basic

import Mathlib.Data.Nat.Cast.Basic

import Mathlib.Data.Nat.Cast.Defs

import Mathlib.Data.Nat.Cast.Order.Basic

import Mathlib.Data.Nat.Cast.Order.Ring

import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.PFunctor.Multivariate.M

import Mathlib.MeasureTheory.Measure.Sub

import Mathlib.ModelTheory.PartialEquiv

import Mathlib.Order.Filter.Pointwise

import Mathlib.Order.SuccPred.Basic

import Mathlib.Order.SuccPred.WithBot

import Mathlib.RingTheory.FormalGroup.Basic

import Mathlib.SetTheory.Ordinal.Arithmetic

import Mathlib.SetTheory.Ordinal.Basic

import Mathlib.Algebra.Lie.Derivation.Basic

import Mathlib.AlgebraicGeometry.StructureSheaf

import Mathlib.Data.Finset.Insert

import Mathlib.Order.Defs.PartialOrder

import Mathlib.Order.Filter.Defs

import Mathlib.Order.Hom.Set

import Mathlib.Order.Interval.Finset.Basic

import Mathlib.Order.Interval.Set.Basic

import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Int.Bitwise

import Mathlib.Data.LawfulXor.Equiv

import Definitions.hex_b8.hex_ad.Def_YuHalf_CB207

import Definitions.hex_83.hex_8f.Def_YuHalf_CB202

import Definitions.hex_a4.hex_77.Def_YuHalf_CB203

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.Check2Eval

theorem c2_B13_sub_198 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  decide +kernel

theorem c2_B13_sub_199 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.lf 0) = true := by
  decide +kernel

theorem c2_B13_sub_200 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423279587830962868963325654335488, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  decide +kernel

theorem c2_B13_sub_201 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423279587830962868963325654335488, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  decide +kernel

theorem c2_B13_sub_202 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))) = true := by
  decide +kernel

theorem c2_B13_sub_203 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))))) = true := by
  decide +kernel

theorem c2_B13_sub_204 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423278374069439975875634249334784, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  decide +kernel

theorem c2_B13_sub_205 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423275946546394189700251439333376, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.lf 0) = true := by
  decide +kernel

theorem c2_B13_sub_206 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  decide +kernel

theorem c2_B13_sub_207 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  decide +kernel

theorem c2_B13_sub_208 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) (.spY (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3)))))) = true := by
  decide +kernel

theorem c2_B13_sub_209 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423282015354008655138708464336896, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) = true := by
  decide +kernel

theorem c2_B13_sub_210 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423280801592485762051017059336192, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.lf 0) = true := by
  decide +kernel

theorem c2_B13_sub_211 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.spY (.lf 0) (.spX (.lf 1) (.spY (.lf 0) (.spX (.lf 1) (.lf 1)))))) = true := by
  decide +kernel

theorem c2_B13_sub_212 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423283835996292994770245571837952, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spY (.spX (.lf 3) (.spX (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3)))))) = true := by
  decide +kernel

theorem c2_B13_sub_213 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423283835996292994770245571837952, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.lf 1) (.spX (.lf 1) (.spY (.spX (.lf 1) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.lf 1) (.lf 1)) (.spX (.spY (.lf 1) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))))) = true := by
  decide +kernel

theorem c2_B13_sub_214 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423283229115531548226399869337600, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.lf 0) = true := by
  decide +kernel

theorem c2_B13_sub_215 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423284746317435164586014125588480, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  decide +kernel

theorem c2_B13_sub_216 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423284746317435164586014125588480, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  decide +kernel

theorem c2_B13_sub_217 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.lf 3) (.spY (.lf 3) (.lf 3))) (.spX (.lf 3) (.lf 3))))))) = true := by
  decide +kernel

theorem c2_B13_sub_218 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423284442877054441314091274338304, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.lf 0) = true := by
  decide +kernel

theorem c2_B13_sub_219 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1)) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.spY (.lf 3) (.lf 3)) (.spY (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))))) (.spY (.spX (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.spX (.lf 3) (.lf 3)))))))) = true := by
  decide +kernel

theorem c2_B13_sub_220 :
    evalC2Tree fn4b_B13 ⟨6277101735386680763835789423285353198196611129859828088832, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423285049757815887857936976838656, 0, true⟩ ⟨6277101735386680763835789423285656638577334401782679339008, 0, true⟩ ⟨6277101735386680763835789423211508981984297264837321394486, 0, true⟩ ⟨6277101735386680763835789423211627824228068661343711710413, 0, true⟩
      (.spY (.lf 0) (.spX (.spY (.lf 1) (.spX (.spY (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))))) (.spY (.spX (.spY (.lf 3) (.lf 3)) (.spY (.spX (.lf 3) (.lf 3)) (.lf 3))) (.spX (.lf 3) (.spY (.lf 3) (.lf 3))))) (.spY (.lf 1) (.spY (.spX (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3))) (.lf 1)) (.spX (.spY (.spX (.lf 3) (.lf 3)) (.lf 3)) (.spY (.spX (.lf 3) (.lf 1)) (.spX (.lf 3) (.lf 3)))))))) (.lf 1))) = true := by
  decide +kernel

end YuHalf.Cert.Data

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# The asymmetric splitting `G` ((M) Section 9.1 and Lemma 9.2)

Properties of `ψ(x) = D(x) - 1` ((M) Sec. 9.1, l. 2162-2167), the correlation parameter conversions
`r = D(ρ)`, `s = √(1-ρ²) = r² - 1`, `δ = (1-ρ)/2`, `ρ = rhoOf r` ((M) (9.2), l. 2184-2196), and
(M) Lemma 9.2 (a)-(d) (l. 2230-2276):

* (a) `λ(h) ≥ L_G + U_G = 207/500 > 0` for `h ∈ [0, 1]`, and `G` is continuous on `[0, 1]`;
* (b) `G(p) ≥ 0` on `[0, 1]` and `G(0) = G(1) = 0`;
* (c) `G(p) + G(1 - p) = 2 ψ(2p - 1)` for `p ∈ [0, 1]`;
* (d) endpoint factorizations (9.5)-(9.7) for `y ∈ [0, 1]`:
  `G(y²) = y² N(y)`, `G(y²) = g₀ y² - y³ M(y)`, `G(1 - y²) = y R(y)`, with denominators `1 + c ≥ 1` and
  `1 + h λ(h) ≥ 1`.

Paper reference: `refs/M/qstability_below_one_v6.txt` lines 2152-2281.
-/

namespace QStab.Sec9

/-! ## Properties of `ψ = D - 1` ((M) Sec. 9.1, l. 2162-2167) -/

/-- `ψ(-x) = ψ(x)` ((M) l. 2164). -/
theorem psi_neg (x : ℝ) : psi (-x) = psi x := by
  simp only [psi, D_neg]

/-- `ψ(|x|) = ψ(x)` ((M) l. 2164). -/
theorem psi_abs (x : ℝ) : psi |x| = psi x := by
  simp only [psi, D_abs]

/-- `ψ(1) = 0` ((M) l. 2164). -/
theorem psi_one : psi 1 = 0 := by
  norm_num [psi, Spec.D]

/-- `ψ(-1) = 0` ((M) l. 2164). -/
theorem psi_neg_one : psi (-1) = 0 := by
  norm_num [psi, Spec.D]

/-- `ψ(x) ≥ 0` for `x ∈ [-1, 1]` ((M) l. 2164). -/
theorem psi_nonneg (x : ℝ) : 0 ≤ psi x := by
  unfold psi Spec.D
  have : (1 : ℝ) ≤ 1 + Real.sqrt (1 - x ^ 2) := by linarith [Real.sqrt_nonneg (1 - x ^ 2)]
  linarith [Real.one_le_sqrt.mpr this]

/-- `ψ(x) > 0` for `|x| < 1` ((M) l. 2164, 2434). -/
theorem psi_pos {x : ℝ} (hx : |x| < 1) : 0 < psi x := by
  unfold psi Spec.D
  have hx2 : x ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by linarith)
  have : Real.sqrt 1 < Real.sqrt (1 + Real.sqrt (1 - x ^ 2)) :=
    Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [Real.sqrt_one] at this
  linarith

/-- `ψ` is strictly concave on `[-1, 1]` because `D` is ((M) l. 2164). -/
theorem psi_strictConcaveOn : StrictConcaveOn ℝ (Set.Icc (-1) 1) psi := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have h := D_strictConcaveOn.2 hx hy hxy ha hb hab
  simp only [psi, smul_eq_mul] at h ⊢
  linarith

/-- `ψ` is concave on `[-1, 1]` ((M) l. 2164). -/
theorem psi_concaveOn : ConcaveOn ℝ (Set.Icc (-1) 1) psi :=
  psi_strictConcaveOn.concaveOn

/-- With `p = (1 + x)/2 ∈ [0, 1]`, `ψ(2p - 1) = √p + √(1 - p) - 1` ((M) l. 2165-2167). -/
theorem psi_two_mul_sub_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psi (2 * p - 1) = Real.sqrt p + Real.sqrt (1 - p) - 1 := by
  unfold psi
  rw [D_eq_add_sqrt (abs_le.mpr ⟨by linarith, by linarith⟩)]
  have e1 : (1 + (2 * p - 1)) / 2 = p := by ring
  have e2 : (1 - (2 * p - 1)) / 2 = 1 - p := by ring
  rw [e1, e2]

/-! ## Correlation conversions ((M) (9.2), l. 2184-2196) -/

/-- `(D(ρ))² - 1 = √(1 - ρ²)` for `|ρ| ≤ 1` ((M) (9.2), l. 2188-2191). -/
theorem sq_D_sub_one (ρ : ℝ) : (Spec.D ρ) ^ 2 - 1 = Real.sqrt (1 - ρ ^ 2) := by
  unfold Spec.D
  have : 0 ≤ 1 + Real.sqrt (1 - ρ ^ 2) := by positivity
  rw [Real.sq_sqrt this]
  ring

/-- `4δ(1 - δ) = 1 - ρ²` for `δ = (1 - ρ)/2` ((M) (9.2), l. 2191). -/
theorem four_delta_mul_one_sub (ρ : ℝ) :
    4 * ((1 - ρ) / 2) * (1 - (1 - ρ) / 2) = 1 - ρ ^ 2 := by
  ring

/-- `D(rhoOf r) = r` for `1 ≤ r ≤ √2` ((M) (9.2), l. 2184-2194). -/
theorem D_rhoOf {r : ℝ} (hr0 : 1 ≤ r) (hr1 : r ≤ Real.sqrt 2) : Spec.D (rhoOf r) = r := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_le : r ^ 2 ≤ 2 := by
    have := pow_le_pow_left₀ (by linarith) hr1 2
    linarith
  have hr2_ge : 1 ≤ r ^ 2 := by nlinarith
  have hsub0 : 0 ≤ r ^ 2 - 1 := by linarith
  have hsub1 : (r ^ 2 - 1) ^ 2 ≤ 1 := by nlinarith
  unfold Spec.D rhoOf
  rw [Real.sq_sqrt (by linarith), show 1 - (1 - (r ^ 2 - 1) ^ 2) = (r ^ 2 - 1) ^ 2 by ring,
    Real.sqrt_sq hsub0, show 1 + (r ^ 2 - 1) = r ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- `rhoOf (D ρ) = ρ` for `0 ≤ ρ ≤ 1` ((M) (9.2), l. 2184-2194). -/
theorem rhoOf_D {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : rhoOf (Spec.D ρ) = ρ := by
  unfold rhoOf
  rw [sq_D_sub_one, Real.sq_sqrt (by nlinarith), show 1 - (1 - ρ ^ 2) = ρ ^ 2 by ring,
    Real.sqrt_sq hρ0]

/-- For `1 < r < √2`, `0 < rhoOf r < 1` ((M) l. 2194). -/
theorem rhoOf_mem_Ioo {r : ℝ} (hr0 : 1 < r) (hr1 : r < Real.sqrt 2) :
    0 < rhoOf r ∧ rhoOf r < 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2_lt : r ^ 2 < 2 := by
    have := pow_lt_pow_left₀ hr1 (by linarith) (by decide : 2 ≠ 0)
    linarith
  have hr2_gt : 1 < r ^ 2 := by nlinarith
  have hsq_pos : 0 < (r ^ 2 - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hsq_lt : (r ^ 2 - 1) ^ 2 < 1 := by nlinarith
  unfold rhoOf
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  calc Real.sqrt (1 - (r ^ 2 - 1) ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    _ = 1 := Real.sqrt_one

/-! ## (M) Lemma 9.2 (a)-(d): properties of the splitting `G` (l. 2230-2276) -/

/-- `0 ≤ h(p)` for all `p` ((M) l. 2226). -/
theorem hfun_nonneg (p : ℝ) : 0 ≤ hfun p := by
  unfold hfun; positivity

/-- `h(p) ≤ 1` for `p ∈ [0, 1]` ((M) l. 2226, 2247). -/
theorem hfun_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : hfun p ≤ 1 := by
  have _ := And.intro hp0 hp1
  unfold hfun
  have hle : Real.sqrt (p * (1 - p)) ≤ 1 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith [sq_nonneg (2 * p - 1)]
  linarith

/-- `h(1 - p) = h(p)` ((M) l. 2251). -/
theorem hfun_symm (p : ℝ) : hfun (1 - p) = hfun p := by
  unfold hfun
  congr 2
  ring

/-- (M) Lemma 9.2(a) (l. 2230, 2247): `λ(h) ≥ L_G + U_G = 207/500 > 0` for `h ∈ [0, 1]`. -/
theorem lam_ge {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : (LG : ℝ) + (UG : ℝ) ≤ lam h := by
  have _ := hh0
  unfold lam LG UG VG
  push_cast
  nlinarith [sq_nonneg h]

/-- (M) Lemma 9.2(a) (l. 2230): `λ(h) > 0` for `h ∈ [0, 1]`. -/
theorem lam_pos {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) : 0 < lam h := by
  have := lam_ge hh0 hh1
  unfold LG UG at this
  push_cast at this
  linarith

/-- Denominator bound `1 ≤ 1 + h(p) λ(h(p))` for `p ∈ [0, 1]` ((M) l. 2249, 2274). -/
theorem one_le_one_add_hfun_lam {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 ≤ 1 + hfun p * lam (hfun p) := by
  have hh0 := hfun_nonneg p
  have hh1 := hfun_le_one hp0 hp1
  have hlam := (lam_pos hh0 hh1).le
  nlinarith

/-- (M) Lemma 9.2(a) (l. 2230-2231): `G` is continuous on `[0, 1]`. -/
theorem continuousOn_G : ContinuousOn G (Set.Icc 0 1) := by
  have hpsi : Continuous (fun p : ℝ => psi (2 * p - 1)) := by
    unfold psi Spec.D; fun_prop
  have hh : Continuous hfun := by
    unfold hfun; fun_prop
  have hlam : Continuous (fun p : ℝ => lam (hfun p)) := by
    unfold lam; fun_prop
  have hnum : Continuous (fun p : ℝ => 2 * p + hfun p * lam (hfun p)) := by fun_prop
  have hden : Continuous (fun p : ℝ => 1 + hfun p * lam (hfun p)) := by fun_prop
  exact hpsi.continuousOn.mul (hnum.continuousOn.div hden.continuousOn
    fun p hp => by linarith [one_le_one_add_hfun_lam hp.1 hp.2])

/-- (M) Lemma 9.2(b) (l. 2232, 2249-2250): `G(p) ≥ 0` for `p ∈ [0, 1]`. -/
theorem G_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ G p := by
  unfold G
  have hpsi := psi_nonneg (2 * p - 1)
  have hh0 := hfun_nonneg p
  have hh1 := hfun_le_one hp0 hp1
  have hlam := (lam_pos hh0 hh1).le
  positivity

/-- (M) Lemma 9.2(b) (l. 2232): `G(0) = 0`. -/
theorem G_zero : G 0 = 0 := by
  unfold G hfun
  simp [psi_neg_one]

/-- (M) Lemma 9.2(b) (l. 2232): `G(1) = 0`. -/
theorem G_one : G 1 = 0 := by
  unfold G hfun
  norm_num [psi_one]

/-- (M) Lemma 9.2(c) (l. 2233, 2251-2253): `G(p) + G(1 - p) = 2 ψ(2p - 1)` for `p ∈ [0, 1]`. -/
theorem G_add_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    G p + G (1 - p) = 2 * psi (2 * p - 1) := by
  have hden : 0 < 1 + hfun p * lam (hfun p) := by linarith [one_le_one_add_hfun_lam hp0 hp1]
  have hpsi : psi (2 * (1 - p) - 1) = psi (2 * p - 1) := by
    rw [show 2 * (1 - p) - 1 = -(2 * p - 1) by ring, psi_neg]
  unfold G
  rw [hfun_symm, hpsi]
  field_simp [hden.ne']
  ring

private lemma hfun_sq_eq_hy {y : ℝ} (hy0 : 0 ≤ y) : hfun (y ^ 2) = hy y := by
  unfold hfun hy cy
  rw [Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy0, mul_assoc]

private lemma psi_sq_eq {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    psi (2 * y ^ 2 - 1) = y * ay y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  rw [psi_two_mul_sub_one (sq_nonneg y) hy2, Real.sqrt_sq hy0]
  unfold ay
  have hc0 : 0 ≤ cy y := Real.sqrt_nonneg _
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h1c : 1 + cy y ≠ 0 := by positivity
  change y + cy y - 1 = y * (1 - y / (1 + cy y))
  field_simp [h1c]
  linear_combination hc2

/-- (M) Lemma 9.2(d) (9.5) (l. 2236-2237, 2254-2256): `G(y²) = y² N(y)` for `y ∈ [0, 1]`. -/
theorem G_sq_eq_N {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G (y ^ 2) = y ^ 2 * Nfun y := by
  unfold G Nfun etay
  rw [psi_sq_eq hy0 hy1, hfun_sq_eq_hy hy0]
  unfold hy
  ring

/-- (M) Lemma 9.2(d) (l. 2256-2270): `2 L_G - N(y) = y M(y)` for `y ∈ [0, 1]`. -/
theorem two_LG_sub_N_eq_M {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    2 * (LG : ℝ) - Nfun y = y * Mfun y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hc0 : 0 ≤ cy y := Real.sqrt_nonneg _
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h1c : 1 + cy y ≠ 0 := by positivity
  have hden : 1 + hy y * lam (hy y) ≠ 0 := by
    rw [← hfun_sq_eq_hy hy0]
    linarith [one_le_one_add_hfun_lam (sq_nonneg y) hy2]
  have heta : (1 + hy y * lam (hy y)) * etay y = 1 :=
    mul_one_div_cancel hden
  have hcy : 1 - cy y = y ^ 2 / (1 + cy y) := by
    rw [eq_div_iff h1c]; linear_combination -hc2
  unfold Nfun Mfun ay lam hy
  unfold hy lam at heta
  linear_combination -(2 * (LG : ℝ)) * heta + (2 * (LG : ℝ) * etay y) * hcy

/-- (M) Lemma 9.2(d) (9.6) (l. 2238-2243, 2256-2270): `G(y²) = g₀ y² - y³ M(y)` for `y ∈ [0, 1]`. -/
theorem G_sq_eq_M {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G (y ^ 2) = (g0 : ℝ) * y ^ 2 - y ^ 3 * Mfun y := by
  rw [G_sq_eq_N hy0 hy1]
  have h := two_LG_sub_N_eq_M hy0 hy1
  have hg : (g0 : ℝ) = 2 * (LG : ℝ) := by unfold g0 LG; push_cast; ring
  rw [hg]
  linear_combination -y ^ 2 * h

/-- (M) Lemma 9.2(d) (9.7) (l. 2244, 2271-2272): `G(1 - y²) = y R(y)` for `y ∈ [0, 1]`. -/
theorem G_one_sub_sq_eq_R {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    G (1 - y ^ 2) = y * Rfun y := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hc2 : cy y ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have hpsi : psi (2 * (1 - y ^ 2) - 1) = y * ay y := by
    rw [show 2 * (1 - y ^ 2) - 1 = -(2 * y ^ 2 - 1) by ring, psi_neg, psi_sq_eq hy0 hy1]
  have hh : hfun (1 - y ^ 2) = hy y := by rw [hfun_symm, hfun_sq_eq_hy hy0]
  unfold G Rfun etay
  rw [hpsi, hh, ← hc2]
  unfold hy
  ring

/-- (M) Lemma 9.2(d) (l. 2245-2246, 2274-2275): denominators `1 + c(y) ≥ 1` and
`1 + h(y) λ(h(y)) ≥ 1` for `y ∈ [0, 1]`. -/
theorem denom_ge_one {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    1 ≤ 1 + cy y ∧ 1 ≤ 1 + hy y * lam (hy y) := by
  refine ⟨by unfold cy; linarith [Real.sqrt_nonneg (1 - y ^ 2)], ?_⟩
  rw [← hfun_sq_eq_hy hy0]
  exact one_le_one_add_hfun_lam (sq_nonneg y) (by nlinarith)

end QStab.Sec9

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Scalar conditions (S1)-(S6) and reductions for (S3) and (S4) ((M) Section 9.4, Lemmas 9.5, 9.9, 9.11)

This file defines the cell-level scalar hypotheses (S1)-(S6) of (M) Lemma 9.5 (l. 2384-2421), polynomial
divided-difference identities for the profile `B̂` ((M) (9.9)-(9.11), l. 2317-2348), the endpoint reduction
of closure (M) Lemma 9.9 (l. 2950-2968), and the seven-function reduction of the three-coordinate base case
(M) Lemma 9.11 (l. 3051-3078).

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 2312-2421, 2949-2978, 3050-3079.
* `refs/check/corrections_and_improvements.tex` lines 440-488 (Proposition `induction`).
* `refs/check/programs/induction.py` lines 320-396.
-/

namespace QStab.Sec9

universe u

/-! ## Cell parameter sanity (`induction.py` l. 384-388) -/

/-- Basic parameter inequalities of a cell (`induction.py`, `linkage`, l. 384, 388):
`1 < r₀ < r₁ < 7/5`, `0 < α < 1`, `Λ > 0`, `μ > 0`, and `0 < d₀ < d₁ < 1/2`. -/
def CellSane (c : Cell) : Prop :=
  1 < c.r0 ∧ c.r0 < c.r1 ∧ c.r1 < 7 / 5 ∧
    0 < c.alpha ∧ c.alpha < 1 ∧ 0 < c.Lam ∧ 0 < c.mu ∧
    0 < c.d0 ∧ c.d0 < c.d1 ∧ c.d1 < 1 / 2

/-! ## Profile identities ((M) (9.9)-(9.11), l. 2317-2346, 2511-2518) -/

/-- `P̂(0) = 1` ((M) (9.9), l. 2318). -/
theorem Phat_zero (c : Cell) : Phat c 0 = 1 := by
  unfold Phat
  simp

/-- `B̂(0) = 1` ((M) l. 2321). -/
theorem Bhat_zero (c : Cell) : Bhat c 0 = 1 := by
  unfold Bhat
  rw [Phat_zero]
  ring

/-- `B̂(1) = 0` ((M) l. 2321). -/
theorem Bhat_one (c : Cell) : Bhat c 1 = 0 := by
  unfold Bhat
  ring

/-- `B̂(-1) = 0` ((M) l. 2321). -/
theorem Bhat_neg_one (c : Cell) : Bhat c (-1) = 0 := by
  unfold Bhat
  ring

/-- `B̂(m) = Σ_{k=0}^{14} b_k m^k` ((M) l. 2338). -/
theorem Bhat_eq_polyEval (c : Cell) (m : ℝ) :
    Bhat c m = polyEval (fun k => (bcoef c k : ℝ)) 14 m := by
  have hp : ∀ j : Fin 12, ((c.coef j : ℝ) / 10 ^ 9) * m ^ (j.val + 1) =
      (pcoef c (j.val + 1) : ℝ) * m ^ (j.val + 1) := by
    intro j
    congr 1
    unfold pcoef
    have hj1 : j.val + 1 ≠ 0 := by omega
    have hj2 : j.val + 1 ≤ 12 := by omega
    rw [if_neg hj1, dif_pos hj2]
    have hfin : (⟨j.val + 1 - 1, by omega⟩ : Fin 12) = j := by ext; simp
    rw [hfin]
    push_cast
    rfl
  unfold Bhat Phat polyEval
  simp_rw [hp]
  rw [Fin.sum_univ_eq_sum_range (fun k => (pcoef c (k + 1) : ℝ) * m ^ (k + 1)) 12]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  unfold bcoef
  have hp0 : pcoef c 0 = 1 := rfl
  have hp13 : pcoef c 13 = 0 := rfl
  have hp14 : pcoef c 14 = 0 := rfl
  norm_num [hp0, hp13, hp14]
  ring

private lemma pow_add_and_sub_term (k j : ℕ) (m x : ℝ) :
    x ^ j * m ^ (k - j) * (k.choose j : ℝ) =
      (if j = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ j else 0) +
      x * (if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) ∧
    (-x) ^ j * m ^ (k - j) * (k.choose j : ℝ) =
      (if j = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ j else 0) -
      x * (if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) := by
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · have hj0 : j ≠ 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · have hj2 : 2 ≤ j := by omega
      have heven : Even j := Nat.even_iff.mpr hmod
      have hxpow : x ^ j = x ^ 2 * x ^ (j - 2) := by
        conv_lhs => rw [show j = 2 + (j - 2) by omega, pow_add]
      have hnxpow : (-x) ^ j = x ^ 2 * x ^ (j - 2) := by
        rw [heven.neg_pow, hxpow]
      simp only [hj0, hmod, hj2, true_and, if_true, if_false, zero_ne_one, mul_zero, zero_add, sub_zero]
      exact ⟨by rw [hxpow]; ring, by rw [hnxpow]; ring⟩
    · have hodd : Odd j := Nat.odd_iff.mpr hmod
      have hxpow : x ^ j = x * x ^ (j - 1) := by
        conv_lhs => rw [show j = 1 + (j - 1) by omega, pow_add, pow_one]
      have hnxpow : (-x) ^ j = -(x * x ^ (j - 1)) := by
        rw [hodd.neg_pow, hxpow]
      simp only [hj0, hmod, one_ne_zero, and_false, if_true, if_false, mul_zero, add_zero, zero_add, zero_sub]
      exact ⟨by rw [hxpow]; ring, by rw [hnxpow]; ring⟩

private lemma pow_add_and_sub (k : ℕ) (m x : ℝ) :
    (m + x) ^ k = m ^ k +
      x * (∑ j ∈ Finset.range (k + 1),
        if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (∑ j ∈ Finset.range (k + 1),
        if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) ∧
    (m - x) ^ k = m ^ k -
      x * (∑ j ∈ Finset.range (k + 1),
        if j % 2 = 1 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 1) else 0) +
      x ^ 2 * (∑ j ∈ Finset.range (k + 1),
        if 2 ≤ j ∧ j % 2 = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ (j - 2) else 0) := by
  have hm0 : m ^ k = ∑ j ∈ Finset.range (k + 1),
      if j = 0 then (k.choose j : ℝ) * m ^ (k - j) * x ^ j else 0 := by
    rw [Finset.sum_ite_eq' (Finset.range (k + 1)) 0]
    simp
  have h1 : m + x = x + m := add_comm m x
  have h2 : m - x = -x + m := by ring
  refine ⟨?_, ?_⟩
  · rw [h1, add_pow x m k, hm0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (pow_add_and_sub_term k j m x).1
  · rw [h2, add_pow (-x) m k, hm0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (pow_add_and_sub_term k j m x).2

/-- Divided-difference expansion of a polynomial `P(m) = Σ_{k=0}^n b_k m^k` at `m ± x`
((M) (9.10)-(9.11), l. 2328-2346). -/
theorem polyEval_add_and_sub (b : ℕ → ℝ) (n : ℕ) (m x : ℝ) :
    polyEval b n (m + x) = polyEval b n m + x * ddC b n m x - x ^ 2 * ddA b n m x ∧
      polyEval b n (m - x) = polyEval b n m - x * ddC b n m x - x ^ 2 * ddA b n m x := by
  refine ⟨?_, ?_⟩
  · unfold polyEval ddC ddA
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(pow_add_and_sub k m x).1]; ring
  · unfold polyEval ddC ddA
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(pow_add_and_sub k m x).2]; ring

/-- `B̂(m + x) = B̂(m) + x C(m, x) - x² A(m, x)` ((M) (9.10)-(9.11), l. 2328-2346). -/
theorem Bhat_add (c : Cell) (m x : ℝ) :
    Bhat c (m + x) = Bhat c m + x * Cc c m x - x ^ 2 * Ac c m x := by
  rw [Bhat_eq_polyEval c (m + x), Bhat_eq_polyEval c m]
  exact (polyEval_add_and_sub (fun k => (bcoef c k : ℝ)) 14 m x).1

/-- `B̂(m - x) = B̂(m) - x C(m, x) - x² A(m, x)` ((M) (9.10)-(9.11), l. 2328-2346). -/
theorem Bhat_sub (c : Cell) (m x : ℝ) :
    Bhat c (m - x) = Bhat c m - x * Cc c m x - x ^ 2 * Ac c m x := by
  rw [Bhat_eq_polyEval c (m - x), Bhat_eq_polyEval c m]
  exact (polyEval_add_and_sub (fun k => (bcoef c k : ℝ)) 14 m x).2

/-- `(B̂(m + x) + B̂(m - x)) / 2 = B̂(m) - x² A(m, x)` ((M) l. 2511-2514). -/
theorem Bhat_avg (c : Cell) (m x : ℝ) :
    (Bhat c (m + x) + Bhat c (m - x)) / 2 = Bhat c m - x ^ 2 * Ac c m x := by
  rw [Bhat_add, Bhat_sub]
  ring

/-- `B̂(m + x) - B̂(m - x) = 2 x C(m, x)` ((M) (9.10), l. 2328-2335). -/
theorem Bhat_diff (c : Cell) (m x : ℝ) :
    Bhat c (m + x) - Bhat c (m - x) = 2 * x * Cc c m x := by
  rw [Bhat_add, Bhat_sub]
  ring

/-- `α B̂(m + x) + (1 - α) B̂(m - x) = B̂(m) - x² A(m, x) + (2α - 1) x C(m, x)` ((M) l. 2516-2518). -/
theorem Bhat_weighted (c : Cell) (m x : ℝ) :
    (c.alpha : ℝ) * Bhat c (m + x) + (1 - (c.alpha : ℝ)) * Bhat c (m - x) =
      Bhat c m - x ^ 2 * Ac c m x + (2 * (c.alpha : ℝ) - 1) * x * Cc c m x := by
  rw [Bhat_add, Bhat_sub]
  ring

/-! ## Scalar conditions (S1)-(S6) of (M) Lemma 9.5 (l. 2384-2421) -/

/-- **(S1) Pair inequality** ((M) Lemma 9.5 (S1), (9.13), l. 2385-2389):
for all `δ ∈ [d₀, d₁]` and `0 ≤ p₀ < p₁ ≤ 1`, with `s² = 4δ(1 - δ)`,
`D > 0` and `D(S + Λ D) > μ s² w²`. -/
def PairInequality (c : Cell) : Prop :=
  ∀ (δ p0 p1 : ℝ), (c.d0 : ℝ) ≤ δ → δ ≤ (c.d1 : ℝ) → 0 ≤ p0 → p0 < p1 → p1 ≤ 1 →
    0 < pairD δ p0 p1 ∧
      4 * δ * (1 - δ) * (c.mu : ℝ) * pairW p0 p1 ^ 2 <
        pairD δ p0 p1 * (pairS (c.alpha : ℝ) p0 p1 + (c.Lam : ℝ) * pairD δ p0 p1)

/-- **(S2) Profile positivity** ((M) Lemma 9.5 (S2), l. 2391-2392):
`P̂(m) > 0` on `[-1, 1]`. -/
def ProfilePos (c : Cell) : Prop :=
  ∀ m : ℝ, -1 ≤ m → m ≤ 1 → 0 < Phat c m

/-- From (S2), `B̂(m) = (1 - m²) P̂(m) ≥ 0` on `[-1, 1]` ((M) Lemma 9.5 (S2), l. 2391-2392). -/
theorem Bhat_nonneg {c : Cell} (hP : ProfilePos c) {m : ℝ} (hm0 : -1 ≤ m) (hm1 : m ≤ 1) :
    0 ≤ Bhat c m := by
  unfold Bhat
  have hm2 : 0 ≤ 1 - m ^ 2 := by nlinarith
  exact mul_nonneg hm2 (hP m hm0 hm1).le

/-- **(S3) Closure** ((M) Lemma 9.5 (S3), (9.14), l. 2393-2399):
for all `r ∈ [r₀, r₁]` and `(m, x) ∈ Ω`,
`A [B̂(m) + (2α - 1) x C + (Λ - 1) x² A] ≤ μ (1 + r)² (1 - ((r - 1)/L_G) C)²`. -/
def Closure (c : Cell) : Prop :=
  ∀ (r m x : ℝ), (c.r0 : ℝ) ≤ r → r ≤ (c.r1 : ℝ) → InOmega m x →
    closureLHS c m x ≤ closureRHS c r m x

/-- **(S4) Base case** ((M) Lemma 9.5 (S4), (9.15), l. 2401-2408):
for every `ρ` in the cell `c` and every increasing Boolean `f` with at most three active coordinates,
`E G((1 + T_ρ f)/2) ≥ ψ(ρ) B̂(E f)`, with strict inequality unless `f` is constant or a dictator. -/
def BaseCase (c : Cell) : Prop :=
  ∀ {ι : Type u} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (ρ : ℝ),
    InCell c ρ → IsBoolean f → Monotone f → (activeSet f).card ≤ 3 →
      psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) ∧
        (¬ IsConst f → ¬ IsDictator f →
          psi ρ * Bhat c (E f) < E (fun x => G ((1 + T ρ f x) / 2)))

/-- **(S5) Root monotonicity** ((M) Lemma 9.5 (S5), (9.16), l. 2409-2413):
for every `s ∈ [0, r₁² - 1]`, `1 - max(α, 1 - α)/Λ - (s / L_G) √(μ / Λ) > 0`. -/
def RootMono (c : Cell) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ (c.r1 : ℝ) ^ 2 - 1 →
    0 < 1 - max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) / (c.Lam : ℝ) -
      (s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))

/-- **(S6) Cell linkage** ((M) Lemma 9.5 (S6), l. 2415-2419):
if `ρ` lies in the cell `c`, then `δ = (1 - ρ)/2 ∈ [d₀, d₁]`. -/
def LinkageCell (c : Cell) : Prop :=
  ∀ ρ : ℝ, InCell c ρ → (c.d0 : ℝ) ≤ (1 - ρ) / 2 ∧ (1 - ρ) / 2 ≤ (c.d1 : ℝ)

/-- All scalar hypotheses of (M) Lemma 9.5 for the cell `c` (l. 2384-2421). -/
structure CellConds (c : Cell) : Prop where
  /-- parameter sanity -/
  sane : CellSane c
  /-- (S1) pair inequality -/
  s1 : PairInequality c
  /-- (S2) profile positivity -/
  s2 : ProfilePos c
  /-- (S3) closure -/
  s3 : Closure c
  /-- (S4) three-coordinate base case -/
  s4 : BaseCase.{u} c
  /-- (S5) root monotonicity -/
  s5 : RootMono c
  /-- (S6) δ-range linkage -/
  s6 : LinkageCell c

/-! ## Endpoint reduction of (S3) ((M) Lemma 9.9, l. 2950-2968) -/

/-- The polynomial endpoint conditions of (M) Lemma 9.9 (l. 2950-2956) on `Ω`:
`J₁(m, x) > 0`, `V₀(m, x) > 0`, and `V₁(m, x) > 0`. -/
def ClosureEndpoints (c : Cell) : Prop :=
  ∀ (m x : ℝ), InOmega m x →
    0 < J1 c m x ∧ 0 < Vend c (c.r0 : ℝ) m x ∧ 0 < Vend c (c.r1 : ℝ) m x

/-- (M) Lemma 9.9 (l. 2950-2968): if `J₁ > 0`, `V₀ > 0`, `V₁ > 0` on `Ω`, then the closure inequality (9.14)
holds for every `r ∈ [r₀, r₁]` and `(m, x) ∈ Ω`. -/
theorem closure_of_endpoints {c : Cell} (hs : CellSane c) (he : ClosureEndpoints c) :
    Closure c := by
  obtain ⟨hr0, hr01, _, _, _, _, hmu, _, _, _⟩ := hs
  have hr0R : (1 : ℝ) < (c.r0 : ℝ) := by exact_mod_cast hr0
  have hr01R : (c.r0 : ℝ) < (c.r1 : ℝ) := by exact_mod_cast hr01
  have hmuR : (0 : ℝ) < (c.mu : ℝ) := by exact_mod_cast hmu
  intro r m x hrr0 hrr1 hΩ
  obtain ⟨hJ1, hV0, hV1⟩ := he m x hΩ
  unfold Vend at hV0 hV1
  unfold J1 at hJ1
  set r0 := (c.r0 : ℝ)
  set r1 := (c.r1 : ℝ)
  set C := Cc c m x
  set γ : ℝ → ℝ := fun u => (1 + u) * (1 - (u - 1) / (LG : ℝ) * C)
  have hdiff_sq : 0 < r1 ^ 2 - r0 ^ 2 := by nlinarith
  set t := (r ^ 2 - r0 ^ 2) / (r1 ^ 2 - r0 ^ 2)
  have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hdiff_sq.le
  have ht1 : 0 ≤ 1 - t := by
    have e : 1 - t = (r1 ^ 2 - r ^ 2) / (r1 ^ 2 - r0 ^ 2) := by
      dsimp [t]; field_simp [hdiff_sq.ne']; ring
    rw [e]
    exact div_nonneg (by nlinarith) hdiff_sq.le
  have hconv_sq : (1 - t) * r0 ^ 2 + t * r1 ^ 2 = r ^ 2 := by
    dsimp [t]; field_simp [hdiff_sq.ne']; ring
  have hconv_r : (1 - t) * r0 + t * r1 ≤ r := by
    have hsq : ((1 - t) * r0 + t * r1) ^ 2 ≤ r ^ 2 := by
      have e : r ^ 2 - ((1 - t) * r0 + t * r1) ^ 2 = (1 - t) * t * (r1 - r0) ^ 2 := by
        linear_combination -hconv_sq
      have hnn : 0 ≤ (1 - t) * t * (r1 - r0) ^ 2 := by positivity
      linarith
    nlinarith
  have hγ_conc : (1 - t) * γ r0 + t * γ r1 ≤ γ r := by
    have e : γ r - ((1 - t) * γ r0 + t * γ r1) =
        (r - ((1 - t) * r0 + t * r1)) - (r ^ 2 - ((1 - t) * r0 ^ 2 + t * r1 ^ 2)) * (C / (LG : ℝ)) := by
      dsimp [γ]; ring
    rw [hconv_sq] at e
    linarith
  have hJ0 : 0 < 1 - (r0 - 1) / (LG : ℝ) * C := by
    have hr1_sub : 0 < r1 - 1 := by linarith
    have e : 1 - (r0 - 1) / (LG : ℝ) * C =
        ((r1 - r0) / (r1 - 1)) * 1 + ((r0 - 1) / (r1 - 1)) * (1 - (r1 - 1) / (LG : ℝ) * C) := by
      field_simp [hr1_sub.ne']; ring
    rw [e]
    have h1 : 0 < (r1 - r0) / (r1 - 1) := div_pos (by linarith) hr1_sub
    have h2 : 0 < (r0 - 1) / (r1 - 1) := div_pos (by linarith) hr1_sub
    nlinarith
  have hγ0_pos : 0 < γ r0 := mul_pos (by linarith) hJ0
  have hγ1_pos : 0 < γ r1 := mul_pos (by linarith) hJ1
  have hRHS_eq : ∀ u, closureRHS c u m x = (c.mu : ℝ) * γ u ^ 2 := by
    intro u; unfold closureRHS; dsimp [γ, C]; ring
  rcases le_total (γ r0) (γ r1) with hle | hle
  · have hγ_ge : γ r0 ≤ γ r := by
      have : γ r0 ≤ (1 - t) * γ r0 + t * γ r1 := by nlinarith
      exact this.trans hγ_conc
    have hsq_ge : γ r0 ^ 2 ≤ γ r ^ 2 := by nlinarith
    have hRHS_ge : closureRHS c r0 m x ≤ closureRHS c r m x := by
      rw [hRHS_eq r0, hRHS_eq r]
      exact mul_le_mul_of_nonneg_left hsq_ge hmuR.le
    linarith
  · have hγ_ge : γ r1 ≤ γ r := by
      have : γ r1 ≤ (1 - t) * γ r0 + t * γ r1 := by nlinarith
      exact this.trans hγ_conc
    have hsq_ge : γ r1 ^ 2 ≤ γ r ^ 2 := by nlinarith
    have hRHS_ge : closureRHS c r1 m x ≤ closureRHS c r m x := by
      rw [hRHS_eq r1, hRHS_eq r]
      exact mul_le_mul_of_nonneg_left hsq_ge hmuR.le
    linarith

/-! ## Seven-function reduction of (S4) ((M) Lemma 9.11, l. 3051-3078; `induction.py` l. 352-379) -/

/-- The reduced three-coordinate base condition ((M) Lemma 9.11 (9.29), l. 3051-3059; `induction.py`, `base`,
l. 352-379): for every `r ∈ [r₀, r₁]` (with `ρ = rhoOf r = √(1 - (r² - 1)²)`) and each of the seven
representatives `f = baseFun (baseSets idx)` (`idx : Fin 7`, the six biased up-sets and `Maj₃`),
`E G((1 + T_ρ f)/2) > (r - 1) B̂(E f)`. -/
def BaseReduced (c : Cell) : Prop :=
  ∀ (r : ℝ), (c.r0 : ℝ) ≤ r → r ≤ (c.r1 : ℝ) → ∀ idx : Fin 7,
    let ρ := rhoOf r
    let f := baseFun (baseSets idx)
    (r - 1) * Bhat c (E f) < E (fun x => G ((1 + T ρ f x) / 2))

private lemma baseFun_isBounded (S : Finset ℕ) : IsBounded (baseFun S) := by
  intro x
  unfold baseFun
  split_ifs <;> norm_num

/-- For majority on three coordinates (`baseSets 6 = {3, 5, 6, 7}`), `E Maj₃ = 0`, `B̂(E Maj₃) = 1`, and by oddness
and Lemma 9.2(c), `E G((1 + T_ρ Maj₃)/2) = E ψ(T_ρ Maj₃)` for `ρ ∈ [-1, 1]` ((M) Proof of Lemma 9.11,
l. 3074-3076). -/
theorem E_G_maj3_eq_E_psi (c : Cell) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    E (baseFun (baseSets 6)) = 0 ∧
      Bhat c (E (baseFun (baseSets 6))) = 1 ∧
      E (fun x => G ((1 + T ρ (baseFun (baseSets 6)) x) / 2)) =
        E (fun x => psi (T ρ (baseFun (baseSets 6)) x)) := by
  set f := baseFun (baseSets 6)
  have hodd : ∀ x : Fin 3 → Bool, f (fun i => !x i) = -f x := by
    intro x
    change baseFun (baseSets 6) (fun i => !x i) = -baseFun (baseSets 6) x
    unfold baseFun baseSets code3
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [h0, h1, h2]
  have hEf : E f = 0 := by
    have h1 := E_comp_not f
    have h2 : (fun x : Fin 3 → Bool => f (fun i => !x i)) = fun x => (-1 : ℝ) * f x := by
      funext x; rw [hodd x]; ring
    rw [h2, E_smul] at h1
    linarith
  refine ⟨hEf, by rw [hEf, Bhat_zero], ?_⟩
  have hT_odd : ∀ x : Fin 3 → Bool, T ρ f (fun i => !x i) = -T ρ f x := by
    intro x
    have h1 := T_comp_reflectMask ρ (fun _ : Fin 3 => true) f x
    have hm : ∀ y : Fin 3 → Bool, reflectMask (fun _ : Fin 3 => true) y = fun i => !y i := by
      intro y; funext i; simp [reflectMask]
    rw [hm x] at h1
    have h2 : (fun y => f (reflectMask (fun _ : Fin 3 => true) y)) = fun y => (-1 : ℝ) * f y := by
      funext y; rw [hm y, hodd y]; ring
    rw [← h1, h2, T_smul]
    ring
  have hcomp := E_comp_not (fun x : Fin 3 → Bool => G ((1 + T ρ f x) / 2))
  have hsymm : ∀ x : Fin 3 → Bool,
      G ((1 + T ρ f x) / 2) + G ((1 + T ρ f (fun i => !x i)) / 2) = 2 * psi (T ρ f x) := by
    intro x
    have hTx : |T ρ f x| ≤ 1 := abs_T_le_one hρ (baseFun_isBounded (baseSets 6)) x
    obtain ⟨hTl, hTu⟩ := abs_le.mp hTx
    have hp0 : 0 ≤ (1 + T ρ f x) / 2 := by linarith
    have hp1 : (1 + T ρ f x) / 2 ≤ 1 := by linarith
    have hG := G_add_symm hp0 hp1
    rw [hT_odd x, show (1 + -T ρ f x) / 2 = 1 - (1 + T ρ f x) / 2 by ring, hG,
      show 2 * ((1 + T ρ f x) / 2) - 1 = T ρ f x by ring]
  have hsum := E_add (fun x => G ((1 + T ρ f x) / 2)) (fun x => G ((1 + T ρ f (fun i => !x i)) / 2))
  have hfun_eq : (fun x => G ((1 + T ρ f x) / 2) + G ((1 + T ρ f (fun i => !x i)) / 2)) =
      fun x => 2 * psi (T ρ f x) := funext hsymm
  rw [hfun_eq, E_smul, hcomp] at hsum
  linarith

private lemma fc_eq_zero_of_not_mem_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {S : Finset ι} {i : ι} (hiS : i ∈ S) (hi : i ∉ activeSet f) :
    fc f S = 0 := by
  have hna : ∀ x, f (Function.update x i true) = f (Function.update x i false) := by
    intro x
    by_contra hne
    apply hi
    simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨x, hne⟩
  unfold fc
  rw [← Compression.E_secS i (fun x => f x * chi S x)]
  have hzero : secS i (fun x => f x * chi S x) = fun _ => 0 := by
    funext x
    unfold secS
    dsimp only
    have hchi : ∀ b : Bool, chi S (Function.update x i b) =
        sgn b * ∏ j ∈ S.erase i, sgn (x j) := by
      intro b
      unfold chi
      rw [← Finset.mul_prod_erase S _ hiS, Function.update_self]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hna x, hchi true, hchi false]
    simp [sgn]
  rw [hzero, E_const]

private lemma eq_of_eq_on_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {x y : ι → Bool} (hxy : ∀ i ∈ activeSet f, x i = y i) :
    f x = f y := by
  rw [fourier_expansion f x, fourier_expansion f y]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hS : S ⊆ activeSet f
  · congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [hxy i (hS hi)]
  · obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp hS
    rw [fc_eq_zero_of_not_mem_activeSet hiS hiA, zero_mul, zero_mul]

private lemma chi_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (U : Finset α) (x : β → Bool) :
    chi U (fun a => x (emb a)) = chi (U.map emb) x := by
  unfold chi
  rw [Finset.prod_map]

private lemma E_chi_eq {β : Type*} [Fintype β] [DecidableEq β] (S : Finset β) :
    E (chi S) = if S = ∅ then 1 else 0 := by
  have h := E_chi_mul_chi S ∅
  simpa only [chi_empty, mul_one] using h

private lemma E_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (g : (α → Bool) → ℝ) :
    E (fun x : β → Bool => g (fun a => x (emb a))) = E g := by
  have hg : (fun x : β → Bool => g (fun a => x (emb a))) =
      fun x => ∑ U : Finset α, fc g U * chi (U.map emb) x := by
    funext x
    rw [fourier_expansion g (fun a => x (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj]
  rw [hg, E_sum]
  simp_rw [E_smul, E_chi_eq, Finset.map_eq_empty]
  simp [fc_empty]

private lemma T_sum {ι γ : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (s : Finset γ)
    (F : γ → (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (fun y => ∑ c ∈ s, F c y) x = ∑ c ∈ s, T ρ (F c) x := by
  unfold T
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma T_comp_proj {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (emb : α ↪ β) (ρ : ℝ) (g : (α → Bool) → ℝ) (x : β → Bool) :
    T ρ (fun y : β → Bool => g (fun a => y (emb a))) x = T ρ g (fun a => x (emb a)) := by
  have hg : (fun y : β → Bool => g (fun a => y (emb a))) =
      fun y => ∑ U : Finset α, fc g U * chi (U.map emb) y := by
    funext y
    rw [fourier_expansion g (fun a => y (emb a))]
    exact Finset.sum_congr rfl fun U _ => by rw [chi_comp_proj]
  rw [hg, T_sum, T_eq_sum_fc]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [T_smul, T_chi, Finset.card_map, ← chi_comp_proj]
  ring

private def eval8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (x : Fin 3 → Bool) : Bool :=
  match x 0, x 1, x 2 with
  | false, false, false => b0
  | true,  false, false => b1
  | false, true,  false => b2
  | true,  true,  false => b3
  | false, false, true  => b4
  | true,  false, true  => b5
  | false, true,  true  => b6
  | true,  true,  true  => b7

private def mono8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  (!b0 || b1) && (!b0 || b2) && (!b0 || b4) &&
  (!b1 || b3) && (!b1 || b5) &&
  (!b2 || b3) && (!b2 || b6) &&
  (!b4 || b5) && (!b4 || b6) &&
  (!b3 || b7) && (!b5 || b7) && (!b6 || b7)

private lemma classify_mono8 :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      mono8 b0 b1 b2 b3 b4 b5 b6 b7 = true →
      (∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x = false) ∨
      (∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x = true) ∨
      (∃ i : Fin 3, ∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x = x i) ∨
      (∃ idx : Fin 7, ∃ σ : Equiv.Perm (Fin 3),
        ∀ x : Fin 3 → Bool, eval8 b0 b1 b2 b3 b4 b5 b6 b7 x =
          decide (code3 (fun k => x (σ k)) ∈ baseSets idx)) := by
  decide

private def pt3 (b0 b1 b2 : Bool) : Fin 3 → Bool := ![b0, b1, b2]

private lemma pt3_le {b0 b1 b2 c0 c1 c2 : Bool} (h0 : b0 ≤ c0) (h1 : b1 ≤ c1) (h2 : b2 ≤ c2) :
    pt3 b0 b1 b2 ≤ pt3 c0 c1 c2 := by
  intro i
  fin_cases i <;> assumption

private lemma eq_pt3 (x : Fin 3 → Bool) : pt3 (x 0) (x 1) (x 2) = x := by
  funext i
  fin_cases i <;> rfl

open Classical in
private lemma sgn_decide_eq {v : ℝ} (hv : v = 1 ∨ v = -1) :
    sgn (decide (v = 1)) = v := by
  rcases hv with rfl | rfl <;> norm_num [sgn]

private lemma imp_of_sgn_le {a b : Bool} (h : sgn a ≤ sgn b) : (!a || b) = true := by
  cases a <;> cases b <;> first | rfl | norm_num [sgn] at h

private lemma classify_fin3_mono {g : (Fin 3 → Bool) → ℝ} (hB : IsBoolean g) (hmono : Monotone g) :
    (∀ x, g x = -1) ∨ (∀ x, g x = 1) ∨ (∃ i : Fin 3, ∀ x, g x = sgn (x i)) ∨
      (∃ idx : Fin 7, ∃ σ : Equiv.Perm (Fin 3),
        ∀ x, g x = baseFun (baseSets idx) (fun k => x (σ k))) := by
  classical
  let b (b0 b1 b2 : Bool) : Bool := decide (g (pt3 b0 b1 b2) = 1)
  have hb_sgn : ∀ b0 b1 b2, sgn (b b0 b1 b2) = g (pt3 b0 b1 b2) :=
    fun b0 b1 b2 => sgn_decide_eq (hB (pt3 b0 b1 b2))
  have h_edge : ∀ {b0 b1 b2 c0 c1 c2 : Bool}, b0 ≤ c0 → b1 ≤ c1 → b2 ≤ c2 →
      (!b b0 b1 b2 || b c0 c1 c2) = true := by
    intro b0 b1 b2 c0 c1 c2 h0 h1 h2
    apply imp_of_sgn_le
    rw [hb_sgn, hb_sgn]
    exact hmono (pt3_le h0 h1 h2)
  have hmono8 : mono8 (b false false false) (b true false false) (b false true false)
      (b true true false) (b false false true) (b true false true)
      (b false true true) (b true true true) = true := by
    unfold mono8
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      exact h_edge (by decide) (by decide) (by decide)
  have hgx : ∀ x : Fin 3 → Bool,
      g x = sgn (eval8 (b false false false) (b true false false) (b false true false)
        (b true true false) (b false false true) (b true false true)
        (b false true true) (b true true true) x) := by
    intro x
    conv_lhs => rw [← eq_pt3 x, ← hb_sgn (x 0) (x 1) (x 2)]
    cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> simp [eval8, h0, h1, h2]
  rcases classify_mono8 _ _ _ _ _ _ _ _ hmono8 with h1 | h2 | ⟨i, hi⟩ | ⟨idx, σ, hidx⟩
  · left; intro x; rw [hgx x, h1 x]; rfl
  · right; left; intro x; rw [hgx x, h2 x]; rfl
  · right; right; left; exact ⟨i, fun x => by rw [hgx x, hi x]⟩
  · right; right; right
    refine ⟨idx, σ, fun x => ?_⟩
    rw [hgx x, hidx x]
    unfold baseFun sgn
    split_ifs <;> simp_all

private lemma E_G_dictator_fin3 {ρ : ℝ} (hρ : |ρ| ≤ 1) (i : Fin 3) :
    E (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) x) / 2)) = psi ρ := by
  have hcomp := E_comp_not (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) x) / 2))
  have hsum := E_add (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) x) / 2))
    (fun x : Fin 3 → Bool => G ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2))
  obtain ⟨hρl, hρu⟩ := abs_le.mp hρ
  have hpt : ∀ x : Fin 3 → Bool,
      G ((1 + T ρ (fun y => sgn (y i)) x) / 2) +
        G ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2) = 2 * psi ρ := by
    intro x
    rw [T_sgn, T_sgn]
    have hp0 : 0 ≤ (1 + ρ) / 2 := by linarith
    have hp1 : (1 + ρ) / 2 ≤ 1 := by linarith
    have hG := G_add_symm hp0 hp1
    have h1 : 1 - (1 + ρ) / 2 = (1 - ρ) / 2 := by ring
    have h2 : 2 * ((1 + ρ) / 2) - 1 = ρ := by ring
    rw [h1, h2] at hG
    cases hx : x i <;> simp only [Bool.not_true, Bool.not_false, sgn, if_true, Bool.false_eq_true,
      if_false, mul_one, mul_neg]
    · rw [show (1 + -ρ) / 2 = (1 - ρ) / 2 by ring, add_comm, hG]
    · rw [show (1 + -ρ) / 2 = (1 - ρ) / 2 by ring, hG]
  have hfun_eq : (fun x : Fin 3 → Bool =>
      G ((1 + T ρ (fun y => sgn (y i)) x) / 2) +
        G ((1 + T ρ (fun y => sgn (y i)) (fun j => !x j)) / 2)) = fun _ => 2 * psi ρ :=
    funext hpt
  rw [hfun_eq, E_const, hcomp] at hsum
  linarith

/-- (M) Lemma 9.11 (l. 3051-3078): the seven-function inequality `BaseReduced c` implies the full
three-coordinate base case (S4) (`BaseCase c`). -/
theorem baseCase_of_reduced {c : Cell} (hs : CellSane c) (hb : BaseReduced c) :
    BaseCase.{u} c := by
  have _ := hs
  intro ι _ _ f ρ hρ hB hmono hcard
  obtain ⟨hρ0, hρ1, hDr0, hDr1⟩ := hρ
  have hρ_abs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith, hρ1.le⟩
  classical
  let α := {i : ι // i ∈ activeSet f}
  have hcard_α : Fintype.card α ≤ Fintype.card (Fin 3) := by
    simpa [α, Fintype.card_coe] using hcard
  obtain ⟨emb3⟩ := Function.Embedding.nonempty_of_card_le hcard_α
  let emb_ι : α ↪ ι := Function.Embedding.subtype _
  let lift_ι (y : α → Bool) : ι → Bool :=
    fun i => if h : i ∈ activeSet f then y ⟨i, h⟩ else false
  let f_α (y : α → Bool) : ℝ := f (lift_ι y)
  have hf_eq : f = fun x : ι → Bool => f_α (fun a => x (emb_ι a)) := by
    funext x
    apply eq_of_eq_on_activeSet
    intro i hi
    simp [lift_ι, hi, emb_ι]
    rfl
  let f3 (z : Fin 3 → Bool) : ℝ := f_α (fun a => z (emb3 a))
  have hB3 : IsBoolean f3 := fun z => hB (lift_ι (fun a => z (emb3 a)))
  have hmono3 : Monotone f3 := by
    intro z1 z2 hz
    apply hmono
    intro i
    dsimp [lift_ι]
    split_ifs with hi
    · exact hz (emb3 ⟨i, hi⟩)
    · exact le_rfl
  have hEf : E f = E f3 := by
    rw [hf_eq, E_comp_proj emb_ι f_α, ← E_comp_proj emb3 f_α]
  have hEG : E (fun x : ι → Bool => G ((1 + T ρ f x) / 2)) =
      E (fun z : Fin 3 → Bool => G ((1 + T ρ f3 z) / 2)) := by
    have hTf : ∀ x : ι → Bool, T ρ f x = T ρ f_α (fun a => x (emb_ι a)) := by
      intro x
      conv_lhs => rw [hf_eq]
      exact T_comp_proj emb_ι ρ f_α x
    have hTf3 : ∀ z : Fin 3 → Bool, T ρ f3 z = T ρ f_α (fun a => z (emb3 a)) :=
      fun z => T_comp_proj emb3 ρ f_α z
    simp_rw [hTf, hTf3]
    rw [E_comp_proj emb_ι (fun y => G ((1 + T ρ f_α y) / 2)),
      E_comp_proj emb3 (fun y => G ((1 + T ρ f_α y) / 2))]
  let lift3 (y : α → Bool) : Fin 3 → Bool :=
    fun k => if h : ∃ a : α, emb3 a = k then y (Classical.choose h) else false
  have hproj_lift3 : ∀ y : α → Bool, (fun a => lift3 y (emb3 a)) = y := by
    intro y
    funext a
    have hex : ∃ a' : α, emb3 a' = emb3 a := ⟨a, rfl⟩
    dsimp [lift3]
    rw [dif_pos hex, emb3.injective (Classical.choose_spec hex)]
  have hf_via_f3 : ∀ x : ι → Bool, f x = f3 (lift3 (fun a => x (emb_ι a))) := by
    intro x
    conv_lhs => rw [hf_eq]
    exact congr_arg f_α (hproj_lift3 (fun a => x (emb_ι a))).symm
  rcases classify_fin3_mono hB3 hmono3 with hneg1 | hpos1 | ⟨k, hk⟩ | ⟨idx, σ, hidx⟩
  · have hf3_eq : f3 = fun _ => -1 := funext hneg1
    have hconst : IsConst f := by
      intro x y
      rw [hf_via_f3 x, hf_via_f3 y, hf3_eq]
    have hle : psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) := by
      rw [hEf, hEG, hf3_eq, E_const, Bhat_neg_one, mul_zero]
      simp_rw [T_const, show (1 + (-1 : ℝ)) / 2 = 0 by ring, G_zero, E_const]
      exact le_rfl
    exact ⟨hle, fun h _ => absurd hconst h⟩
  · have hf3_eq : f3 = fun _ => 1 := funext hpos1
    have hconst : IsConst f := by
      intro x y
      rw [hf_via_f3 x, hf_via_f3 y, hf3_eq]
    have hle : psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) := by
      rw [hEf, hEG, hf3_eq, E_const, Bhat_one, mul_zero]
      simp_rw [T_const, show (1 + (1 : ℝ)) / 2 = 1 by ring, G_one, E_const]
      exact le_rfl
    exact ⟨hle, fun h _ => absurd hconst h⟩
  · have hf3_eq : f3 = fun z => sgn (z k) := funext hk
    have hk_range : ∃ a : α, emb3 a = k := by
      by_contra hno
      have hz : (fun a => (Function.update (fun _ : Fin 3 => false) k true) (emb3 a)) =
          (fun a => (fun _ : Fin 3 => false) (emb3 a)) := by
        funext a
        exact Function.update_of_ne (fun h => hno ⟨a, h⟩) true (fun _ : Fin 3 => false)
      have heq : f3 (Function.update (fun _ : Fin 3 => false) k true) = f3 (fun _ => false) := by
        dsimp [f3]; rw [hz]
      rw [hf3_eq] at heq
      norm_num [sgn] at heq
    obtain ⟨a, rfl⟩ := hk_range
    have hdict : IsDictator f := by
      refine ⟨a.val, Or.inl fun x => ?_⟩
      rw [hf_via_f3 x, hf3_eq]
      dsimp only
      have h1 := congr_fun (hproj_lift3 (fun a' => x (emb_ι a'))) a
      rw [h1]
      rfl
    have hle : psi ρ * Bhat c (E f) ≤ E (fun x => G ((1 + T ρ f x) / 2)) := by
      rw [hEf, hEG, hf3_eq, E_sgn, Bhat_zero, mul_one, E_G_dictator_fin3 hρ_abs]
    exact ⟨hle, fun _ h => absurd hdict h⟩
  · have hf3_eq : f3 = fun z => baseFun (baseSets idx) (fun k => z (σ.toEmbedding k)) :=
      funext hidx
    have hEf_idx : E f3 = E (baseFun (baseSets idx)) := by
      rw [hf3_eq, E_comp_proj σ.toEmbedding]
    have hEG_idx : E (fun z => G ((1 + T ρ f3 z) / 2)) =
        E (fun z => G ((1 + T ρ (baseFun (baseSets idx)) z) / 2)) := by
      have hT : ∀ z, T ρ f3 z = T ρ (baseFun (baseSets idx)) (fun k => z (σ.toEmbedding k)) := by
        intro z; rw [hf3_eq]; exact T_comp_proj σ.toEmbedding ρ (baseFun (baseSets idx)) z
      simp_rw [hT]
      exact E_comp_proj σ.toEmbedding
        (fun y => G ((1 + T ρ (baseFun (baseSets idx)) y) / 2))
    have hred := hb (Spec.D ρ) hDr0 hDr1 idx
    dsimp only at hred
    rw [rhoOf_D hρ0.le hρ1.le] at hred
    have hpsi : Spec.D ρ - 1 = psi ρ := rfl
    rw [hpsi, ← hEf_idx, ← hEf, ← hEG_idx, ← hEG] at hred
    exact ⟨hred.le, fun _ _ => hred⟩

end QStab.Sec9

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Profile.NewtonOk`: Certified `ok = true` & `invV = true` of `YValLeft` Near the Collar

Proves `YValLeft_ok_invV_near_collar`: for every exact radius-0 ball `p : B` with `p.ok = true`
and `cA1.M - 2 ≤ p.M ≤ cA2.M + 2` (`p.mid ∈ [1/256 - 2·2⁻⁹⁶, 1/4 + 2·2⁻⁹⁶]`),
`(YValLeft p).ok = true` and `B.invV (YValLeft p) = true`.
-/

namespace YuHalf.Profile.NewtonOk

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

noncomputable section

/-! ## 1. Elementary Bounds on `exp` and Root Range `[47/100, 189/100]` -/

theorem exp_neg_ge_of_le_37_10 {u : ℝ} (hu : u ≤ 37 / 10) :
    (1 / 64 : ℝ) ≤ Real.exp (-u) := by
  have h1 : 1 - u / 32 ≤ Real.exp (-u / 32) := by
    linarith [Real.add_one_le_exp (-u / 32)]
  have hbase : (283 / 320 : ℝ) ≤ 1 - u / 32 := by linarith
  have hpow : (283 / 320 : ℝ) ^ 32 ≤ (Real.exp (-u / 32)) ^ 32 :=
    pow_le_pow_left₀ (by norm_num) (hbase.trans h1) 32
  have hexp : (Real.exp (-u / 32)) ^ 32 = Real.exp (-u) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hnum : (1 / 64 : ℝ) ≤ (283 / 320 : ℝ) ^ 32 := by norm_num
  exact hnum.trans (hpow.trans_eq hexp)

theorem exp_le_one_add_two_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    Real.exp v ≤ 1 + 2 * v := by
  have h1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  have hpos : 0 < 1 - v := by linarith
  have hmul : 1 ≤ (1 - v) * (1 + 2 * v) := by nlinarith
  have hexp : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  have hle : Real.exp v * (1 - v) ≤ (1 + 2 * v) * (1 - v) := by
    calc Real.exp v * (1 - v)
        ≤ Real.exp v * Real.exp (-v) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
      _ = 1 := hexp
      _ ≤ (1 + 2 * v) * (1 - v) := by linarith
  exact le_of_mul_le_mul_right hle hpos

theorem erfInt_two_lt_nine_tenths : erfInt_real_aux 2 < 9 / 10 := by
  have hlt : B.lt (erfInt32 B.two) (B.ofRat 9 10) = true := by decide +kernel
  exact B.lt_sound hlt (Bmem_erfInt32_aux Bmem_two) (by simpa using Bmem_ofRat 9 10)

theorem erfInt_47_100_bounds :
    43 / 100 < erfInt_real_aux (47 / 100) ∧ erfInt_real_aux (47 / 100) < 442 / 1000 := by
  have h1 : B.lt (B.ofRat 43 100) (erfInt32 (B.ofRat 47 100)) = true := by decide +kernel
  have h2 : B.lt (erfInt32 (B.ofRat 47 100)) (B.ofRat 442 1000) = true := by decide +kernel
  exact ⟨B.lt_sound h1 (by simpa using Bmem_ofRat 43 100)
      (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 47 100)),
    B.lt_sound h2 (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 47 100))
      (by simpa using Bmem_ofRat 442 1000)⟩

theorem erfInt_89_100_gt : (69 / 100 : ℝ) < erfInt_real_aux (89 / 100) := by
  have hlt : B.lt (B.ofRat 69 100) (erfInt32 (B.ofRat 89 100)) = true := by decide +kernel
  exact B.lt_sound hlt (by simpa using Bmem_ofRat 69 100)
    (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 89 100))

theorem erfInt_191_100_gt : (8794 / 10000 : ℝ) < erfInt_real_aux (191 / 100) := by
  have hlt : B.lt (B.ofRat 8794 10000) (erfInt32 (B.ofRat 191 100)) = true := by decide +kernel
  exact B.lt_sound hlt (by simpa using Bmem_ofRat 8794 10000)
    (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 191 100))

theorem e_ext_collar_bounds {c : ℝ}
    (hc0 : 1 / 256 - 2 / 2 ^ 96 ≤ c) (hc1 : c ≤ 1 / 4 + 2 / 2 ^ 96) :
    47 / 100 ≤ e_ext c ∧ e_ext c ≤ 191 / 100 ∧
    442 / 1000 ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) ∧
    (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ 8794 / 10000 := by
  have hc_lo : 3 / 1024 ≤ c := by
    have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
    linarith
  have hc_hi : c ≤ 1021 / 1024 := by
    have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
    linarith
  have hspec := (e_ext_spec hc_lo hc_hi).2
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hsp_lo : (1772 / 1000 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsp_hi : Real.sqrt Real.pi ≤ (1772454 / 1000000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772454 / 1000000)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have ht_lo : (442 / 1000 : ℝ) ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
    have h1m2c : (1 / 2 - 4 / 2 ^ 96 : ℝ) ≤ 1 - 2 * c := by linarith
    have hnn : (0 : ℝ) ≤ 1 / 2 - 4 / 2 ^ 96 := by norm_num
    have h1 : (1772 / 1000 / 2 : ℝ) * (1 / 2 - 4 / 2 ^ 96) ≤
        (Real.sqrt Real.pi / 2) * (1 - 2 * c) :=
      mul_le_mul (by linarith) h1m2c hnn (by positivity)
    have hnum : (442 / 1000 : ℝ) ≤ (1772 / 1000 / 2 : ℝ) * (1 / 2 - 4 / 2 ^ 96) := by norm_num
    exact hnum.trans h1
  have ht_hi : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ (8794 / 10000 : ℝ) := by
    have h1m2c : 1 - 2 * c ≤ (127 / 128 + 4 / 2 ^ 96 : ℝ) := by linarith
    have hnn : (0 : ℝ) ≤ 1 - 2 * c := by
      have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 8 := by norm_num
      linarith
    have h1 : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤
        (1772454 / 1000000 / 2 : ℝ) * (127 / 128 + 4 / 2 ^ 96) :=
      mul_le_mul (by linarith) h1m2c hnn (by norm_num)
    have hnum : (1772454 / 1000000 / 2 : ℝ) * (127 / 128 + 4 / 2 ^ 96) ≤ 8794 / 10000 := by
      norm_num
    exact h1.trans hnum
  have herf47 := erfInt_47_100_bounds.2
  have herf191 := erfInt_191_100_gt
  refine ⟨?_, ?_, ht_lo, ht_hi⟩
  · exact erfInt_strictMono.le_iff_le.mp (by linarith)
  · exact erfInt_strictMono.le_iff_le.mp (by linarith)

theorem sub_erfInt_mono {a b : ℝ} (hab : a ≤ b) :
    a - erfInt_real_aux a ≤ b - erfInt_real_aux b := by
  let g : ℝ → ℝ := fun s => s - erfInt_real_aux s
  have hg : ∀ s : ℝ, HasDerivAt g (1 - Real.exp (-(s ^ 2))) s :=
    fun s => (hasDerivAt_id s).sub (erfInt_hasDerivAt s)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ _ => ⟨_, hg s, by
      have : Real.exp (-(s ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
      linarith⟩)
  dsimp only [g] at hle
  exact hle

/-! ## 2. Radius & Validity Bounds for `Ball96`, `erfInt32`, and `expNeg32` -/

private theorem nat_shl_eq (x n : ℕ) : Nat.shiftLeft x n = x * 2 ^ n := Nat.shiftLeft_eq x n
private theorem nat_shr_eq (x n : ℕ) : Nat.shiftRight x n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n
private theorem nat_div_eq (x y : ℕ) : Nat.div x y = x / y := rfl

private theorem abs_le_abs_sub_add (m x : ℝ) : |m| ≤ |x - m| + |x| := by
  simpa [abs_sub_comm] using abs_add_le (m - x) x

private theorem abs_one_sub_le (x : ℝ) : |1 - x| ≤ 1 + |x| := by
  calc |1 - x| = |1 + (-x)| := by rw [sub_eq_add_neg]
    _ ≤ |1| + |-x| := abs_add_le 1 (-x)
    _ = 1 + |x| := by rw [abs_one, abs_neg]

private theorem nonneg_of_zero_le {x : B} (hok : x.ok = true) (hlb : 0 ≤ x.lbOf) :
    B.nonneg x = true := by
  have hle := le_true_of_ubOf_le_lbOf B.zero_exact.1 hok (by rw [B.zero_exact.2.2]; exact hlb)
  unfold B.le at hle; unfold B.nonneg
  simp only [B.zero, hok, band, Nat.add_eq, Nat.zero_add] at hle ⊢
  exact hle

private theorem cO_eq : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
private theorem cO2_eq : (B.cO2 : ℝ) = 2 * 2 ^ 192 := by unfold B.cO2; norm_num
private theorem cS_eq : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
private theorem cC_eq : (B.cC : ℝ) = 2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96 := by
  unfold B.cC; norm_num

private theorem am_eq_abs_mid (a : B) : (B.am a : ℝ) / 2 ^ 96 = |a.mid| := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.am B.mid
  simp only [Nat.add_eq, Nat.sub_eq]
  rcases le_total a.M B.cO with h | h
  · have hR : (a.M : ℝ) ≤ 2 ^ 192 := by rw [← cO_eq]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, cO_eq,
      abs_div, abs_of_pos hS, abs_of_nonpos (by linarith)]
    ring
  · have hR : (2 : ℝ) ^ 192 ≤ a.M := by rw [← cO_eq]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, cO_eq,
      abs_div, abs_of_pos hS, abs_of_nonneg (by linarith)]

theorem B_sub_ok_rad {a b : B}
    (hb : |b.mid| ≤ 1024) (hab : |a.mid - b.mid| ≤ 1024) :
    (B.sub a b).ok = band a.ok b.ok ∧ (B.sub a b).rad = a.rad + b.rad := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hbM : b.M ≤ B.cO2 := by
    have h1 : (b.M : ℝ) - 2 ^ 192 ≤ 1024 * 2 ^ 96 := by
      have := (abs_le.mp hb).2; unfold B.mid at this; exact (div_le_iff₀ hS).mp this
    have h2 : (b.M : ℝ) ≤ (B.cO2 : ℝ) := by
      rw [cO2_eq]
      have hnum : (1024 : ℝ) * 2 ^ 96 ≤ 2 ^ 192 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp h2
  have haM : B.cO ≤ a.M + (B.cO2 - b.M) := by
    have h1 : -1024 * 2 ^ 96 ≤ ((a.M : ℝ) - 2 ^ 192) - ((b.M : ℝ) - 2 ^ 192) := by
      have := (abs_le.mp hab).1; unfold B.mid at this
      have hdiv : -1024 ≤ (((a.M : ℝ) - 2 ^ 192) - ((b.M : ℝ) - 2 ^ 192)) / 2 ^ 96 := by linarith
      have := (le_div_iff₀ hS).mp hdiv; linarith
    have h2 : (B.cO : ℝ) ≤ ((a.M + (B.cO2 - b.M) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hbM, cO_eq, cO2_eq]
      have hnum : (1024 : ℝ) * 2 ^ 96 ≤ 2 ^ 192 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp h2
  refine ⟨rfl, ?_⟩
  unfold B.sub B.subR B.addR B.negR B.rad
  simp only [Nat.add_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le hbM, Nat.sub_eq_zero_of_le haM,
    Nat.add_zero, Nat.cast_add]
  ring

private theorem B_rad_nonneg (a : B) : 0 ≤ a.rad := by
  unfold B.rad; positivity

private theorem cO_le_add_of_add_le {cO M R : ℕ} (h : cO + R ≤ M) : cO ≤ M + R := by
  omega

private theorem loNat_le_hiNat (a : B) : B.loNat a ≤ B.hiNat a := by
  unfold B.loNat B.hiNat
  simp only [Nat.sub_eq, Nat.add_eq]
  generalize B.cO = cO_n
  omega

private theorem sub_le_add_nat (x y : ℕ) : Nat.sub x y ≤ Nat.add x y := by
  simp only [Nat.sub_eq, Nat.add_eq]; omega

private theorem natMax_mid_le {lo hi mid : ℕ} (hm : mid = (lo + hi + 1) / 2) :
    B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 := by
  unfold B.natMax
  cases Nat.blt (Nat.sub mid lo) (Nat.sub hi mid) <;>
    (simp only [bsel_true, bsel_false, Nat.sub_eq]; omega)

private theorem mk_ok (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem mk_rad_zero (m : ℕ) (k : Bool) : (B.mk m 0 k).rad = 0 := by
  change ((0 : ℕ) : ℝ) / 2 ^ 96 = 0
  rw [Nat.cast_zero, zero_div]

private theorem fromNonnegBounds_eq (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq lo hi k)).trans (mk_ok _ _ _)

private theorem bsel_ok_same (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem mulNonnegR_eq (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mulNonnegR_ok (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq a b k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

private theorem sqR_eq (a : B) (k : Bool) :
    B.sqR a k =
      bsel (Nat.beq (Nat.add (B.am a) a.R) 0)
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96) 1)
          k) := rfl

private theorem sqR_ok (a : B) (k : Bool) : (B.sqR a k).ok = k :=
  (congrArg B.ok (sqR_eq a k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

private theorem mul_eq_bsel (a b : B) :
    B.mul a b = bsel (band (B.isNonnegRaw a) (B.isNonnegRaw b))
      (B.mulNonnegR a b (band a.ok b.ok)) (B.mulR a b (band a.ok b.ok)) := rfl

theorem B_mul_ok (a b : B) : (B.mul a b).ok = band a.ok b.ok :=
  (congrArg B.ok (mul_eq_bsel a b)).trans
    (bsel_ok_same _ _ _ (band a.ok b.ok) (mulNonnegR_ok a b _) rfl)

theorem B_div_ok (a b : B) : (B.div a b).ok = band a.ok (band b.ok (B.invV b)) :=
  B_mul_ok a (B.inv b)

private theorem shr_bounds_nat (x n : ℕ) :
    ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
    (x : ℝ) ≤ ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := by
  rw [nat_shr_eq]
  have h1 : (x / 2 ^ n) * 2 ^ n ≤ x := Nat.div_mul_le_self x (2 ^ n)
  have h2 : x ≤ (x / 2 ^ n) * 2 ^ n + 2 ^ n :=
    (Nat.lt_div_mul_add (a := x) (b := 2 ^ n) (pow_pos (by decide : 0 < 2) n)).le
  constructor
  · have hc := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at hc; exact hc
  · have hc := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at hc; linarith

private theorem div_bounds_nat (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) ≤ ((x / d : ℕ) + 1) * d := by
  have h1 : (x / d) * d ≤ x := Nat.div_mul_le_self x d
  have h2 : x ≤ (x / d) * d + d := (Nat.lt_div_mul_add (a := x) (b := d) hd).le
  constructor
  · have hc := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at hc; exact hc
  · have hc := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at hc; linarith

theorem B_mul_ok_rad {a b : B} {A K : ℝ}
    (hA : |a.mid| + a.rad ≤ A) (hK : |b.mid| + b.rad ≤ K)
    (hA8 : A ≤ 8) (hK512 : K ≤ 512) :
    (B.mul a b).ok = band a.ok b.ok ∧
    (B.mul a b).rad ≤ A * b.rad + K * a.rad + 4 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have ha_rad_nn : 0 ≤ a.rad := B_rad_nonneg a
  have hb_rad_nn : 0 ≤ b.rad := B_rad_nonneg b
  refine ⟨B_mul_ok a b, ?_⟩
  unfold B.mul
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [bsel_false]
    unfold B.mulR B.rad
    have hno_uf : Nat.shiftLeft (Nat.add a.M b.M) 192 ≤ Nat.add (Nat.mul a.M b.M) B.cC := by
      simp only [Nat.add_eq, Nat.mul_eq]
      have ha_abs : |(a.M : ℝ) - 2 ^ 192| ≤ 8 * 2 ^ 96 := by
        have h1 : |a.mid| ≤ 8 := by linarith
        unfold B.mid at h1; rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1; exact h1
      have hb_abs' : |(b.M : ℝ) - 2 ^ 192| ≤ 512 * 2 ^ 96 := by
        have h1 : |b.mid| ≤ 512 := by linarith
        unfold B.mid at h1; rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1; exact h1
      have hprod : -4096 * (2 ^ 96 : ℝ) ^ 2 ≤ ((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192) := by
        have hle : |((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192)| ≤ 4096 * (2 ^ 96 : ℝ) ^ 2 := by
          rw [abs_mul]
          calc |(a.M : ℝ) - 2 ^ 192| * |(b.M : ℝ) - 2 ^ 192|
              ≤ (8 * 2 ^ 96) * (512 * 2 ^ 96) :=
                mul_le_mul ha_abs hb_abs' (abs_nonneg _) (by positivity)
            _ = 4096 * (2 ^ 96) ^ 2 := by ring
        linarith [(abs_le.mp hle).1]
      have hreal : ((Nat.shiftLeft (a.M + b.M) 192 : ℕ) : ℝ) ≤ ((a.M * b.M + B.cC : ℕ) : ℝ) := by
        rw [nat_shl_eq]
        push_cast
        rw [cC_eq]
        have hid : (a.M : ℝ) * b.M + (2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96) -
            ((a.M : ℝ) + b.M) * 2 ^ 192 =
            ((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192) + 2 ^ 192 * 2 ^ 96 := by ring
        have hbig : (4096 : ℝ) * (2 ^ 96) ^ 2 ≤ 2 ^ 192 * 2 ^ 96 := by norm_num
        linarith
      exact (Nat.cast_le (α := ℝ)).mp hreal
    have hsub0 : Nat.sub (Nat.shiftLeft (Nat.add a.M b.M) 192) (Nat.add (Nat.mul a.M b.M) B.cC) = 0 :=
      Nat.sub_eq_zero_of_le hno_uf
    have hshr0 : Nat.shiftRight 0 96 = 0 := by rw [nat_shr_eq, Nat.zero_div]
    dsimp only []
    rw [hsub0, hshr0]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.add_zero]
    have hdiv : ((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 : ℕ) : ℝ) ≤
        ((B.am a * b.R + (B.am b + b.R) * a.R : ℕ) : ℝ) / 2 ^ 96 := by
      rw [le_div_iff₀ hS]
      exact (shr_bounds_nat _ 96).1
    have ham_a : (B.am a : ℝ) / 2 ^ 96 ≤ A := by rw [am_eq_abs_mid]; linarith
    have ham_b : ((B.am b : ℝ) + b.R) / 2 ^ 96 ≤ K := by
      have : ((B.am b : ℝ) + b.R) / 2 ^ 96 = |b.mid| + b.rad := by
        rw [add_div, am_eq_abs_mid]; rfl
      linarith
    have hdiv' : ((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 : ℕ) : ℝ) / 2 ^ 96 ≤
        ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 := by
      have hcast : ((B.am a * b.R + (B.am b + b.R) * a.R : ℕ) : ℝ) =
          (B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R := by push_cast; ring
      rw [← hcast]
      exact div_le_div_of_nonneg_right hdiv hS.le
    have hnum : ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 ≤
        A * ((b.R : ℝ) / 2 ^ 96) + K * ((a.R : ℝ) / 2 ^ 96) := by
      have heq : ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 =
          ((B.am a : ℝ) / 2 ^ 96) * ((b.R : ℝ) / 2 ^ 96) +
          (((B.am b : ℝ) + b.R) / 2 ^ 96) * ((a.R : ℝ) / 2 ^ 96) := by ring
      rw [heq]
      exact add_le_add (mul_le_mul_of_nonneg_right ham_a hb_rad_nn)
        (mul_le_mul_of_nonneg_right ham_b ha_rad_nn)
    have h34 : (3 : ℝ) / 2 ^ 96 ≤ 4 / 2 ^ 96 := by norm_num
    rw [Nat.cast_add, Nat.cast_ofNat, add_div]
    linarith
  · rw [bsel_true]
    obtain ⟨hnna, hnnb⟩ := band_eq_true_iff.mp hnn
    have ha_ge : B.cO + a.R ≤ a.M := by
      unfold B.isNonnegRaw at hnna
      cases hblt : Nat.blt a.M (Nat.add B.cO a.R)
      · exact Nat.le_of_not_lt (fun h => by
          change Nat.blt a.M (B.cO + a.R) = false at hblt; rw [Nat.blt_eq.mpr h] at hblt; cases hblt)
      · rw [hblt] at hnna; cases hnna
    have hb_ge : B.cO + b.R ≤ b.M := by
      unfold B.isNonnegRaw at hnnb
      cases hblt : Nat.blt b.M (Nat.add B.cO b.R)
      · exact Nat.le_of_not_lt (fun h => by
          change Nat.blt b.M (B.cO + b.R) = false at hblt; rw [Nat.blt_eq.mpr h] at hblt; cases hblt)
      · rw [hblt] at hnnb; cases hnnb
    unfold B.mulNonnegR; dsimp only []
    cases hzero : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [bsel_false]
      unfold B.fromNonnegBounds B.rad; dsimp only []
      generalize hlo_def : Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96 = lo
      generalize hhi_def : Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1 = hi
      generalize hmid_def : Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1 = mid
      have hlo_le_hi : lo ≤ hi := by
        rw [← hlo_def, ← hhi_def]
        simp only [nat_shr_eq, Nat.mul_eq, Nat.add_eq]
        exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul (loNat_le_hiNat a) (loNat_le_hiNat b))) (Nat.le_succ _)
      have hrad_nat : B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 :=
        natMax_mid_le (by rw [← hmid_def, nat_shr_eq]; simp only [Nat.add_eq, pow_one])
      clear hmid_def
      have hrad_real : ((B.natMax (Nat.sub mid lo) (Nat.sub hi mid) : ℕ) : ℝ) ≤
          ((hi : ℝ) - lo + 1) / 2 := by
        have hc := (Nat.cast_le (α := ℝ)).mpr ((Nat.mul_le_mul_right 2 hrad_nat).trans (Nat.div_mul_le_self _ 2))
        push_cast at hc
        rw [Nat.cast_sub hlo_le_hi] at hc
        linarith
      have hlo_lb : ((B.loNat a : ℝ) * B.loNat b) / 2 ^ 96 - 1 ≤ lo := by
        rw [← hlo_def]; simp only [Nat.mul_eq]
        have hs := (shr_bounds_nat (Nat.mul (B.loNat a) (B.loNat b)) 96).2
        simp only [Nat.mul_eq, Nat.cast_mul] at hs
        rw [div_sub_one hS.ne', div_le_iff₀ hS]
        linarith
      have hhi_ub : (hi : ℝ) ≤ ((B.hiNat a : ℝ) * B.hiNat b) / 2 ^ 96 + 1 := by
        rw [← hhi_def]; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_one]
        have hs := (shr_bounds_nat (Nat.mul (B.hiNat a) (B.hiNat b)) 96).1
        simp only [Nat.mul_eq, Nat.cast_mul] at hs
        have h1 : ((Nat.shiftRight (B.hiNat a * B.hiNat b) 96 : ℕ) : ℝ) ≤
            ((B.hiNat a : ℝ) * B.hiNat b) / 2 ^ 96 := (le_div_iff₀ hS).mpr hs
        linarith
      clear hlo_def hhi_def
      have hdiff_ab : (B.hiNat a : ℝ) * B.hiNat b - (B.loNat a : ℝ) * B.loNat b =
          2 * a.R * B.hiNat b + 2 * b.R * B.loNat a := by
        have hla : (B.loNat a : ℝ) = (a.M : ℝ) - B.cO - a.R := by
          unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]; rw [Nat.cast_sub ha_ge]; push_cast; ring
        have hha : (B.hiNat a : ℝ) = (a.M : ℝ) - B.cO + a.R := by
          unfold B.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le ha_ge)]; push_cast; ring
        have hlb : (B.loNat b : ℝ) = (b.M : ℝ) - B.cO - b.R := by
          unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]; rw [Nat.cast_sub hb_ge]; push_cast; ring
        have hhb : (B.hiNat b : ℝ) = (b.M : ℝ) - B.cO + b.R := by
          unfold B.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le hb_ge)]; push_cast; ring
        rw [hla, hha, hlb, hhb]; ring
      have hloA_le : (B.loNat a : ℝ) / 2 ^ 96 ≤ A := by
        have hla : (B.loNat a : ℝ) / 2 ^ 96 = a.mid - a.rad := by
          unfold B.loNat B.mid B.rad; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub ha_ge, Nat.cast_add, cO_eq]; ring
        linarith [le_abs_self a.mid]
      have hhiB_le : (B.hiNat b : ℝ) / 2 ^ 96 ≤ K := by
        have hhb : (B.hiNat b : ℝ) / 2 ^ 96 = b.mid + b.rad := by
          unfold B.hiNat B.mid B.rad; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le hb_ge), Nat.cast_add, cO_eq]; ring
        linarith [le_abs_self b.mid]
      have hmid_step : ((hi : ℝ) - lo + 1) / 2 ≤ K * a.R + A * b.R + 3 / 2 := by
        have h1 : (hi : ℝ) - lo ≤ ((B.hiNat a : ℝ) * B.hiNat b - (B.loNat a : ℝ) * B.loNat b) / 2 ^ 96 + 2 := by
          linarith [hlo_lb, hhi_ub]
        rw [hdiff_ab] at h1
        have h2 : (2 * (a.R : ℝ) * B.hiNat b + 2 * b.R * B.loNat a) / 2 ^ 96 ≤
            2 * K * a.R + 2 * A * b.R := by
          have heq : (2 * (a.R : ℝ) * B.hiNat b + 2 * b.R * B.loNat a) / 2 ^ 96 =
              2 * a.R * ((B.hiNat b : ℝ) / 2 ^ 96) + 2 * b.R * ((B.loNat a : ℝ) / 2 ^ 96) := by ring
          rw [heq]; nlinarith only [hhiB_le, hloA_le, Nat.cast_nonneg (α := ℝ) a.R, Nat.cast_nonneg (α := ℝ) b.R]
        linarith
      have hfin := div_le_div_of_nonneg_right (hrad_real.trans hmid_step) hS.le
      have heq_rhs : (K * (a.R : ℝ) + A * b.R + 3 / 2) / 2 ^ 96 =
          A * b.rad + K * a.rad + (3 / 2) / 2 ^ 96 := by unfold B.rad; ring
      rw [heq_rhs] at hfin
      linarith [show (3 / 2 : ℝ) / 2 ^ 96 ≤ 4 / 2 ^ 96 by norm_num]
    · rw [bsel_true, mk_rad_zero]
      have hA0 : 0 ≤ A := le_trans (by positivity) hA
      have hK0 : 0 ≤ K := le_trans (by positivity) hK
      positivity

theorem B_sq_ok_rad {a : B} {K : ℝ} (hK : |a.mid| + a.rad ≤ K) :
    (B.sq a).ok = a.ok ∧ (B.sq a).rad ≤ 2 * K * a.rad + 2 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have ha_rad_nn : 0 ≤ a.rad := B_rad_nonneg a
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  refine ⟨sqR_ok a a.ok, ?_⟩
  unfold B.sq B.sqR; dsimp only []
  generalize hloAbs_def : Nat.sub (B.am a) a.R = loAbs
  generalize hhiAbs_def : Nat.add (B.am a) a.R = hiAbs
  cases Nat.beq hiAbs 0
  · rw [bsel_false]; unfold B.fromNonnegBounds B.rad; dsimp only []
    generalize hlo_def : Nat.shiftRight (Nat.mul loAbs loAbs) 96 = lo
    generalize hhi_def : Nat.add (Nat.shiftRight (Nat.mul hiAbs hiAbs) 96) 1 = hi
    generalize hmid_def : Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1 = mid
    have hlo_le_hi : lo ≤ hi := by
      have h1 : loAbs ≤ hiAbs := by rw [← hloAbs_def, ← hhiAbs_def]; exact sub_le_add_nat _ _
      rw [← hlo_def, ← hhi_def]; simp only [nat_shr_eq, Nat.mul_eq, Nat.add_eq]
      exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul h1 h1)) (Nat.le_succ _)
    have hrad_nat : B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 :=
      natMax_mid_le (by rw [← hmid_def, nat_shr_eq]; simp only [Nat.add_eq, pow_one])
    clear hmid_def
    have hrad_real : ((B.natMax (Nat.sub mid lo) (Nat.sub hi mid) : ℕ) : ℝ) ≤
        ((hi : ℝ) - lo + 1) / 2 := by
      have hc := (Nat.cast_le (α := ℝ)).mpr ((Nat.mul_le_mul_right 2 hrad_nat).trans (Nat.div_mul_le_self _ 2))
      push_cast at hc
      rw [Nat.cast_sub hlo_le_hi] at hc
      linarith
    have hlo_lb : ((loAbs : ℝ) * loAbs) / 2 ^ 96 - 1 ≤ lo := by
      rw [← hlo_def]; simp only [Nat.mul_eq]
      have hs := (shr_bounds_nat (Nat.mul loAbs loAbs) 96).2
      simp only [Nat.mul_eq, Nat.cast_mul] at hs
      rw [div_sub_one hS.ne', div_le_iff₀ hS]
      linarith
    have hhi_ub : (hi : ℝ) ≤ ((hiAbs : ℝ) * hiAbs) / 2 ^ 96 + 1 := by
      rw [← hhi_def]; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_one]
      have hs := (shr_bounds_nat (Nat.mul hiAbs hiAbs) 96).1
      simp only [Nat.mul_eq, Nat.cast_mul] at hs
      have h1 : ((Nat.shiftRight (hiAbs * hiAbs) 96 : ℕ) : ℝ) ≤ ((hiAbs : ℝ) * hiAbs) / 2 ^ 96 :=
        (le_div_iff₀ hS).mpr hs
      linarith
    clear hlo_def hhi_def
    have hsq_diff : (hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs ≤ 4 * a.R * hiAbs := by
      rcases le_total (B.am a) a.R with hle | hle
      · have h0 : loAbs = 0 := by rw [← hloAbs_def]; exact Nat.sub_eq_zero_of_le hle
        have hhi_le : (hiAbs : ℝ) ≤ 2 * a.R := by
          rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add]
          have : (B.am a : ℝ) ≤ a.R := (Nat.cast_le (α := ℝ)).mpr hle
          linarith
        rw [h0, Nat.cast_zero, zero_mul, sub_zero]; nlinarith only [hhi_le, Nat.cast_nonneg (α := ℝ) hiAbs]
      · have hlo_cast : (loAbs : ℝ) = (B.am a : ℝ) - a.R := by
          rw [← hloAbs_def]; simp only [Nat.sub_eq, Nat.cast_sub hle]
        have hhi_cast : (hiAbs : ℝ) = (B.am a : ℝ) + a.R := by
          rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add]
        rw [hlo_cast, hhi_cast]; nlinarith only [Nat.cast_nonneg (α := ℝ) a.R]
    have hhi_K : (hiAbs : ℝ) / 2 ^ 96 ≤ K := by
      have : (hiAbs : ℝ) / 2 ^ 96 = |a.mid| + a.rad := by
        rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add, add_div, am_eq_abs_mid]; rfl
      linarith
    clear hloAbs_def hhiAbs_def
    have hstep : ((hi : ℝ) - lo + 1) / 2 ≤ 2 * K * a.R + 3 / 2 := by
      have h1 : (hi : ℝ) - lo ≤ ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96 + 2 := by linarith
      have h2 : ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96 ≤ 4 * K * a.R := by
        calc ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96
            ≤ (4 * (a.R : ℝ) * hiAbs) / 2 ^ 96 := div_le_div_of_nonneg_right hsq_diff hS.le
          _ = 4 * a.R * ((hiAbs : ℝ) / 2 ^ 96) := by ring
          _ ≤ 4 * K * a.R := by nlinarith only [hhi_K, Nat.cast_nonneg (α := ℝ) a.R]
      linarith
    have hfin := div_le_div_of_nonneg_right (hrad_real.trans hstep) hS.le
    have heq_rhs : (2 * K * (a.R : ℝ) + 3 / 2) / 2 ^ 96 =
        2 * K * a.rad + (3 / 2) / 2 ^ 96 := by unfold B.rad; ring
    rw [heq_rhs] at hfin
    linarith [show (3 / 2 : ℝ) / 2 ^ 96 ≤ 2 / 2 ^ 96 by norm_num]
  · rw [bsel_true, mk_rad_zero]
    positivity

theorem B_hull_rad_zero_ok_rad {a b : B}
    (haR : a.R = 0) (hbR : b.R = 0) (hle : a.M ≤ b.M) :
    (B.hull a b).ok = band a.ok b.ok ∧
    (B.hull a b).rad ≤ (b.mid - a.mid) / 2 + 3 / 2 ^ 96 ∧
    a.mid - 3 / 2 ^ 96 ≤ (B.hull a b).lbOf ∧
    (B.hull a b).ubOf ≤ b.mid + 3 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hmin : B.natMin (Nat.add a.M b.R) (Nat.add b.M a.R) = a.M := by
    rw [haR, hbR]; simp only [Nat.add_eq, Nat.add_zero]
    unfold B.natMin
    cases hb : Nat.blt a.M b.M
    · rw [bsel_false]
      have : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  have hmax : B.natMax (Nat.add a.M a.R) (Nat.add b.M b.R) = b.M := by
    rw [haR, hbR]; simp only [Nat.add_eq, Nat.add_zero]
    unfold B.natMax
    cases hb : Nat.blt a.M b.M
    · rw [bsel_false]
      have : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  refine ⟨rfl, ?_⟩
  unfold B.hull B.hullR
  rw [hmin, hmax, hsh]
  unfold B.fromShifted B.lbOf B.ubOf B.mid B.rad
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_eq_zero_of_le hle, nat_shr_eq, pow_one]
  have hm1 := Nat.div_mul_le_self (a.M + b.M) 2
  have hm2 := Nat.lt_div_mul_add (a := a.M + b.M) (b := 2) (by omega)
  have hr1 := Nat.div_mul_le_self (b.M - a.M) 2
  have hr2 := Nat.lt_div_mul_add (a := b.M - a.M) (b := 2) (by omega)
  set mQ := (a.M + b.M) / 2
  set rQ := (b.M - a.M) / 2
  have hm1R : (mQ : ℝ) * 2 ≤ (a.M : ℝ) + b.M := by exact_mod_cast hm1
  have hm2R : (a.M : ℝ) + b.M ≤ (mQ : ℝ) * 2 + 1 := by
    have : (a.M + b.M : ℕ) ≤ mQ * 2 + 1 := by omega
    exact_mod_cast this
  have hr1R : (rQ : ℝ) * 2 ≤ (b.M : ℝ) - a.M := by
    rw [← Nat.cast_sub hle]; exact_mod_cast hr1
  have hr2R : (b.M : ℝ) - a.M ≤ (rQ : ℝ) * 2 + 1 := by
    have : b.M - a.M ≤ rQ * 2 + 1 := by omega
    rw [← Nat.cast_sub hle]; exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have : ((rQ : ℝ) + 2) / 2 ^ 96 ≤ (((b.M : ℝ) - a.M) / 2 + 2) / 2 ^ 96 :=
      div_le_div_of_nonneg_right (by linarith) hS.le
    linarith [show (((b.M : ℝ) - a.M) / 2 + 2) / 2 ^ 96 =
      (((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96) / 2 + 2 / 2 ^ 96 by ring,
      show (2 : ℝ) / 2 ^ 96 ≤ 3 / 2 ^ 96 by norm_num]
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have hnum : (a.M : ℝ) - 2 ^ 192 - 3 ≤ ((mQ : ℝ) - 2 ^ 192) - ((rQ : ℝ) + 2) := by linarith
    have := div_le_div_of_nonneg_right hnum hS.le
    linarith [show ((a.M : ℝ) - 2 ^ 192 - 3) / 2 ^ 96 =
      ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 - 3 / 2 ^ 96 by ring,
      show (((mQ : ℝ) - 2 ^ 192) - ((rQ : ℝ) + 2)) / 2 ^ 96 =
        ((mQ : ℝ) - 2 ^ 192) / 2 ^ 96 - ((rQ : ℝ) + 2) / 2 ^ 96 by ring]
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have hnum : ((mQ : ℝ) - 2 ^ 192) + ((rQ : ℝ) + 2) ≤ (b.M : ℝ) - 2 ^ 192 + 3 := by linarith
    have := div_le_div_of_nonneg_right hnum hS.le
    linarith [show ((b.M : ℝ) - 2 ^ 192 + 3) / 2 ^ 96 =
      ((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 + 3 / 2 ^ 96 by ring,
      show (((mQ : ℝ) - 2 ^ 192) + ((rQ : ℝ) + 2)) / 2 ^ 96 =
        ((mQ : ℝ) - 2 ^ 192) / 2 ^ 96 + ((rQ : ℝ) + 2) / 2 ^ 96 by ring]

/-! ### Bounds on `|expTail|`, `|erfTail|`, `expNeg32`, and `erfInt32` -/

private theorem erf_rat_bound_all (m1 : ℕ) (hm : 1 ≤ m1) :
    (2 * m1 - 1) * 3 ≤ 1 * ((2 * m1 + 1) * m1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m1 = j + 1 := ⟨m1 - 1, by omega⟩
  have hsub : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
  rw [hsub]
  rcases j with _ | j
  · norm_num
  · nlinarith

private theorem erf_rat_bound_ge3 (m1 : ℕ) (hm : 3 ≤ m1) :
    (2 * m1 - 1) * 21 ≤ 5 * ((2 * m1 + 1) * m1) := by
  obtain ⟨j, rfl⟩ : ∃ j, m1 = j + 3 := ⟨m1 - 3, by omega⟩
  have hsub : 2 * (j + 3) - 1 = 2 * j + 5 := by omega
  rw [hsub]; nlinarith

theorem abs_expTail_le {u : ℝ} (hu0 : 0 ≤ u) (hu4 : u ≤ 4) :
    ∀ k m : ℕ, |expTail u k m| ≤ 80 := by
  have hge4 : ∀ m k : ℕ, 4 ≤ k → |expTail u k m| ≤ 5 := by
    intro m
    induction m with
    | zero => intro k _; rw [expTail_zero_right]; norm_num
    | succ m ih =>
      intro k hk
      rw [← expTail_step]
      have hk1 : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ 1 / 5 := by
        rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk1
      have hprod : |u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m| ≤ 4 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
        have h1 : u * ((k : ℝ) + 1)⁻¹ ≤ 4 * (1 / 5) :=
          mul_le_mul hu4 hinv (by positivity) (by norm_num)
        have h2 := ih (k + 1) (by omega)
        nlinarith [abs_nonneg (expTail u (k + 1) m)]
      linarith [abs_one_sub_le (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m)]
  have hk3 : ∀ m : ℕ, |expTail u 3 m| ≤ 6 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hge4 m 4 (by omega)
      have htri := abs_one_sub_le (u * ((3 : ℕ) + 1 : ℝ)⁻¹ * expTail u 4 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((3 : ℕ) : ℝ) + 1)⁻¹| = 1 / 4 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 4 m)]
  have hk2 : ∀ m : ℕ, |expTail u 2 m| ≤ 9 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk3 m
      have htri := abs_one_sub_le (u * ((2 : ℕ) + 1 : ℝ)⁻¹ * expTail u 3 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((2 : ℕ) : ℝ) + 1)⁻¹| = 1 / 3 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 3 m)]
  have hk1 : ∀ m : ℕ, |expTail u 1 m| ≤ 19 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk2 m
      have htri := abs_one_sub_le (u * ((1 : ℕ) + 1 : ℝ)⁻¹ * expTail u 2 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((1 : ℕ) : ℝ) + 1)⁻¹| = 1 / 2 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 2 m)]
  have hk0 : ∀ m : ℕ, |expTail u 0 m| ≤ 77 := by
    intro m; cases m with
    | zero => rw [expTail_zero_right]; norm_num
    | succ m =>
      rw [← expTail_step]; have h2 := hk1 m
      have htri := abs_one_sub_le (u * ((0 : ℕ) + 1 : ℝ)⁻¹ * expTail u 1 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hu0] at htri
      have hc : |(((0 : ℕ) : ℝ) + 1)⁻¹| = 1 := by norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (expTail u 1 m)]
  intro k m
  by_cases h4 : 4 ≤ k
  · exact (hge4 m k h4).trans (by norm_num)
  · interval_cases k
    · exact (hk0 m).trans (by norm_num)
    · exact (hk1 m).trans (by norm_num)
    · exact (hk2 m).trans (by norm_num)
    · exact (hk3 m).trans (by norm_num)

theorem abs_erfTail_le {w : ℝ} (hw0 : 0 ≤ w) (hw4 : w ≤ 4) :
    ∀ k m : ℕ, |erfTail w k m| ≤ 40 := by
  have hge2 : ∀ m k : ℕ, 2 ≤ k → |erfTail w k m| ≤ 21 := by
    intro m
    induction m with
    | zero => intro k _; rw [erfTail_zero_right]; norm_num
    | succ m ih =>
      intro k hk
      rw [← erfTail_step]
      set m1 := k + 1
      have hrat : ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ) ≤ 5 / 21 := by
        have hpos : (0 : ℝ) < (((2 * m1 + 1) * m1 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hpos (by norm_num)]
        exact_mod_cast erf_rat_bound_ge3 m1 (by omega)
      have hrat_nn : 0 ≤ ((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ) := by positivity
      have h2 := ih (k + 1) (by omega)
      have hprod : |w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) * erfTail w (k + 1) m| ≤ 20 := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hrat_nn]
        have h1 : w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) ≤ 4 * (5 / 21) :=
          mul_le_mul hw4 hrat hrat_nn (by norm_num)
        nlinarith [abs_nonneg (erfTail w (k + 1) m)]
      linarith [abs_one_sub_le (w * (((2 * m1 - 1 : ℕ) : ℝ) / (((2 * m1 + 1) * m1 : ℕ) : ℝ)) * erfTail w (k + 1) m)]
  have hk1 : ∀ m : ℕ, |erfTail w 1 m| ≤ 27 := by
    intro m; cases m with
    | zero => rw [erfTail_zero_right]; norm_num
    | succ m =>
      rw [← erfTail_step]
      have h2 := hge2 m 2 (by omega)
      have htri := abs_one_sub_le
        (w * (((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ)) * erfTail w 2 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hw0] at htri
      have hc : |(((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ))| = 3 / 10 := by
        norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (erfTail w 2 m)]
  have hk0 : ∀ m : ℕ, |erfTail w 0 m| ≤ 37 := by
    intro m; cases m with
    | zero => rw [erfTail_zero_right]; norm_num
    | succ m =>
      rw [← erfTail_step]
      have h2 := hk1 m
      have htri := abs_one_sub_le
        (w * (((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ)) * erfTail w 1 m)
      rw [abs_mul, abs_mul, abs_of_nonneg hw0] at htri
      have hc : |(((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ))| = 1 / 3 := by
        norm_num
      rw [hc] at htri; nlinarith [abs_nonneg (erfTail w 1 m)]
  intro k m
  by_cases h2 : 2 ≤ k
  · exact (hge2 m k h2).trans (by norm_num)
  · interval_cases k
    · exact (hk0 m).trans (by norm_num)
    · exact (hk1 m).trans (by norm_num)

private theorem invIntB_ok_rad {k : ℕ} (hk : k < 31) :
    (invIntB k).ok = true ∧ (invIntB k).R = 3 := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

private theorem erfRatioB_ok_rad {k : ℕ} (hk : k < 31) :
    (erfRatioB k).ok = true ∧ (erfRatioB k).R = 1 := by
  interval_cases k <;> exact ⟨rfl, rfl⟩

theorem expNeg32_ok_rad {uB : B} {u : ℝ}
    (hok : uB.ok = true) (hu : Bmem uB u)
    (hlb : 0 ≤ uB.lbOf) (hub : uB.ubOf ≤ 4) (hrad : uB.rad ≤ 1 / 2 ^ 30) :
    (expNeg32 uB).ok = true ∧
    (expNeg32 uB).rad ≤ 2 ^ 46 / 2 ^ 96 + 2 ^ 24 * uB.rad + 2 ^ 30 / 2 ^ 96 := by
  have hu_in := (Bin_iff_Icc uB u).mp (hu hok)
  have hu0 : 0 ≤ u := hlb.trans hu_in.1
  have hu4 : u ≤ 4 := hu_in.2.trans hub
  have huB_rad_nn : 0 ≤ uB.rad := by unfold B.rad; positivity
  have huB_abs : |uB.mid| + uB.rad ≤ 5 := by
    have hlb' := hlb; have hub' := hub
    unfold B.lbOf at hlb'; unfold B.ubOf at hub'
    rw [abs_of_nonneg (by linarith)]; linarith
  let eps : ℝ := 5 * uB.rad + 20 / 2 ^ 96
  have heps_nn : 0 ≤ eps := by dsimp only [eps]; positivity
  have heps_le : eps ≤ 1 / 2 ^ 26 := by dsimp only [eps]; norm_num at hrad ⊢; linarith
  have hstep : ∀ (k m : ℕ) (accB : B), k + m = 31 →
      accB.ok = true → Bmem accB (expTail u k m) →
      accB.rad ≤ (5 : ℝ) ^ (4 - min k 4) * (m : ℝ) * (100 * eps) →
      (expNegHorner uB k accB).ok = true ∧
      (expNegHorner uB k accB).rad ≤ 625 * 31 * (100 * eps) := by
    intro k
    induction k with
    | zero =>
      intro m accB hkm ha_ok _ ha_rad
      rw [expNegHorner_zero]
      have hm : m = 31 := by omega
      subst hm
      have hc : (5 : ℝ) ^ (4 - min 0 4) = 625 := by norm_num
      rw [hc, Nat.cast_ofNat] at ha_rad
      exact ⟨ha_ok, ha_rad⟩
    | succ k ih =>
      intro m accB hkm ha_ok hacc ha_rad
      have hk31 : k < 31 := by omega
      have hm31 : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
      have ha_rad1 : accB.rad ≤ 1 := by
        have hpow : (5 : ℝ) ^ (4 - min (k + 1) 4) ≤ 625 := by
          have : 4 - min (k + 1) 4 ≤ 4 := by omega
          exact (pow_le_pow_right₀ (by norm_num) this).trans_eq (by norm_num)
        have h1 : accB.rad ≤ 625 * 31 * (100 * eps) := by
          calc accB.rad ≤ (5 : ℝ) ^ (4 - min (k + 1) 4) * (m : ℝ) * (100 * eps) := ha_rad
            _ ≤ 625 * 31 * (100 * eps) := by
              nlinarith [mul_le_mul hpow hm31 (Nat.cast_nonneg (α := ℝ) m) (by norm_num)]
        norm_num at heps_le ⊢; linarith
      rw [expNegHorner_succ]
      obtain ⟨hi_ok, hi_R⟩ := invIntB_ok_rad hk31
      have hk1_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hinv_mem : Bmem (invIntB k) (((k : ℝ) + 1)⁻¹) := by
        rw [invIntB_eq]
        have hcast : ((Int.ofNat (k + 1) : Int) : ℝ) = (k : ℝ) + 1 := by
          change ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1; push_cast; ring
        rw [← hcast]; exact Bmem_inv (Bmem_ofInt (Int.ofNat (k + 1)))
      have hinv_in : |((k : ℝ) + 1)⁻¹ - (invIntB k).mid| ≤ 3 / 2 ^ 96 := by
        have := hinv_mem hi_ok; unfold Bin B.rad at this; rwa [hi_R, Nat.cast_ofNat] at this
      have hinv_abs : |(invIntB k).mid| + (invIntB k).rad ≤ 2 := by
        have h1 : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
        have h2 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
        have hr : (invIntB k).rad = 3 / 2 ^ 96 := by unfold B.rad; rw [hi_R, Nat.cast_ofNat]
        have htri := abs_le_abs_sub_add (invIntB k).mid (((k : ℝ) + 1)⁻¹)
        rw [abs_of_nonneg h1] at htri
        have h396 : (3 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
        linarith
      obtain ⟨hp1_ok, hp1_rad⟩ := B_mul_ok_rad huB_abs hinv_abs (by norm_num) (by norm_num)
      rw [hok, hi_ok] at hp1_ok; simp only [band] at hp1_ok
      have hp1_mem : Bmem (B.mul uB (invIntB k)) (u * ((k : ℝ) + 1)⁻¹) := Bmem_mul hu hinv_mem
      have hp1_rad_eps : (B.mul uB (invIntB k)).rad ≤ eps := by
        have hr : (invIntB k).rad = 3 / 2 ^ 96 := by unfold B.rad; rw [hi_R, Nat.cast_ofNat]
        dsimp only [eps]; rw [hr] at hp1_rad; linarith
      let A : ℝ := if 4 ≤ k then 1 else 5
      have hA_bound : |(B.mul uB (invIntB k)).mid| + (B.mul uB (invIntB k)).rad ≤ A := by
        have hin := hp1_mem hp1_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul uB (invIntB k)).mid (u * ((k : ℝ) + 1)⁻¹)
        rw [abs_of_nonneg (mul_nonneg hu0 (by positivity))] at htri
        have heps_10 : eps ≤ 1 / 20 := le_trans heps_le (by norm_num)
        dsimp only [A]; split_ifs with hk4
        · have hk5 : (5 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk4
          have hinv5 : ((k : ℝ) + 1)⁻¹ ≤ 1 / 5 := by
            rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk5
          have hu_inv : u * ((k : ℝ) + 1)⁻¹ ≤ 4 / 5 := by
            have := mul_le_mul hu4 hinv5 (by positivity) (by norm_num); linarith
          linarith
        · have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
          have hu_inv : u * ((k : ℝ) + 1)⁻¹ ≤ 4 := by
            have := mul_le_mul hu4 hinv1 (by positivity) (by norm_num); linarith
          linarith
      have hacc_val := abs_expTail_le hu0 hu4 (k + 1) m
      have hacc_abs : |accB.mid| + accB.rad ≤ 82 := by
        have hin := hacc ha_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add accB.mid (expTail u (k + 1) m)
        linarith
      obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad hA_bound hacc_abs
        (by dsimp only [A]; split_ifs <;> norm_num) (by norm_num)
      rw [hp1_ok, ha_ok] at hp2_ok; simp only [band] at hp2_ok
      have hp2_mem : Bmem (B.mul (B.mul uB (invIntB k)) accB)
          (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m) := Bmem_mul hp1_mem hacc
      have hp2_rad_le : (B.mul (B.mul uB (invIntB k)) accB).rad ≤ A * accB.rad + 100 * eps := by
        have h4eps : (4 : ℝ) / 2 ^ 96 ≤ 8 * eps := by dsimp only [eps]; linarith [huB_rad_nn]
        linarith [mul_le_mul_of_nonneg_left hp1_rad_eps (by norm_num : (0 : ℝ) ≤ 82)]
      have hp2_mid_le : |(B.mul (B.mul uB (invIntB k)) accB).mid| ≤ 400 := by
        have hin := hp2_mem hp2_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul (B.mul uB (invIntB k)) accB).mid
          (u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m)
        have hval : |u * ((k : ℝ) + 1)⁻¹ * expTail u (k + 1) m| ≤ 320 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu0, abs_of_nonneg (by positivity)]
          have hinv1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1_ge1
          have h1 : u * ((k : ℝ) + 1)⁻¹ ≤ 4 := by
            have := mul_le_mul hu4 hinv1 (by positivity) (by norm_num); linarith
          nlinarith [abs_nonneg (expTail u (k + 1) m)]
        have hA5 : A ≤ 5 := by dsimp only [A]; split_ifs <;> norm_num
        have heps_small : 100 * eps ≤ 1 := by
          have : eps ≤ 1 / 100 := le_trans heps_le (by norm_num)
          linarith
        nlinarith [show 0 ≤ accB.rad by unfold B.rad; positivity]
      have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
        unfold B.one B.mid B.rad B.cO B.cS; constructor <;> norm_num
      obtain ⟨hsub_ok, hsub_rad⟩ := B_sub_ok_rad (a := B.one)
        (by linarith)
        (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul (B.mul uB (invIntB k)) accB).mid])
      rw [B.one_exact.1, hp2_ok] at hsub_ok; simp only [band] at hsub_ok
      rw [h1_mid.2, zero_add] at hsub_rad
      have hsub_mem : Bmem (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)) (expTail u k (m + 1)) := by
        rw [← expTail_step]; exact Bmem_sub Bmem_one hp2_mem
      have hsub_inv : (B.sub B.one (B.mul (B.mul uB (invIntB k)) accB)).rad ≤
          (5 : ℝ) ^ (4 - min k 4) * ((m + 1 : ℕ) : ℝ) * (100 * eps) := by
        rw [hsub_rad, Nat.cast_add, Nat.cast_one]
        by_cases hk4 : 4 ≤ k
        · have hm1 : 4 - min (k + 1) 4 = 0 := by omega
          have hm2 : 4 - min k 4 = 0 := by omega
          have hA1 : A = 1 := if_pos hk4
          rw [hm1, pow_zero, one_mul] at ha_rad
          rw [hm2, pow_zero, one_mul]
          rw [hA1, one_mul] at hp2_rad_le
          linarith
        · have hA5 : A = 5 := if_neg hk4
          rw [hA5] at hp2_rad_le
          interval_cases k
          · have c1 : (5 : ℝ) ^ (4 - min (0 + 1) 4) = 125 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 0 4) = 625 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (1 + 1) 4) = 25 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 1 4) = 125 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (2 + 1) 4) = 5 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 2 4) = 25 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (5 : ℝ) ^ (4 - min (3 + 1) 4) = 1 := by norm_num
            have c2 : (5 : ℝ) ^ (4 - min 3 4) = 5 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
      exact ih (m + 1) _ (by omega) hsub_ok hsub_mem hsub_inv
  have h1_rad : B.one.rad = 0 := by unfold B.one B.rad; simp
  have h1_mem : Bmem B.one (expTail u 31 0) := by rw [expTail_zero_right]; exact Bmem_one
  obtain ⟨hp_ok, hp_rad⟩ := hstep 31 0 B.one rfl B.one_exact.1 h1_mem (by rw [h1_rad]; simp)
  have hnn_ok : B.nonneg uB = true := nonneg_of_zero_le hok hlb
  have hle4_ok : B.le uB B.four = true :=
    le_true_of_ubOf_le_lbOf hok B.four_exact.1 (hub.trans_eq B.four_exact.2.1.symm)
  unfold expNeg32; dsimp only []
  refine ⟨by rw [hnn_ok, hle4_ok, hp_ok]; rfl, ?_⟩
  unfold B.rad at hp_rad ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  have hsh : ((Nat.shiftLeft 1 46 : ℕ) : ℝ) = 2 ^ 46 := by rw [nat_shl_eq]; norm_num
  rw [hsh, add_div]
  dsimp only [eps] at hp_rad
  unfold B.rad at hp_rad
  have h24 : (625 : ℝ) * 31 * (100 * (5 * ((uB.R : ℝ) / 2 ^ 96) + 20 / 2 ^ 96)) ≤
      2 ^ 24 * ((uB.R : ℝ) / 2 ^ 96) + 2 ^ 30 / 2 ^ 96 := by
    have hc1 : (625 : ℝ) * 31 * 500 ≤ 2 ^ 24 := by norm_num
    have hc2 : (625 : ℝ) * 31 * 2000 ≤ 2 ^ 30 := by norm_num
    have hR_nn : 0 ≤ (uB.R : ℝ) / 2 ^ 96 := by positivity
    nlinarith
  linarith

theorem erfInt32_ok_rad {eB : B}
    (hok : eB.ok = true) (hR : eB.R = 0)
    (he_lo : 1 / 4 ≤ eB.mid) (he_hi : eB.mid ≤ 195 / 100) :
    (erfInt32 eB).ok = true ∧ (erfInt32 eB).rad ≤ 3 / 2 ^ 51 := by
  have he_rad : eB.rad = 0 := by unfold B.rad; rw [hR]; simp
  have he_mem : Bmem eB eB.mid := Bmem_mid_of_rad_zero
  have hneq0 : B.exactEq eB B.zero = false := by
    cases heq : B.exactEq eB B.zero
    · rfl
    · exfalso; have := B.exactEq_sound heq he_mem Bmem_zero; linarith
  have hnn_ok : B.nonneg eB = true :=
    nonneg_of_zero_le hok (by unfold B.lbOf; rw [he_rad]; linarith)
  have hle2_ok : B.le eB B.two = true :=
    le_true_of_ubOf_le_lbOf hok B.two_exact.1
      (by unfold B.ubOf; rw [B.two_exact.2.1, he_rad]; linarith)
  obtain ⟨hw_ok, hw_rad⟩ := B_sq_ok_rad (a := eB) (K := 2)
    (by rw [he_rad, abs_of_nonneg (by linarith)]; linarith)
  rw [hok] at hw_ok; rw [he_rad, mul_zero, zero_add] at hw_rad
  generalize hwB_def : B.sq eB = wB at hw_ok hw_rad
  generalize hw_def : eB.mid ^ 2 = w
  have hw0 : 0 ≤ w := by rw [← hw_def]; exact sq_nonneg _
  have hw4 : w ≤ 4 := by rw [← hw_def]; nlinarith
  have hw_mem : Bmem wB w := by rw [← hwB_def, ← hw_def]; exact Bmem_sq he_mem
  clear hw_def
  have hw_abs : |wB.mid| + wB.rad ≤ 5 := by
    have hin := hw_mem hw_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add wB.mid w
    rw [abs_of_nonneg hw0] at htri
    have h296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
    linarith
  generalize heps_def : ((20 : ℝ) / 2 ^ 96) = eps
  have heps_val : eps = 20 / 2 ^ 96 := heps_def.symm
  clear heps_def
  have heps_nn : 0 ≤ eps := by rw [heps_val]; positivity
  have hstep : ∀ (k m : ℕ) (accB : B), k + m = 31 →
      accB.ok = true → Bmem accB (erfTail w k m) →
      accB.rad ≤ (2 : ℝ) ^ (2 - min k 2) * (m : ℝ) * (60 * eps) →
      (erfIntHorner wB k accB).ok = true ∧
      (erfIntHorner wB k accB).rad ≤ 4 * 31 * (60 * eps) := by
    intro k
    induction k with
    | zero =>
      intro m accB hkm ha_ok _ ha_rad
      rw [erfIntHorner_zero]
      have hm : m = 31 := by omega
      subst hm
      have hc : (2 : ℝ) ^ (2 - min 0 2) = 4 := by norm_num
      rw [hc, Nat.cast_ofNat] at ha_rad
      exact ⟨ha_ok, ha_rad⟩
    | succ k ih =>
      intro m accB hkm ha_ok hacc ha_rad
      have hk31 : k < 31 := by omega
      have hm31 : (m : ℝ) ≤ 31 := by exact_mod_cast (by omega : m ≤ 31)
      have ha_rad1 : accB.rad ≤ 1 := by
        have hpow : (2 : ℝ) ^ (2 - min (k + 1) 2) ≤ 4 := by
          have : 2 - min (k + 1) 2 ≤ 2 := by omega
          exact (pow_le_pow_right₀ (by norm_num) this).trans_eq (by norm_num)
        have h1 : accB.rad ≤ 4 * 31 * (60 * eps) := by
          calc accB.rad ≤ (2 : ℝ) ^ (2 - min (k + 1) 2) * (m : ℝ) * (60 * eps) := ha_rad
            _ ≤ 4 * 31 * (60 * eps) := by
              nlinarith [mul_le_mul hpow hm31 (Nat.cast_nonneg (α := ℝ) m) (by norm_num)]
        have he1 : 4 * 31 * (60 * eps) ≤ 1 := by rw [heps_val]; norm_num
        exact h1.trans he1
      rw [erfIntHorner_succ]
      obtain ⟨hr_ok, hr_R⟩ := erfRatioB_ok_rad hk31
      generalize hrat_def :
        ((2 * (k + 1) - 1 : ℕ) : ℝ) / (((2 * (k + 1) + 1) * (k + 1) : ℕ) : ℝ) = rat
      have hrat_mem : Bmem (erfRatioB k) rat := by
        rw [← hrat_def, erfRatioB_eq]
        simpa [Nat.add_eq, Nat.sub_eq, Nat.mul_eq] using
          Bmem_ofRat (Int.ofNat (2 * (k + 1) - 1)) ((2 * (k + 1) + 1) * (k + 1))
      have hrat_nn : 0 ≤ rat := by rw [← hrat_def]; positivity
      have hrat_le1 : rat ≤ 1 / 3 := by
        rw [← hrat_def, div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast erf_rat_bound_all (k + 1) (by omega)
      have hrat_in : |rat - (erfRatioB k).mid| ≤ 1 / 2 ^ 96 := by
        have := hrat_mem hr_ok; unfold Bin B.rad at this; rwa [hr_R, Nat.cast_one] at this
      have hrat_abs : |(erfRatioB k).mid| + (erfRatioB k).rad ≤ 1 := by
        have hr : (erfRatioB k).rad = 1 / 2 ^ 96 := by unfold B.rad; rw [hr_R]; simp
        have htri := abs_le_abs_sub_add (erfRatioB k).mid rat
        rw [abs_of_nonneg hrat_nn] at htri
        have h196 : (1 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
        linarith
      obtain ⟨hp1_ok, hp1_rad⟩ := B_mul_ok_rad hw_abs hrat_abs (by norm_num) (by norm_num)
      rw [hw_ok, hr_ok] at hp1_ok; simp only [band] at hp1_ok
      have hp1_mem : Bmem (B.mul wB (erfRatioB k)) (w * rat) := Bmem_mul hw_mem hrat_mem
      have hp1_rad_eps : (B.mul wB (erfRatioB k)).rad ≤ eps := by
        have hr : (erfRatioB k).rad = 1 / 2 ^ 96 := by unfold B.rad; rw [hr_R]; simp
        rw [heps_val]; rw [hr] at hp1_rad; linarith
      generalize hA_def : (if 2 ≤ k then (1 : ℝ) else 2) = A
      have hA_bound : |(B.mul wB (erfRatioB k)).mid| + (B.mul wB (erfRatioB k)).rad ≤ A := by
        have hin := hp1_mem hp1_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul wB (erfRatioB k)).mid (w * rat)
        rw [abs_of_nonneg (mul_nonneg hw0 hrat_nn)] at htri
        have heps_small : eps ≤ 1 / 100 := by rw [heps_val]; norm_num
        rw [← hA_def]; split_ifs with hk2
        · have hrat2 : rat ≤ 5 / 21 := by
            rw [← hrat_def, div_le_div_iff₀ (by positivity) (by norm_num)]
            exact_mod_cast erf_rat_bound_ge3 (k + 1) (by omega)
          have hwr : w * rat ≤ 20 / 21 := by
            have := mul_le_mul hw4 hrat2 hrat_nn (by norm_num); linarith
          linarith
        · have hwr : w * rat ≤ 4 / 3 := by
            have := mul_le_mul hw4 hrat_le1 hrat_nn (by norm_num); linarith
          linarith
      have hacc_val := abs_erfTail_le hw0 hw4 (k + 1) m
      have hacc_abs : |accB.mid| + accB.rad ≤ 42 := by
        have hin := hacc ha_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add accB.mid (erfTail w (k + 1) m)
        linarith
      obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad hA_bound hacc_abs
        (by rw [← hA_def]; split_ifs <;> norm_num) (by norm_num)
      rw [hp1_ok, ha_ok] at hp2_ok; simp only [band] at hp2_ok
      have hp2_mem : Bmem (B.mul (B.mul wB (erfRatioB k)) accB)
          (w * rat * erfTail w (k + 1) m) := Bmem_mul hp1_mem hacc
      have hp2_rad_le : (B.mul (B.mul wB (erfRatioB k)) accB).rad ≤ A * accB.rad + 60 * eps := by
        have h4eps : (4 : ℝ) / 2 ^ 96 ≤ 18 * eps := by rw [heps_val]; norm_num
        linarith [mul_le_mul_of_nonneg_left hp1_rad_eps (by norm_num : (0 : ℝ) ≤ 42)]
      have hp2_mid_le : |(B.mul (B.mul wB (erfRatioB k)) accB).mid| ≤ 100 := by
        have hin := hp2_mem hp2_ok; unfold Bin at hin
        have htri := abs_le_abs_sub_add (B.mul (B.mul wB (erfRatioB k)) accB).mid
          (w * rat * erfTail w (k + 1) m)
        have hwr : w * rat ≤ 4 / 3 := by
          have := mul_le_mul hw4 hrat_le1 hrat_nn (by norm_num); linarith
        have hval : |w * rat * erfTail w (k + 1) m| ≤ 80 := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hrat_nn]
          have := mul_le_mul hwr hacc_val (abs_nonneg _) (by norm_num)
          linarith
        have hA2 : A ≤ 2 := by rw [← hA_def]; split_ifs <;> norm_num
        have he60 : 60 * eps ≤ 1 := by rw [heps_val]; norm_num
        nlinarith [show 0 ≤ accB.rad by unfold B.rad; positivity]
      have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
        unfold B.one B.mid B.rad B.cO B.cS; constructor <;> norm_num
      obtain ⟨hsub_ok, hsub_rad⟩ := B_sub_ok_rad (a := B.one)
        (by linarith)
        (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul (B.mul wB (erfRatioB k)) accB).mid])
      rw [B.one_exact.1, hp2_ok] at hsub_ok; simp only [band] at hsub_ok
      rw [h1_mid.2, zero_add] at hsub_rad
      have hsub_mem : Bmem (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)) (erfTail w k (m + 1)) := by
        rw [← erfTail_step, hrat_def]; exact Bmem_sub Bmem_one hp2_mem
      have hsub_inv : (B.sub B.one (B.mul (B.mul wB (erfRatioB k)) accB)).rad ≤
          (2 : ℝ) ^ (2 - min k 2) * ((m + 1 : ℕ) : ℝ) * (60 * eps) := by
        rw [hsub_rad, Nat.cast_add, Nat.cast_one]
        by_cases hk2 : 2 ≤ k
        · have hm1' : 2 - min (k + 1) 2 = 0 := by omega
          have hm2' : 2 - min k 2 = 0 := by omega
          have hA1 : A = 1 := by rw [← hA_def]; exact if_pos hk2
          rw [hm1', pow_zero, one_mul] at ha_rad
          rw [hm2', pow_zero, one_mul]
          rw [hA1, one_mul] at hp2_rad_le
          linarith
        · have hA2 : A = 2 := by rw [← hA_def]; exact if_neg hk2
          rw [hA2] at hp2_rad_le
          interval_cases k
          · have c1 : (2 : ℝ) ^ (2 - min (0 + 1) 2) = 2 := by norm_num
            have c2 : (2 : ℝ) ^ (2 - min 0 2) = 4 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
          · have c1 : (2 : ℝ) ^ (2 - min (1 + 1) 2) = 1 := by norm_num
            have c2 : (2 : ℝ) ^ (2 - min 1 2) = 2 := by norm_num
            rw [c1] at ha_rad; rw [c2]; linarith
      exact ih (m + 1) _ (by omega) hsub_ok hsub_mem hsub_inv
  have h1_rad : B.one.rad = 0 := by unfold B.one B.rad; simp
  have h1_mem : Bmem B.one (erfTail w 31 0) := by rw [erfTail_zero_right]; exact Bmem_one
  obtain ⟨hq_ok, hq_rad⟩ := hstep 31 0 B.one rfl B.one_exact.1 h1_mem (by rw [h1_rad]; simp)
  have hq_mem : Bmem (erfIntHorner wB 31 B.one) (erfTail w 0 31) :=
    Bmem_erfIntHorner hw_mem 31 0 h1_mem
  have hq_abs : |(erfIntHorner wB 31 B.one).mid| + (erfIntHorner wB 31 B.one).rad ≤ 42 := by
    have hin := hq_mem hq_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (erfIntHorner wB 31 B.one).mid (erfTail w 0 31)
    have hv := abs_erfTail_le hw0 hw4 0 31
    have hq1 : (erfIntHorner wB 31 B.one).rad ≤ 1 := by
      refine hq_rad.trans ?_; rw [heps_val]; norm_num
    linarith
  obtain ⟨hpoly_ok, hpoly_rad⟩ := B_mul_ok_rad (a := eB) (A := 2)
    (by rw [he_rad, abs_of_nonneg (by linarith)]; linarith) hq_abs (by norm_num) (by norm_num)
  rw [hok, hq_ok] at hpoly_ok; simp only [band] at hpoly_ok
  rw [he_rad] at hpoly_rad
  unfold erfInt32; dsimp only []
  rw [hneq0, bsel_false, hwB_def]
  clear hwB_def
  refine ⟨by rw [hnn_ok, hle2_ok, hpoly_ok]; rfl, ?_⟩
  unfold B.rad at hpoly_rad hq_rad ⊢
  simp only [Nat.add_eq, Nat.cast_add]
  have hsh : ((Nat.shiftLeft 1 46 : ℕ) : ℝ) = 2 ^ 46 := by rw [nat_shl_eq]; norm_num
  rw [hsh, add_div]
  rw [heps_val] at hq_rad
  have hnum : (2 : ℝ) ^ 46 / 2 ^ 96 + (2 * (4 * 31 * (60 * (20 / 2 ^ 96))) + 4 / 2 ^ 96) ≤
      3 / 2 ^ 51 := by norm_num
  linarith

/-! ## 3. Fixed-Point 60-Bit Horner Loops `expNeg60Loop` and `erfQ60Loop` -/

theorem brecLoop_add {α : Type} (step : Nat → α → α) (a b : Nat) (acc : α) :
    brecLoop step (a + b) acc =
      brecLoop step a (brecLoop (fun k => step (a + k)) b acc) := by
  induction b generalizing acc with
  | zero => simp [brecLoop_zero]
  | succ b ih => rw [Nat.add_succ, brecLoop_succ, brecLoop_succ, ih]

private def exp60StepFn (u60 : Nat) (k : Nat) (acc : Nat) : Nat :=
  Nat.sub (Nat.shiftLeft 1 60)
    (Nat.div (Nat.mul u60 acc) (Nat.shiftLeft (k + 1) 60))

private theorem expNeg60Loop_eq_brecLoop (u60 t acc : Nat) :
    expNeg60Loop u60 t acc = brecLoop (exp60StepFn u60) t acc := by
  have hf : expNeg60Loop._f u60 = brecLoop._f (exp60StepFn u60) := by
    funext x f a; cases x <;> rfl
  delta expNeg60Loop brecLoop; rw [hf]

private def erfQ60StepFn (w60 : Nat) (k : Nat) (acc : Nat) : Nat :=
  let m := k + 1
  let num := 2 * m - 1
  let den := (2 * m + 1) * m
  Nat.sub (Nat.shiftLeft 1 60)
    (Nat.div (Nat.mul (Nat.mul w60 num) acc) (Nat.shiftLeft den 60))

private theorem erfQ60Loop_eq_brecLoop (w60 t acc : Nat) :
    erfQ60Loop w60 t acc = brecLoop (erfQ60StepFn w60) t acc := by
  have hf : erfQ60Loop._f w60 = brecLoop._f (erfQ60StepFn w60) := by
    funext x f a; cases x <;> rfl
  delta erfQ60Loop brecLoop; rw [hf]

private theorem nat_fp60_step {num60 den acc : ℕ} (hden : 0 < den)
    (hbound : ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) ≤ 1) :
    Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60)) ≤ 2 ^ 60 ∧
    |(Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60)) : ℝ) / 2 ^ 60 -
      (1 - ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 := by
  set out := Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60))
  have hs60 : Nat.shiftLeft 1 60 = 2 ^ 60 := by rw [nat_shl_eq, Nat.one_mul]
  have hd60 : Nat.shiftLeft den 60 = den * 2 ^ 60 := nat_shl_eq den 60
  have hd_pos : 0 < den * 2 ^ 60 := Nat.mul_pos hden (by positivity)
  have hdR_pos : (0 : ℝ) < (den : ℝ) * 2 ^ 60 := by
    have : ((den * 2 ^ 60 : ℕ) : ℝ) = (den : ℝ) * 2 ^ 60 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← this]; exact_mod_cast hd_pos
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  set q := (num60 * acc) / (den * 2 ^ 60)
  have hq1 := Nat.div_mul_le_self (num60 * acc) (den * 2 ^ 60)
  have hq2 := Nat.lt_div_mul_add (a := num60 * acc) (b := den * 2 ^ 60) hd_pos
  have hq1R : (q : ℝ) * ((den : ℝ) * 2 ^ 60) ≤ (num60 : ℝ) * acc := by
    have hcast : ((q * (den * 2 ^ 60) : ℕ) : ℝ) ≤ ((num60 * acc : ℕ) : ℝ) := by exact_mod_cast hq1
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hcast
  have hq2R : (num60 : ℝ) * acc < ((q : ℝ) + 1) * ((den : ℝ) * 2 ^ 60) := by
    have hcast : ((num60 * acc : ℕ) : ℝ) < ((q * (den * 2 ^ 60) + den * 2 ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast hq2
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith
  have hprod_le : (num60 : ℝ) * acc ≤ ((den : ℝ) * 2 ^ 60) * 2 ^ 60 := by
    have : ((num60 : ℝ) * acc) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) =
        ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) := by ring
    rw [← this, div_le_one (by positivity)] at hbound
    exact hbound
  have hq_le : q ≤ 2 ^ 60 := by
    have h1 : (q : ℝ) * ((den : ℝ) * 2 ^ 60) ≤ (2 ^ 60 : ℝ) * ((den : ℝ) * 2 ^ 60) := by linarith
    have h2 : (q : ℝ) ≤ ((2 ^ 60 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact le_of_mul_le_mul_right h1 hdR_pos
    exact_mod_cast h2
  have hout_eq : out = 2 ^ 60 - q := by
    dsimp only [out, q]
    rw [hs60, hd60, Nat.mul_eq, nat_div_eq, Nat.sub_eq]
  refine ⟨by rw [hout_eq]; exact Nat.sub_le _ _, ?_⟩
  rw [hout_eq, Nat.cast_sub hq_le, Nat.cast_pow, Nat.cast_ofNat]
  have hq_div_le : (q : ℝ) / 2 ^ 60 ≤ ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) := by
    rw [show ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) =
      ((num60 : ℝ) * acc) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) by ring]
    rw [div_le_div_iff₀ hS60 (mul_pos hdR_pos hS60)]
    linarith
  have hq_div_ge : ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) - 1 / 2 ^ 60 ≤
      (q : ℝ) / 2 ^ 60 := by
    rw [show ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) - 1 / 2 ^ 60 =
      (((num60 : ℝ) * acc) - (den : ℝ) * 2 ^ 60) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) by field_simp]
    rw [div_le_div_iff₀ (mul_pos hdR_pos hS60) hS60]
    linarith
  rw [show ((2 : ℝ) ^ 60 - q) / 2 ^ 60 = 1 - (q : ℝ) / 2 ^ 60 by ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem pow_div_factorial_anti {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 4)
    {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    w ^ b / (b.factorial : ℝ) ≤ w ^ a / (a.factorial : ℝ) := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : a ≤ m := hm
    refine le_trans ?_ ih
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (4 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ m + 1)
    have h1 : w / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (hw.trans hm1)
    have heq : (w ^ m * w) / (((m : ℝ) + 1) * (m.factorial : ℝ)) =
        (w ^ m / (m.factorial : ℝ)) * (w / ((m : ℝ) + 1)) := by
      rw [div_mul_div_comm, mul_comm (m.factorial : ℝ)]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)

private theorem fp_horner_err_step {a' c a t E E' C : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ C)
    (hstep : |a' - (1 - c * a)| ≤ 1 / 2 ^ 60)
    (herr : |a - t| ≤ E)
    (hbound : 1 / 2 ^ 60 + C * E ≤ E') :
    |a' - (1 - c * t)| ≤ E' := by
  have hid : a' - (1 - c * t) = (a' - (1 - c * a)) + (-(c * (a - t))) := by ring
  rw [hid]
  have htri := abs_add_le (a' - (1 - c * a)) (-(c * (a - t)))
  rw [abs_neg, abs_mul, abs_of_nonneg hc0] at htri
  have hmul : c * |a - t| ≤ C * E := mul_le_mul hc herr (abs_nonneg _) (hc0.trans hc)
  linarith

private theorem fp_cond_of_tail_prod {c a t E P : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 4) (ht : c * t ≤ P) (herr : |a - t| ≤ E)
    (hPE : P + 4 * E ≤ 1) : c * a ≤ 1 := by
  have h1 : a ≤ t + E := by linarith [(abs_le.mp herr).2]
  have h2 : c * a ≤ c * (t + E) := mul_le_mul_of_nonneg_left h1 hc0
  have h3 : c * E ≤ 4 * E := mul_le_mul_of_nonneg_right hc (le_trans (abs_nonneg _) herr)
  linarith

theorem expNeg60Loop_approx {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10) :
    |(expNeg60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      expPartSum (n + 1) ((w60 : ℝ) / 2 ^ 60)| ≤ 150 / 2 ^ 60 := by
  generalize hs60_def : Nat.shiftLeft 1 60 = s60
  generalize hw_def : ((w60 : ℝ) / 2 ^ 60) = w at hw ⊢
  have hw0 : 0 ≤ w := by rw [← hw_def]; positivity
  obtain ⟨m0, rfl⟩ : ∃ m0, n = 3 + m0 := ⟨n - 3, by omega⟩
  have hm0 : 9 ≤ m0 := by omega
  rw [expNeg60Loop_eq_brecLoop, brecLoop_add]
  have hhi : ∀ (j m : ℕ) (acc : ℕ),
      acc ≤ 2 ^ 60 → |(acc : ℝ) / 2 ^ 60 - expTail w (3 + j) m| ≤ 15 / 2 ^ 60 →
      brecLoop (fun k => exp60StepFn w60 (3 + k)) j acc ≤ 2 ^ 60 ∧
      |((brecLoop (fun k => exp60StepFn w60 (3 + k)) j acc : ℕ) : ℝ) / 2 ^ 60 -
        expTail w 3 (j + m)| ≤ 15 / 2 ^ 60 := by
    intro j
    induction j with
    | zero =>
      intro m acc hacc herr
      simpa [brecLoop_zero] using ⟨hacc, herr⟩
    | succ j ih =>
      intro m acc hacc herr
      rw [brecLoop_succ]
      have hk4 : (4 : ℝ) ≤ (3 + j : ℕ) + 1 := by
        have : 4 ≤ (3 + j) + 1 := by omega
        exact_mod_cast this
      have hr_eq : (w60 : ℝ) / (((3 + j + 1 : ℕ) : ℝ) * 2 ^ 60) =
          w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) := by
        rw [← hw_def, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
        ring
      have hr_le : w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ 37 / 40 := by
        have h1 : (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ 1 / 4 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk4
        calc w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ (37 / 10) * (1 / 4) :=
            mul_le_mul hw h1 (by positivity) (by norm_num)
          _ = 37 / 40 := by ring
      have ha_le1 : (acc : ℝ) / 2 ^ 60 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc)
      have ha_nn : 0 ≤ (acc : ℝ) / 2 ^ 60 := by positivity
      obtain ⟨hstep_le, hstep_err⟩ := nat_fp60_step (num60 := w60) (den := 3 + j + 1) (acc := acc)
        (by omega) (by
          rw [hr_eq]
          calc (w * (((3 + j : ℕ) + 1 : ℝ)⁻¹)) * ((acc : ℝ) / 2 ^ 60)
              ≤ (37 / 40) * 1 := mul_le_mul hr_le ha_le1 ha_nn (by norm_num)
            _ ≤ 1 := by norm_num)
      rw [hr_eq] at hstep_err
      have herr_next : |(exp60StepFn w60 (3 + j) acc : ℝ) / 2 ^ 60 - expTail w (3 + j) (m + 1)| ≤
          15 / 2 ^ 60 := by
        rw [← expTail_step]
        exact fp_horner_err_step (mul_nonneg hw0 (by positivity)) hr_le
          hstep_err herr (by norm_num)
      have hres := ih (m + 1) _ hstep_le herr_next
      rwa [show j + (m + 1) = j + 1 + m by omega] at hres
  have hs60_val : s60 = 2 ^ 60 := by rw [← hs60_def, nat_shl_eq, Nat.one_mul]
  have hs60_eq : (s60 : ℝ) / 2 ^ 60 = 1 := by
    rw [hs60_val, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity : (2 : ℝ) ^ 60 ≠ 0)
  obtain ⟨hacc3_le, hacc3_err⟩ := hhi m0 0 s60 (by rw [hs60_val])
    (by rw [hs60_eq, expTail_zero_right, sub_self, abs_zero]; positivity)
  clear hhi
  rw [Nat.add_zero] at hacc3_err
  generalize hacc3_def : brecLoop (fun k => exp60StepFn w60 (3 + k)) m0 s60 = acc3 at *
  -- Truncation bound on expPartSum (4 + m0) w = expTail w 0 (3 + m0):
  have hrem : |Real.exp (-w) - expTail w 0 (3 + m0)| ≤ 1 / 200 := by
    rw [expTail_zero_left]
    have h1 := abs_exp_neg_sub_expPartSum_le (3 + m0 + 1) hw0
    have h2 := pow_div_factorial_anti hw0 (by linarith) (a := 13) (b := 3 + m0 + 1)
      (by omega) (by omega)
    have h3 : w ^ 13 / (Nat.factorial 13 : ℝ) ≤ (37 / 10) ^ 13 / (Nat.factorial 13 : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 hw 13) (by positivity)
    have h4 : (37 / 10 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ) ≤ 1 / 200 := by norm_num [Nat.factorial]
    exact h1.trans (h2.trans (h3.trans h4))
  have hexp_lb : (1 / 64 : ℝ) ≤ Real.exp (-w) := exp_neg_ge_of_le_37_10 hw
  have ht0_lb : 1 / 100 ≤ expTail w 0 (3 + m0) := by linarith [(abs_le.mp hrem).2]
  have ht0_step := expTail_step w 0 (2 + m0)
  have ht1_step := expTail_step w 1 (1 + m0)
  have ht2_step := expTail_step w 2 m0
  have hc0_inv : (((0 : ℕ) + 1 : ℝ)⁻¹) = 1 := by norm_num
  have hc1_inv : (((1 : ℕ) + 1 : ℝ)⁻¹) = 1 / 2 := by norm_num
  have hc2_inv : (((2 : ℕ) + 1 : ℝ)⁻¹) = 1 / 3 := by norm_num
  rw [hc0_inv, mul_one, show 0 + 1 = 1 by rfl, show 2 + m0 + 1 = 3 + m0 by omega] at ht0_step
  rw [hc1_inv, show 1 + 1 = 2 by rfl, show 1 + m0 + 1 = 2 + m0 by omega] at ht1_step
  rw [hc2_inv, show 2 + 1 = 3 by rfl, show m0 + 1 = 1 + m0 by omega] at ht2_step
  -- Step k = 2:
  have ha3_le1 : (acc3 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc3_le)
  have hk2_cond : ((w60 : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc3 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring]
    rcases le_total w (29 / 10) with hw29 | hw29
    · calc (w * (1 / 3)) * ((acc3 : ℝ) / 2 ^ 60)
          ≤ (29 / 30) * 1 := mul_le_mul (by linarith) ha3_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have ht1_ub : expTail w 1 (2 + m0) ≤ 99 / 290 := by
        have h1 : w * expTail w 1 (2 + m0) ≤ 99 / 100 := by linarith [ht0_step, ht0_lb]
        by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw29, hlt]
      have ht2_lb : 13 / 37 ≤ expTail w 2 (1 + m0) := by
        have h1 : 65 / 100 ≤ w * (1 / 2) * expTail w 2 (1 + m0) := by linarith [ht1_step, ht1_ub]
        have hnn : 0 ≤ expTail w 2 (1 + m0) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw29, hlt]
        nlinarith only [h1, hw, hnn]
      have ht3_prod : (w * (1 / 3)) * expTail w 3 m0 ≤ 24 / 37 := by linarith [ht2_step, ht2_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht3_prod hacc3_err (by norm_num)
  obtain ⟨hacc2_le, hacc2_step⟩ := nat_fp60_step (num60 := w60) (den := 3) (acc := acc3) (by omega) hk2_cond
  change exp60StepFn w60 2 acc3 ≤ 2 ^ 60 at hacc2_le
  change |(exp60StepFn w60 2 acc3 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc3 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc2_step
  generalize hacc2_def : exp60StepFn w60 2 acc3 = acc2 at *
  have hacc2_err : |(acc2 : ℝ) / 2 ^ 60 - expTail w 2 (1 + m0)| ≤ 20 / 2 ^ 60 := by
    rw [← ht2_step]
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring] at hacc2_step
    exact fp_horner_err_step (by linarith) (C := 37 / 30) (by linarith)
      hacc2_step hacc3_err (by norm_num)
  -- Step k = 1:
  have ha2_le1 : (acc2 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc2_le)
  have hk1_cond : ((w60 : ℝ) / (((2 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((2 : ℝ) * 2 ^ 60) = w * (1 / 2) by rw [← hw_def]; ring]
    rcases le_total w (19 / 10) with hw19 | hw19
    · calc (w * (1 / 2)) * ((acc2 : ℝ) / 2 ^ 60)
          ≤ (19 / 20) * 1 := mul_le_mul (by linarith) ha2_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hexp_ub : Real.exp (-w) ≤ 10 / 29 := by
        have h1 : (29 / 10 : ℝ) ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
        have hmul : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
        have hpos := Real.exp_pos (-w)
        nlinarith only [h1, hmul, hpos]
      have ht0_ub : expTail w 0 (3 + m0) ≤ 36 / 100 := by linarith [(abs_le.mp hrem).1]
      have ht1_lb : 64 / 370 ≤ expTail w 1 (2 + m0) := by
        have h1 : 64 / 100 ≤ w * expTail w 1 (2 + m0) := by linarith [ht0_step, ht0_ub]
        have hnn : 0 ≤ expTail w 1 (2 + m0) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw19, hlt]
        nlinarith only [h1, hw, hnn]
      have ht2_prod : (w * (1 / 2)) * expTail w 2 (1 + m0) ≤ 306 / 370 := by linarith [ht1_step, ht1_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht2_prod hacc2_err (by norm_num)
  obtain ⟨hacc1_le, hacc1_step⟩ := nat_fp60_step (num60 := w60) (den := 2) (acc := acc2) (by omega) hk1_cond
  change exp60StepFn w60 1 acc2 ≤ 2 ^ 60 at hacc1_le
  change |(exp60StepFn w60 1 acc2 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((2 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc1_step
  generalize hacc1_def : exp60StepFn w60 1 acc2 = acc1 at *
  have hacc1_err : |(acc1 : ℝ) / 2 ^ 60 - expTail w 1 (2 + m0)| ≤ 38 / 2 ^ 60 := by
    rw [← ht1_step]
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((2 : ℝ) * 2 ^ 60) = w * (1 / 2) by rw [← hw_def]; ring] at hacc1_step
    exact fp_horner_err_step (by linarith) (C := 37 / 20) (by linarith)
      hacc1_step hacc2_err (by norm_num)
  -- Step k = 0:
  have ha1_le1 : (acc1 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc1_le)
  have hk0_cond : ((w60 : ℝ) / (((1 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_one, show (w60 : ℝ) / (1 * 2 ^ 60) = w by rw [← hw_def]; ring]
    rcases le_total w (9 / 10) with hw9 | hw9
    · calc w * ((acc1 : ℝ) / 2 ^ 60)
          ≤ (9 / 10) * 1 := mul_le_mul hw9 ha1_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have ht1_prod : w * expTail w 1 (2 + m0) ≤ 99 / 100 := by linarith [ht0_step, ht0_lb]
      exact fp_cond_of_tail_prod hw0 (by linarith) ht1_prod hacc1_err (by norm_num)
  obtain ⟨_, hacc0_step⟩ := nat_fp60_step (num60 := w60) (den := 1) (acc := acc1) (by omega) hk0_cond
  change |(exp60StepFn w60 0 acc1 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((1 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc0_step
  have h3_unroll : brecLoop (exp60StepFn w60) 3 acc3 = exp60StepFn w60 0 acc1 := by
    rw [brecLoop_succ, brecLoop_succ, brecLoop_succ, brecLoop_zero, hacc2_def, hacc1_def]
  rw [h3_unroll, ← expTail_zero_left w (3 + m0), ← ht0_step]
  generalize exp60StepFn w60 0 acc1 = acc0 at hacc0_step ⊢
  rw [Nat.cast_one, show (w60 : ℝ) / (1 * 2 ^ 60) = w by rw [← hw_def]; ring] at hacc0_step
  exact fp_horner_err_step hw0 hw hacc0_step hacc1_err (by norm_num)

theorem erfQ60Loop_approx {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10) :
    erfQ60Loop w60 n (Nat.shiftLeft 1 60) ≤ 2 ^ 60 ∧
    |(erfQ60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      erfTail ((w60 : ℝ) / 2 ^ 60) 0 n| ≤ 20 / 2 ^ 60 := by
  generalize hs60_def : Nat.shiftLeft 1 60 = s60
  generalize hw_def : ((w60 : ℝ) / 2 ^ 60) = w at hw ⊢
  have hw0 : 0 ≤ w := by rw [← hw_def]; positivity
  obtain ⟨m1, rfl⟩ : ∃ m1, n = 2 + m1 := ⟨n - 2, by omega⟩
  have hm1_ge : 10 ≤ m1 := by omega
  rw [erfQ60Loop_eq_brecLoop, brecLoop_add]
  have hhi : ∀ (j m : ℕ) (acc : ℕ),
      acc ≤ 2 ^ 60 → |(acc : ℝ) / 2 ^ 60 - erfTail w (2 + j) m| ≤ 10 / 2 ^ 60 →
      brecLoop (fun k => erfQ60StepFn w60 (2 + k)) j acc ≤ 2 ^ 60 ∧
      |((brecLoop (fun k => erfQ60StepFn w60 (2 + k)) j acc : ℕ) : ℝ) / 2 ^ 60 -
        erfTail w 2 (j + m)| ≤ 10 / 2 ^ 60 := by
    intro j
    induction j with
    | zero => intro m acc hacc herr; simpa [brecLoop_zero] using ⟨hacc, herr⟩
    | succ j ih =>
      intro m acc hacc herr
      rw [brecLoop_succ]
      set mk := 2 + j + 1
      let rat := ((2 * mk - 1 : ℕ) : ℝ) / (((2 * mk + 1) * mk : ℕ) : ℝ)
      have hrat_nn : 0 ≤ rat := by positivity
      have hrat_le : rat ≤ 5 / 21 := by
        dsimp only [rat]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast erf_rat_bound_ge3 mk (by omega)
      have hr_eq : ((w60 * (2 * mk - 1) : ℕ) : ℝ) / ((((2 * mk + 1) * mk : ℕ) : ℝ) * 2 ^ 60) =
          w * rat := by
        rw [← hw_def]; dsimp only [rat]
        rw [Nat.cast_mul, div_eq_mul_inv, mul_inv]
        ring
      have hwr_le : w * rat ≤ 37 / 42 := by
        calc w * rat ≤ (37 / 10) * (5 / 21) := mul_le_mul hw hrat_le hrat_nn (by norm_num)
          _ = 37 / 42 := by ring
      have ha_le1 : (acc : ℝ) / 2 ^ 60 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc)
      have ha_nn : 0 ≤ (acc : ℝ) / 2 ^ 60 := by positivity
      obtain ⟨hstep_le, hstep_err⟩ := nat_fp60_step
        (num60 := w60 * (2 * mk - 1)) (den := (2 * mk + 1) * mk) (acc := acc)
        (by positivity) (by
          rw [hr_eq]
          calc (w * rat) * ((acc : ℝ) / 2 ^ 60)
              ≤ (37 / 42) * 1 := mul_le_mul hwr_le ha_le1 ha_nn (by norm_num)
            _ ≤ 1 := by norm_num)
      rw [hr_eq] at hstep_err
      change erfQ60StepFn w60 (2 + j) acc ≤ 2 ^ 60 at hstep_le
      change |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - (1 - w * rat * ((acc : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hstep_err
      have herr_next : |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - erfTail w (2 + j) (m + 1)| ≤
          10 / 2 ^ 60 := by
        rw [← erfTail_step]
        change |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - (1 - w * rat * erfTail w (2 + (j + 1)) m)| ≤ 10 / 2 ^ 60
        exact fp_horner_err_step (mul_nonneg hw0 hrat_nn) hwr_le hstep_err herr (by norm_num)
      have hres := ih (m + 1) _ hstep_le herr_next
      rwa [show j + (m + 1) = j + 1 + m by omega] at hres
  have hs60_val : s60 = 2 ^ 60 := by rw [← hs60_def, nat_shl_eq, Nat.one_mul]
  have hs60_eq : (s60 : ℝ) / 2 ^ 60 = 1 := by
    rw [hs60_val, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity : (2 : ℝ) ^ 60 ≠ 0)
  obtain ⟨hacc2_le, hacc2_err⟩ := hhi m1 0 s60 (by rw [hs60_val])
    (by rw [hs60_eq, erfTail_zero_right, sub_self, abs_zero]; positivity)
  clear hhi
  rw [Nat.add_zero] at hacc2_err
  generalize hacc2_def : brecLoop (fun k => erfQ60StepFn w60 (2 + k)) m1 s60 = acc2 at *
  generalize hew_def : Real.sqrt w = ew
  have hew0 : 0 ≤ ew := by rw [← hew_def]; exact Real.sqrt_nonneg w
  have hew2 : ew ≤ 2 := by
    rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hew_sq : ew ^ 2 = w := by rw [← hew_def]; exact Real.sq_sqrt hw0
  have hrem : |erfInt_real_aux ew - ew * erfTail w 0 (2 + m1)| ≤ 1 / 40 := by
    rw [← hew_sq, erfTail_zero_left]
    have h1 := abs_erfInt_sub_erfPartSum_le (2 + m1 + 1) hew0 hew2
    have hle2 : ew * (4 : ℝ) ^ (2 + m1 + 1) / ((2 + m1 + 1).factorial : ℝ) ≤
        2 * ((4 : ℝ) ^ (2 + m1 + 1) / ((2 + m1 + 1).factorial : ℝ)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hew2 (by positivity)
    have h2 := pow_div_factorial_anti (by norm_num) (le_rfl) (a := 13) (b := 2 + m1 + 1)
      (by omega) (by omega)
    have h3 : 2 * ((4 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ)) ≤ 1 / 40 := by norm_num [Nat.factorial]
    exact h1.trans (hle2.trans (by linarith))
  have ht0_step := erfTail_step w 0 (1 + m1)
  have ht1_step := erfTail_step w 1 m1
  dsimp only [] at ht0_step ht1_step
  have hr0 : ((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ) = 1 / 3 := by norm_num
  have hr1 : ((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ) = 3 / 10 := by norm_num
  rw [hr0, show 0 + 1 = 1 by rfl, show 1 + m1 + 1 = 2 + m1 by omega] at ht0_step
  rw [hr1, show 1 + 1 = 2 by rfl, show m1 + 1 = 1 + m1 by omega] at ht1_step
  -- Step k = 1:
  have ha2_le1 : (acc2 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc2_le)
  have hk1_cond : (((w60 * 3 : ℕ) : ℝ) / (((10 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      show (w60 : ℝ) * 3 / ((10 : ℝ) * 2 ^ 60) = w * (3 / 10) by rw [← hw_def]; ring]
    rcases le_total w (32 / 10) with hw32 | hw32
    · calc (w * (3 / 10)) * ((acc2 : ℝ) / 2 ^ 60)
          ≤ (96 / 100) * 1 := mul_le_mul (by linarith) ha2_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hew_ge : 17 / 10 ≤ ew := by
        rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have herf_ub : erfInt_real_aux ew ≤ 9 / 10 :=
        (erfInt_strictMono.monotone hew2).trans erfInt_two_lt_nine_tenths.le
      have ht0_ub : erfTail w 0 (2 + m1) ≤ 37 / 68 := by
        have h1 : ew * erfTail w 0 (2 + m1) ≤ 37 / 40 := by linarith [(abs_le.mp hrem).1]
        by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hew_ge, hlt]
      have ht1_lb : 27 / 74 ≤ erfTail w 1 (1 + m1) := by
        have h1 : 31 / 68 ≤ w * (1 / 3) * erfTail w 1 (1 + m1) := by linarith [ht0_step, ht0_ub]
        have hnn : 0 ≤ erfTail w 1 (1 + m1) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw32, hlt]
        nlinarith only [h1, hw, hnn]
      have ht2_prod : (w * (3 / 10)) * erfTail w 2 m1 ≤ 47 / 74 := by linarith [ht1_step, ht1_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht2_prod hacc2_err (by norm_num)
  obtain ⟨hacc1_le, hacc1_step⟩ := nat_fp60_step (num60 := w60 * 3) (den := 10) (acc := acc2) (by omega) hk1_cond
  change erfQ60StepFn w60 1 acc2 ≤ 2 ^ 60 at hacc1_le
  change |(erfQ60StepFn w60 1 acc2 : ℝ) / 2 ^ 60 - (1 - (((w60 * 3 : ℕ) : ℝ) / (((10 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc1_step
  generalize hacc1_def : erfQ60StepFn w60 1 acc2 = acc1 at *
  have hacc1_err : |(acc1 : ℝ) / 2 ^ 60 - erfTail w 1 (1 + m1)| ≤ 13 / 2 ^ 60 := by
    rw [← ht1_step]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      show (w60 : ℝ) * 3 / ((10 : ℝ) * 2 ^ 60) = w * (3 / 10) by rw [← hw_def]; ring] at hacc1_step
    exact fp_horner_err_step (by linarith) (C := 111 / 100) (by linarith)
      hacc1_step hacc2_err (by norm_num)
  -- Step k = 0:
  have ha1_le1 : (acc1 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc1_le)
  have hk0_cond : (((w60 * 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      show (w60 : ℝ) * 1 / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring]
    rcases le_total w (29 / 10) with hw29 | hw29
    · calc (w * (1 / 3)) * ((acc1 : ℝ) / 2 ^ 60)
          ≤ (29 / 30) * 1 := mul_le_mul (by linarith) ha1_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hew_ge : 47 / 100 ≤ ew := by
        rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47 / 100)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have herf_lb : 2 / 5 ≤ erfInt_real_aux ew :=
        (by norm_num : (2 / 5 : ℝ) ≤ 43 / 100).trans
          (erfInt_47_100_bounds.1.le.trans (erfInt_strictMono.monotone hew_ge))
      have ht0_lb : 3 / 16 ≤ erfTail w 0 (2 + m1) := by
        have h1 : 15 / 40 ≤ ew * erfTail w 0 (2 + m1) := by linarith [(abs_le.mp hrem).2]
        have hnn : 0 ≤ erfTail w 0 (2 + m1) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hew_ge, hlt]
        nlinarith only [h1, hew2, hnn]
      have ht1_prod : (w * (1 / 3)) * erfTail w 1 (1 + m1) ≤ 13 / 16 := by linarith [ht0_step, ht0_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht1_prod hacc1_err (by norm_num)
  obtain ⟨hacc0_le, hacc0_step⟩ := nat_fp60_step (num60 := w60 * 1) (den := 3) (acc := acc1) (by omega) hk0_cond
  change erfQ60StepFn w60 0 acc1 ≤ 2 ^ 60 at hacc0_le
  change |(erfQ60StepFn w60 0 acc1 : ℝ) / 2 ^ 60 - (1 - (((w60 * 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc0_step
  have h2_unroll : brecLoop (erfQ60StepFn w60) 2 acc2 = erfQ60StepFn w60 0 acc1 := by
    rw [brecLoop_succ, brecLoop_succ, brecLoop_zero, hacc1_def]
  rw [h2_unroll]
  generalize erfQ60StepFn w60 0 acc1 = acc0 at hacc0_le hacc0_step ⊢
  refine ⟨hacc0_le, ?_⟩
  rw [← ht0_step]
  rw [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    show (w60 : ℝ) * 1 / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring] at hacc0_step
  exact fp_horner_err_step (by linarith) (C := 37 / 30) (by linarith)
    hacc0_step hacc1_err (by norm_num)

/-! ## 4. Exact Newton Contraction & `newtonStep60` Error Analysis -/

noncomputable def exactNewton (eStar x : ℝ) : ℝ :=
  x + (erfInt_real_aux eStar - erfInt_real_aux x) / Real.exp (-(x ^ 2))

noncomputable def polyQPrim (a u : ℝ) : ℝ :=
  (2 * a) * u ^ 2 +
  ((1 / 3 : ℝ) - 2 * a ^ 2) * u ^ 3 +
  ((-3 / 4 : ℝ) * a + a ^ 3) * u ^ 4 +
  ((-3 / 40 : ℝ) + (3 / 5 : ℝ) * a ^ 2 - (1 / 5 : ℝ) * a ^ 4) * u ^ 5 +
  ((1 / 8 : ℝ) * a - (1 / 6 : ℝ) * a ^ 3) * u ^ 6 +
  ((1 / 112 : ℝ) - (3 / 56 : ℝ) * a ^ 2) * u ^ 7 +
  ((-1 / 128 : ℝ) * a) * u ^ 8 +
  ((-1 / 2304 : ℝ)) * u ^ 9

private theorem hasDerivAt_polyQPrim (a u : ℝ) :
    HasDerivAt (polyQPrim a) (1 - (1 - a * u - u ^ 2 / 4) ^ 4) u := by
  unfold polyQPrim
  have p2 := (hasDerivAt_pow 2 u).const_mul (2 * a)
  have p3 := (hasDerivAt_pow 3 u).const_mul ((1 / 3 : ℝ) - 2 * a ^ 2)
  have p4 := (hasDerivAt_pow 4 u).const_mul ((-3 / 4 : ℝ) * a + a ^ 3)
  have p5 := (hasDerivAt_pow 5 u).const_mul ((-3 / 40 : ℝ) + (3 / 5 : ℝ) * a ^ 2 - (1 / 5 : ℝ) * a ^ 4)
  have p6 := (hasDerivAt_pow 6 u).const_mul ((1 / 8 : ℝ) * a - (1 / 6 : ℝ) * a ^ 3)
  have p7 := (hasDerivAt_pow 7 u).const_mul ((1 / 112 : ℝ) - (3 / 56 : ℝ) * a ^ 2)
  have p8 := (hasDerivAt_pow 8 u).const_mul ((-1 / 128 : ℝ) * a)
  have p9 := (hasDerivAt_pow 9 u).const_mul (-1 / 2304 : ℝ)
  exact (((((((p2.add p3).add p4).add p5).add p6).add p7).add p8).add p9).congr_deriv (by ring)

theorem exactNewton_le {eStar x : ℝ} (he0 : 0 ≤ eStar) (hx0 : 0 ≤ x) :
    exactNewton eStar x ≤ eStar := by
  let F : ℝ → ℝ := fun s => s - x - (erfInt_real_aux s - erfInt_real_aux x) * Real.exp (x ^ 2)
  have hFx : F x = 0 := by simp [F]
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
    intro s
    have h1 := ((erfInt_hasDerivAt s).sub_const (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
    refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
    rw [← Real.exp_add]; congr 2; ring
  have hF_nn : 0 ≤ F eStar := by
    rcases le_total x eStar with hle | hle
    · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
        (fun s _ => (hF_deriv s).continuousAt.continuousWithinAt)
        (fun s hs _ => ⟨_, hF_deriv s, by
          have : x ^ 2 - s ^ 2 ≤ 0 := by nlinarith only [hs.1, hx0]
          linarith [Real.exp_le_one_iff.mpr this]⟩)
      linarith [hFx]
    · let nF : ℝ → ℝ := fun s => -F s
      have hnF : ∀ s : ℝ, HasDerivAt nF (Real.exp (x ^ 2 - s ^ 2) - 1) s :=
        fun s => (hF_deriv s).neg.congr_deriv (by ring)
      have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
        (fun s _ => (hnF s).continuousAt.continuousWithinAt)
        (fun s hs _ => ⟨_, hnF s, by
          have : 0 ≤ x ^ 2 - s ^ 2 := by nlinarith only [hs.1, hs.2, he0]
          linarith [Real.one_le_exp this]⟩)
      dsimp only [nF] at h; linarith [hFx]
  dsimp only [F] at hF_nn
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_quad_left {eStar x : ℝ}
    (_hx0 : 0 ≤ x) (hxe : x ≤ eStar) (he2 : eStar ≤ 2) :
    eStar - exactNewton eStar x ≤ 2 * (eStar - x) ^ 2 := by
  let G : ℝ → ℝ := fun s => 2 * (s - x) ^ 2 -
    (s - x - (erfInt_real_aux s - erfInt_real_aux x) * Real.exp (x ^ 2))
  have hGx : G x = 0 := by simp [G]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (4 * (s - x) - (1 - Real.exp (x ^ 2 - s ^ 2))) s := by
    intro s
    have hq : HasDerivAt (fun z => 2 * (z - x) ^ 2) (4 * (s - x)) s :=
      (((hasDerivAt_id s).sub_const x).pow 2 |>.const_mul 2).congr_deriv (by dsimp; ring)
    have hf : HasDerivAt (fun z => z - x - (erfInt_real_aux z - erfInt_real_aux x) * Real.exp (x ^ 2))
        (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
      have h1 := ((erfInt_hasDerivAt s).sub_const (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
      refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
      rw [← Real.exp_add]; congr 2; ring
    exact hq.sub hf
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hxe
    (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hG_deriv s, by
      have hexp : 1 + (x ^ 2 - s ^ 2) ≤ Real.exp (x ^ 2 - s ^ 2) := by
        linarith [Real.add_one_le_exp (x ^ 2 - s ^ 2)]
      have hsx : s ^ 2 - x ^ 2 ≤ 4 * (s - x) := by nlinarith only [hs.1, hs.2, he2]
      linarith⟩)
  dsimp only [G] at hGx hle
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_quad_right {eStar x : ℝ}
    (he0 : 0 ≤ eStar) (hex : eStar ≤ x) (hx2 : x ≤ 2) (hdiff : x - eStar ≤ 1 / 10) :
    eStar - exactNewton eStar x ≤ 4 * (x - eStar) ^ 2 := by
  let G : ℝ → ℝ := fun s =>
    (s - x - (erfInt_real_aux s - erfInt_real_aux x) * Real.exp (x ^ 2)) - 4 * (x - s) ^ 2
  have hGx : G x = 0 := by simp [G]
  have hG_deriv : ∀ s : ℝ, HasDerivAt G ((1 - Real.exp (x ^ 2 - s ^ 2)) + 8 * (x - s)) s := by
    intro s
    have hq : HasDerivAt (fun z => 4 * (x - z) ^ 2) (-8 * (x - s)) s :=
      (((hasDerivAt_const s x).sub (hasDerivAt_id s)).pow 2 |>.const_mul 4).congr_deriv (by dsimp; ring)
    have hf : HasDerivAt (fun z => z - x - (erfInt_real_aux z - erfInt_real_aux x) * Real.exp (x ^ 2))
        (1 - Real.exp (x ^ 2 - s ^ 2)) s := by
      have h1 := ((erfInt_hasDerivAt s).sub_const (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
      refine ((hasDerivAt_id s).sub_const x |>.sub h1).congr_deriv ?_
      rw [← Real.exp_add]; congr 2; ring
    exact (hf.sub hq).congr_deriv (by ring)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hex
    (fun s _ => (hG_deriv s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hG_deriv s, by
      have hv0 : 0 ≤ x ^ 2 - s ^ 2 := by nlinarith only [hs.1, hs.2, he0]
      have hv4 : x ^ 2 - s ^ 2 ≤ 4 * (x - s) := by nlinarith only [hs.1, hs.2, he0, hx2]
      have hv_half : x ^ 2 - s ^ 2 ≤ 1 / 2 := by linarith [hs.1]
      have hexp := exp_le_one_add_two_mul hv0 hv_half
      linarith⟩)
  dsimp only [G] at hGx hle
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_poly_left {eStar x W D : ℝ}
    (hx0 : 0 ≤ x) (hxW : x ≤ W) (hxe : x ≤ eStar)
    (hd : eStar - x ≤ D) (hWD : (W / 2) * D + D ^ 2 / 4 ≤ 1) :
    eStar - exactNewton eStar x ≤ polyQPrim (W / 2) D := by
  have hW0 : 0 ≤ W := hx0.trans hxW
  have ha_nn : 0 ≤ W / 2 := by linarith
  have hd0 : 0 ≤ eStar - x := sub_nonneg.mpr hxe
  let G : ℝ → ℝ := fun u => polyQPrim (W / 2) u -
    (u - (erfInt_real_aux (x + u) - erfInt_real_aux x) * Real.exp (x ^ 2))
  have hG0 : G 0 = 0 := by simp [G, polyQPrim]
  have hG_deriv : ∀ u : ℝ, HasDerivAt G
      ((1 - (1 - (W / 2) * u - u ^ 2 / 4) ^ 4) - (1 - Real.exp (x ^ 2 - (x + u) ^ 2))) u := by
    intro u
    have h1 := ((erfInt_hasDerivAt (x + u)).comp u ((hasDerivAt_id u).const_add x) |>.sub_const
      (erfInt_real_aux x)).mul_const (Real.exp (x ^ 2))
    have hf : HasDerivAt (fun z => z - (erfInt_real_aux (x + z) - erfInt_real_aux x) * Real.exp (x ^ 2))
        (1 - Real.exp (x ^ 2 - (x + u) ^ 2)) u := by
      refine ((hasDerivAt_id u).sub h1).congr_deriv ?_
      rw [mul_one, ← Real.exp_add]; congr 2; ring
    exact (hasDerivAt_polyQPrim (W / 2) u).sub hf
  have hGd := le_of_hasDerivAt_nonneg_off_finset ∅ hd0
    (fun u _ => (hG_deriv u).continuousAt.continuousWithinAt)
    (fun u hu _ => ⟨_, hG_deriv u, by
      have hu0 : 0 ≤ u := hu.1.le
      have huD : u ≤ D := hu.2.le.trans hd
      have hv_le : (x + u) ^ 2 - x ^ 2 ≤ 4 * ((W / 2) * u + u ^ 2 / 4) := by nlinarith
      have hbase_nn : 0 ≤ 1 - (W / 2) * u - u ^ 2 / 4 := by nlinarith
      have hexp1 : 1 - ((x + u) ^ 2 - x ^ 2) / 4 ≤ Real.exp (-((x + u) ^ 2 - x ^ 2) / 4) := by
        linarith [Real.add_one_le_exp (-((x + u) ^ 2 - x ^ 2) / 4)]
      have hbase_le : 1 - (W / 2) * u - u ^ 2 / 4 ≤ Real.exp (-((x + u) ^ 2 - x ^ 2) / 4) := by linarith
      have hpow := pow_le_pow_left₀ hbase_nn hbase_le 4
      have hexp4 : (Real.exp (-((x + u) ^ 2 - x ^ 2) / 4)) ^ 4 = Real.exp (x ^ 2 - (x + u) ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      linarith [hpow.trans_eq hexp4]⟩)
  have hmono := le_of_hasDerivAt_nonneg_off_finset ∅ hd
    (fun u _ => (hasDerivAt_polyQPrim (W / 2) u).continuousAt.continuousWithinAt)
    (fun u hu _ => ⟨_, hasDerivAt_polyQPrim (W / 2) u, by
      have hu0 : 0 ≤ u := hd0.trans hu.1.le
      have huD : u ≤ D := hu.2.le
      have hp_nn : 0 ≤ (W / 2) * u + u ^ 2 / 4 := by nlinarith
      have hp_le1 : (W / 2) * u + u ^ 2 / 4 ≤ 1 := by nlinarith
      have hpow : (1 - (W / 2) * u - u ^ 2 / 4) ^ 4 ≤ 1 ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
      linarith⟩)
  dsimp only [G] at hG0 hGd
  have hxd : x + (eStar - x) = eStar := by ring
  rw [hxd] at hGd
  unfold exactNewton
  rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
  linarith

theorem exactNewton_ge_43_100 {eStar x U : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (hx0 : 0 ≤ x) (hx2 : x ≤ 2)
    (hU_bound : x ≤ eStar + U) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10) :
    43 / 100 ≤ exactNewton eStar x := by
  rcases le_total x (47 / 100) with hx47 | hx47
  · have herf_x_le : erfInt_real_aux x ≤ erfInt_real_aux eStar :=
      erfInt_strictMono.monotone (hx47.trans he_lo)
    have herf47_le : erfInt_real_aux (47 / 100) ≤ erfInt_real_aux eStar :=
      erfInt_strictMono.monotone he_lo
    have hsub0 : erfInt_real_aux x ≤ x := by
      have h := sub_erfInt_mono hx0
      rw [erfInt_zero, sub_zero] at h
      linarith
    have hexp_ge1 : 1 ≤ Real.exp (x ^ 2) := Real.one_le_exp (sq_nonneg x)
    have hdiv_ge : erfInt_real_aux eStar - erfInt_real_aux x ≤
        (erfInt_real_aux eStar - erfInt_real_aux x) / Real.exp (-(x ^ 2)) := by
      rw [div_eq_mul_inv, Real.exp_neg, inv_inv]
      exact le_mul_of_one_le_right (by linarith) hexp_ge1
    unfold exactNewton
    linarith [erfInt_47_100_bounds.1]
  · rcases le_total x eStar with hxe | hex
    · unfold exactNewton
      have : 0 ≤ (erfInt_real_aux eStar - erfInt_real_aux x) / Real.exp (-(x ^ 2)) :=
        div_nonneg (sub_nonneg.mpr (erfInt_strictMono.monotone hxe)) (Real.exp_pos _).le
      linarith
    · have h1 := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
      have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith

/-! ### `newtonStep60` Error & Step Contraction -/

set_option maxHeartbeats 400000 in
theorem newtonStep60_err {t60 x60 n : ℕ} {eStar Wx D U P : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (_hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50) :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  let tStar := erfInt_real_aux eStar
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hW_le : Wx ^ 2 ≤ 37 / 10 := by nlinarith only [hx_lo, hx_hi, hWx]
  unfold newtonStep60
  dsimp only []
  generalize hw60_def : Nat.shiftRight (Nat.mul x60 x60) 60 = w60
  let w := (w60 : ℝ) / 2 ^ 60
  have hw_bounds : 0 ≤ x ^ 2 - w ∧ x ^ 2 - w ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (Nat.mul x60 x60) 60
    rw [hw60_def] at h1R h2R
    simp only [Nat.mul_eq, Nat.cast_mul] at h1R h2R
    have hsq : x ^ 2 = ((x60 : ℝ) * x60) / (2 ^ 60 * 2 ^ 60) := by dsimp only [x]; ring
    dsimp only [w]
    constructor
    · rw [hsq, sub_nonneg, div_le_div_iff₀ hS60 (mul_pos hS60 hS60)]; linarith
    · rw [hsq]
      have : ((x60 : ℝ) * x60) / (2 ^ 60 * 2 ^ 60) - (w60 : ℝ) / 2 ^ 60 =
          ((x60 : ℝ) * x60 - (w60 : ℝ) * 2 ^ 60) / (2 ^ 60 * 2 ^ 60) := by ring
      rw [this, div_le_div_iff₀ (mul_pos hS60 hS60) hS60]; linarith
  clear hw60_def
  have hw0 : 0 ≤ w := by dsimp only [w]; positivity
  have hw_Wx : w ≤ Wx ^ 2 := by
    have : x ^ 2 ≤ Wx ^ 2 := pow_le_pow_left₀ hx0 hx_hi 2
    linarith [hw_bounds.1]
  have hw_37 : w ≤ 37 / 10 := hw_Wx.trans hW_le
  -- Bound dfx60 / 2^60 vs exp(-x^2):
  have hexp_loop := expNeg60Loop_approx (w60 := w60) hn hw_37
  obtain ⟨hq_le, hq_loop⟩ := erfQ60Loop_approx (w60 := w60) hn hw_37
  generalize hdLoop_def : expNeg60Loop w60 n (Nat.shiftLeft 1 60) = dLoop at hexp_loop ⊢
  generalize hqLoop_def : erfQ60Loop w60 n (Nat.shiftLeft 1 60) = qLoop at hq_le hq_loop ⊢
  clear hdLoop_def hqLoop_def
  have hexp_trunc : |Real.exp (-w) - expPartSum (n + 1) w| ≤
      (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
    (abs_exp_neg_sub_expPartSum_le (n + 1) hw0).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 hw_Wx (n + 1)) (by positivity))
  have hexp_shift : |Real.exp (-w) - Real.exp (-(x ^ 2))| ≤ 1 / 2 ^ 60 := by
    have h1 : Real.exp (-(x ^ 2)) = Real.exp (-w) * Real.exp (-(x ^ 2 - w)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : 1 - (x ^ 2 - w) ≤ Real.exp (-(x ^ 2 - w)) := by
      linarith [Real.add_one_le_exp (-(x ^ 2 - w))]
    have h3 : Real.exp (-(x ^ 2 - w)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hw_bounds.1])
    have h4 : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [h1]
    exact abs_le.mpr ⟨by nlinarith only [h2, h3, h4, hw_bounds.1, hw_bounds.2, Real.exp_pos (-w)],
      by nlinarith only [h2, h3, h4, hw_bounds.1, hw_bounds.2, Real.exp_pos (-w)]⟩
  have hrem_d_small : (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ 392 / 100000 := by
    have h1 := pow_div_factorial_anti (by positivity) (hW_le.trans (by norm_num))
      (a := 13) (b := n + 1) (by omega) (by omega)
    have h2 : (Wx ^ 2) ^ 13 / (Nat.factorial 13 : ℝ) ≤ (37 / 10) ^ 13 / (Nat.factorial 13 : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hW_le 13) (by positivity)
    exact h1.trans (h2.trans (by norm_num [Nat.factorial]))
  have hexp_x_lb : (196 / 10000 : ℝ) ≤ Real.exp (-(x ^ 2)) := by
    have hx_sq : x ^ 2 ≤ 37 / 10 := (pow_le_pow_left₀ hx0 hx_hi 2).trans hW_le
    have h1 : 1 - x ^ 2 / 32 ≤ Real.exp (-(x ^ 2) / 32) := by
      linarith [Real.add_one_le_exp (-(x ^ 2) / 32)]
    have hpow := pow_le_pow_left₀ (by norm_num)
      ((by linarith : (283 / 320 : ℝ) ≤ 1 - x ^ 2 / 32).trans h1) 32
    have hexp : (Real.exp (-(x ^ 2) / 32)) ^ 32 = Real.exp (-(x ^ 2)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    exact (by norm_num : (196 / 10000 : ℝ) ≤ (283 / 320 : ℝ) ^ 32).trans (hpow.trans_eq hexp)
  have hd_err_raw : |(dLoop : ℝ) / 2 ^ 60 - Real.exp (-(x ^ 2))| ≤
      (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60 := by
    have h1 := abs_sub_le ((dLoop : ℝ) / 2 ^ 60) (expPartSum (n + 1) w) (Real.exp (-w))
    have h2 := abs_sub_le ((dLoop : ℝ) / 2 ^ 60) (Real.exp (-w)) (Real.exp (-(x ^ 2)))
    rw [abs_sub_comm (Real.exp (-w))] at hexp_trunc
    have hexp_loop' : |(dLoop : ℝ) / 2 ^ 60 - expPartSum (n + 1) w| ≤ 150 / 2 ^ 60 := hexp_loop
    linarith
  have hd_lb : (1 / 64 : ℝ) ≤ (dLoop : ℝ) / 2 ^ 60 := by
    have h1 := (abs_le.mp hd_err_raw).1
    have hc : (152 : ℝ) / 2 ^ 60 ≤ 1 / 100000 := by norm_num
    linarith
  have hd_ge1 : 1 ≤ dLoop := by
    have hpos : (0 : ℝ) < (dLoop : ℝ) / 2 ^ 60 := lt_of_lt_of_le (by norm_num) hd_lb
    have hpos' : ((0 : ℕ) : ℝ) < dLoop := by
      rw [Nat.cast_zero]
      rcases le_or_gt (dLoop : ℝ) 0 with h | h
      · exfalso; linarith [div_nonpos_of_nonpos_of_nonneg h hS60.le]
      · exact h
    have : 0 < dLoop := (Nat.cast_lt (α := ℝ)).mp hpos'
    omega
  generalize hdfx60_def : B.natMax 1 dLoop = dfx60
  have hdfx_eq : dfx60 = dLoop := by
    rw [← hdfx60_def]
    unfold B.natMax
    cases hb : Nat.blt 1 dLoop
    · rw [bsel_false]
      have : dLoop ≤ 1 := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  clear hdfx60_def
  -- Bound fx60 / 2^60 vs erfInt_real_aux x:
  generalize hfx60_def : Nat.shiftRight (Nat.mul x60 qLoop) 60 = fx60
  have hfx_shift : |(fx60 : ℝ) / 2 ^ 60 - x * ((qLoop : ℝ) / 2 ^ 60)| ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (Nat.mul x60 qLoop) 60
    rw [hfx60_def] at h1R h2R
    simp only [Nat.mul_eq, Nat.cast_mul] at h1R h2R
    have hp : x * ((qLoop : ℝ) / 2 ^ 60) = ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) := by
      dsimp only [x]; ring
    rw [hp]
    have hlo : 0 ≤ ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 := by
      rw [sub_nonneg, div_le_div_iff₀ hS60 (mul_pos hS60 hS60)]; linarith
    have hhi : ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
      rw [show ((x60 : ℝ) * qLoop) / (2 ^ 60 * 2 ^ 60) - (fx60 : ℝ) / 2 ^ 60 =
        ((x60 : ℝ) * qLoop - (fx60 : ℝ) * 2 ^ 60) / (2 ^ 60 * 2 ^ 60) by ring,
        div_le_div_iff₀ (mul_pos hS60 hS60) hS60]
      linarith
    exact abs_le.mpr ⟨by linarith only [hlo, hhi], by linarith only [hlo, hhi]⟩
  clear hfx60_def
  generalize hew_def : Real.sqrt w = ew
  have hew0 : 0 ≤ ew := by rw [← hew_def]; exact Real.sqrt_nonneg w
  have hew_sq : ew ^ 2 = w := by rw [← hew_def]; exact Real.sq_sqrt hw0
  have hew_le_x : ew ≤ x := by
    rw [← hew_def, ← Real.sqrt_sq hx0]; exact Real.sqrt_le_sqrt (by linarith [hw_bounds.1])
  clear hew_def
  have hx_sub_ew : x - ew ≤ 3 / 2 ^ 60 := by
    have hid : (x - ew) * (x + ew) = x ^ 2 - w := by rw [← hew_sq]; ring
    have hsum : 2 / 5 ≤ x + ew := by linarith
    have hprod_le : (x - ew) * (2 / 5) ≤ (x - ew) * (x + ew) :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hew_le_x)
    linarith [hw_bounds.2, hid, hprod_le]
  have hq_loop' : |(qLoop : ℝ) / 2 ^ 60 - erfTail w 0 n| ≤ 20 / 2 ^ 60 := hq_loop
  have htail_abs : |erfTail w 0 n| ≤ 2 := by
    have hq_cast := (Nat.cast_le (α := ℝ)).mpr hq_le
    rw [Nat.cast_pow, Nat.cast_ofNat] at hq_cast
    have hq1 : (qLoop : ℝ) / 2 ^ 60 ≤ 1 := (div_le_one hS60).mpr hq_cast
    have hq0 : 0 ≤ (qLoop : ℝ) / 2 ^ 60 := by positivity
    have h1 := (abs_le.mp hq_loop').1; have h2 := (abs_le.mp hq_loop').2
    have hc : (20 : ℝ) / 2 ^ 60 ≤ 1 := by norm_num
    exact abs_le.mpr ⟨by linarith only [hq0, hq1, h1, h2, hc], by linarith only [hq0, hq1, h1, h2, hc]⟩
  have herf_ew_x : |erfInt_real_aux x - erfInt_real_aux ew| ≤ 3 / 2 ^ 60 := by
    let H : ℝ → ℝ := fun s => (s - ew) - (erfInt_real_aux s - erfInt_real_aux ew)
    have hHd : ∀ s : ℝ, HasDerivAt H (1 - Real.exp (-(s ^ 2))) s :=
      fun s => ((hasDerivAt_id s).sub_const ew).sub ((erfInt_hasDerivAt s).sub_const _)
    have h1 := le_of_hasDerivAt_nonneg_off_finset ∅ hew_le_x
      (fun s _ => (hHd s).continuousAt.continuousWithinAt)
      (fun s _ _ => ⟨_, hHd s, by
        have hsq_np : -(s ^ 2) ≤ 0 := neg_nonpos.mpr (sq_nonneg s)
        linarith [Real.exp_le_one_iff.mpr hsq_np]⟩)
    dsimp only [H] at h1
    have h2 := erfInt_strictMono.monotone hew_le_x
    exact abs_le.mpr ⟨by linarith only [h1, h2, hx_sub_ew], by linarith only [h1, h2, hx_sub_ew]⟩
  have herf_trunc : |erfInt_real_aux ew - erfPartSum (n + 1) ew| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    let E : ℝ → ℝ := fun s => erfInt_real_aux s - erfPartSum (n + 1) s
    have hE0 : E 0 = 0 := by simp [E, erfInt_zero, erfPartSum]
    have hEd : ∀ s : ℝ, HasDerivAt E (Real.exp (-(s ^ 2)) - expPartSum (n + 1) (s ^ 2)) s :=
      fun s => (erfInt_hasDerivAt s).sub (hasDerivAt_erfPartSum (n + 1) s)
    let C := (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ)
    have hbnd : ∀ s ∈ Set.Ioo 0 ew, |Real.exp (-(s ^ 2)) - expPartSum (n + 1) (s ^ 2)| ≤ C := by
      intro s hs
      have hs2 : s ^ 2 ≤ Wx ^ 2 := by
        have : s ^ 2 ≤ ew ^ 2 := pow_le_pow_left₀ hs.1.le hs.2.le 2
        exact (hew_sq ▸ this).trans hw_Wx
      exact (abs_exp_neg_sub_expPartSum_le (n + 1) (sq_nonneg s)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg s) hs2 (n + 1)) (by positivity))
    have hp := le_of_hasDerivAt_nonneg_off_finset ∅ hew0
      (fun s _ => (((hasDerivAt_id s).const_mul C).sub (hEd s)).continuousAt.continuousWithinAt)
      (fun s hs _ => ⟨_, ((hasDerivAt_id s).const_mul C).sub (hEd s),
        by linarith [(abs_le.mp (hbnd s hs)).2]⟩)
    have hm := le_of_hasDerivAt_nonneg_off_finset ∅ hew0
      (fun s _ => (((hasDerivAt_id s).const_mul C).add (hEd s)).continuousAt.continuousWithinAt)
      (fun s hs _ => ⟨_, ((hasDerivAt_id s).const_mul C).add (hEd s),
        by linarith [(abs_le.mp (hbnd s hs)).1]⟩)
    change C * 0 - E 0 ≤ C * ew - E ew at hp
    change C * 0 + E 0 ≤ C * ew + E ew at hm
    rw [hE0] at hp hm
    dsimp only [E] at hp hm
    have hCew : C * ew ≤ 2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      dsimp only [C]
      calc (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * ew
          ≤ (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left (hew_le_x.trans hx2) (by positivity)
        _ = 2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by ring
    exact abs_le.mpr ⟨by linarith only [hp, hm, hCew], by linarith only [hp, hm, hCew]⟩
  have hfx_err : |(fx60 : ℝ) / 2 ^ 60 - erfInt_real_aux x| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 178 / 2 ^ 60 := by
    have hew_tail : ew * erfTail w 0 n = erfPartSum (n + 1) ew := by
      rw [← hew_sq, erfTail_zero_left]
    have hx_q : |x * ((qLoop : ℝ) / 2 ^ 60) - x * erfTail w 0 n| ≤ 40 / 2 ^ 60 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hx0]
      exact (mul_le_mul hx2 hq_loop' (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    have hxe_tail : |x * erfTail w 0 n - ew * erfTail w 0 n| ≤ 6 / 2 ^ 60 := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hew_le_x)]
      exact (mul_le_mul hx_sub_ew htail_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h1 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (x * ((qLoop : ℝ) / 2 ^ 60)) (x * erfTail w 0 n)
    have h2 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (x * erfTail w 0 n) (ew * erfTail w 0 n)
    have h3 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (erfPartSum (n + 1) ew) (erfInt_real_aux ew)
    have h4 := abs_sub_le ((fx60 : ℝ) / 2 ^ 60) (erfInt_real_aux ew) (erfInt_real_aux x)
    rw [hew_tail] at h2 hxe_tail
    rw [abs_sub_comm (erfInt_real_aux ew)] at herf_trunc
    rw [abs_sub_comm (erfInt_real_aux x)] at herf_ew_x
    linarith only [hfx_shift, hx_q, hxe_tail, herf_trunc, herf_ew_x, h1, h2, h3, h4]
  -- Bound |exactNewton eStar x - x|:
  have hexact_le : exactNewton eStar x ≤ eStar := exactNewton_le (by linarith only [he_lo]) hx0
  have hexact_ge : eStar - max (2 * D ^ 2) (4 * U ^ 2) ≤ exactNewton eStar x := by
    rcases le_total x eStar with hxe | hex
    · have h1 := exactNewton_quad_left hx0 hxe (by linarith only [he_hi])
      have h2 : (eStar - x) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith only [hxe]) (by linarith only [hD_bound]) 2
      linarith only [h1, h2, le_max_left (2 * D ^ 2) (4 * U ^ 2)]
    · have h1 := exactNewton_quad_right (by linarith only [he_lo]) hex hx2 (by linarith only [hU_bound, hU_hi])
      have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith only [hex]) (by linarith only [hU_bound]) 2
      linarith only [h1, h2, le_max_right (2 * D ^ 2) (4 * U ^ 2)]
  have hstep_abs : |(tStar - erfInt_real_aux x) / Real.exp (-(x ^ 2))| ≤ D + 2 * U := by
    have heq : (tStar - erfInt_real_aux x) / Real.exp (-(x ^ 2)) = exactNewton eStar x - x := by
      unfold exactNewton; ring
    rw [heq]
    rcases le_total x eStar with hxe | hex
    · have hge : x ≤ exactNewton eStar x := by
        unfold exactNewton
        have : 0 ≤ tStar - erfInt_real_aux x := sub_nonneg.mpr (erfInt_strictMono.monotone hxe)
        exact le_add_of_nonneg_right (div_nonneg this (Real.exp_pos _).le)
      exact abs_le.mpr ⟨by linarith only [hge, hD0, hU0], by linarith only [hexact_le, hD_bound, hU0]⟩
    · have h4U : 4 * U ^ 2 ≤ U := by nlinarith only [hU0, hU_hi]
      have hmax_le : eStar - x - U ≤ exactNewton eStar x - x := by
        have h1 := exactNewton_quad_right (by linarith only [he_lo]) hex hx2 (by linarith only [hU_bound, hU_hi])
        have h2 : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith only [hex]) (by linarith only [hU_bound]) 2
        linarith only [h1, h2, h4U]
      exact abs_le.mpr ⟨by linarith only [hmax_le, hU_bound, hD0], by linarith only [hexact_le, hex, hD0, hU0]⟩
  -- Perturbation of quotient ((t60 - fx60) / dfx60):
  let numApprox := ((t60 : ℝ) - fx60) / 2 ^ 60
  let numExact := tStar - erfInt_real_aux x
  let denApprox := (dfx60 : ℝ) / 2 ^ 60
  let denExact := Real.exp (-(x ^ 2))
  have hden_pos : 0 < denApprox := by dsimp only [denApprox]; rw [hdfx_eq]; linarith only [hd_lb]
  have hnum_err : |numApprox - numExact| ≤
      2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 := by
    have hid : numApprox - numExact =
        ((t60 : ℝ) / 2 ^ 60 - tStar) - ((fx60 : ℝ) / 2 ^ 60 - erfInt_real_aux x) := by
      dsimp only [numApprox, numExact]; ring
    rw [hid]
    exact (abs_sub _ _).trans (by dsimp only [tStar]; linarith only [ht_err, hfx_err])
  have hquot_err : |numApprox / denApprox - numExact / denExact| ≤ P - 2 / 2 ^ 60 := by
    have hid : numApprox / denApprox - numExact / denExact =
        (numApprox - numExact) / denApprox +
        (numExact / denExact) * ((denExact - denApprox) / denApprox) := by
      have hd1 : denApprox ≠ 0 := hden_pos.ne'
      have hd2 : denExact ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hd1, hd2]; ring
    rw [hid]
    have htri := abs_add_le ((numApprox - numExact) / denApprox)
      ((numExact / denExact) * ((denExact - denApprox) / denApprox))
    rw [abs_div (numApprox - numExact) denApprox, abs_mul,
      abs_div (denExact - denApprox) denApprox, abs_of_pos hden_pos] at htri
    have hinv64 : (denApprox)⁻¹ ≤ 64 := by
      have h1 : (1 / 64 : ℝ) ≤ denApprox := by dsimp only [denApprox]; rwa [hdfx_eq]
      rw [inv_eq_one_div]; exact (one_div_le_one_div_of_le (by norm_num) h1).trans_eq (by norm_num)
    have ht1 : |numApprox - numExact| / denApprox ≤
        64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul hinv64 hnum_err (abs_nonneg _) (by norm_num)
    have hden_err : |denExact - denApprox| ≤
        (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60 := by
      dsimp only [denApprox, denExact]; rw [hdfx_eq, abs_sub_comm]; exact hd_err_raw
    have ht2 : |numExact / denExact| * (|denExact - denApprox| / denApprox) ≤
        64 * ((D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) := by
      have hd_div : |denExact - denApprox| / denApprox ≤
          64 * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60) := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul hinv64 hden_err (abs_nonneg _) (by norm_num)
      calc |numExact / denExact| * (|denExact - denApprox| / denApprox)
          ≤ (D + 2 * U) * (64 * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) :=
            mul_le_mul hstep_abs hd_div (by positivity) (by linarith only [hD0, hU0])
        _ = 64 * ((D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) := by ring
    linarith only [htri, ht1, ht2, hP]
  -- Relate raw / 2^60 to x + numApprox / denApprox:
  have hdfx_pos : 0 < dfx60 := by rw [hdfx_eq]; omega
  generalize htwo60_def : Nat.shiftLeft 2 60 = two60
  generalize hraw_def :
    bsel (Nat.blt t60 fx60)
      (Nat.sub x60 (Nat.div (Nat.shiftLeft (Nat.sub fx60 t60) 60) dfx60))
      (Nat.add x60 (Nat.div (Nat.shiftLeft (Nat.sub t60 fx60) 60) dfx60)) = raw
  have hraw_err : |(raw : ℝ) / 2 ^ 60 - (x + numApprox / denApprox)| ≤ 1 / 2 ^ 60 := by
    rw [← hraw_def]
    have hdr : (0 : ℝ) < dfx60 := by
      have := (Nat.cast_lt (α := ℝ)).mpr hdfx_pos
      rwa [Nat.cast_zero] at this
    cases hblt : Nat.blt t60 fx60
    · rw [bsel_false]
      have hle_tf : fx60 ≤ t60 := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hblt; cases hblt)
      simp only [Nat.add_eq, Nat.sub_eq, nat_div_eq]
      generalize hq_def : (Nat.shiftLeft (t60 - fx60) 60) / dfx60 = q
      obtain ⟨hq1_raw, hq2_raw⟩ := div_bounds_nat (Nat.shiftLeft (t60 - fx60) 60) dfx60 hdfx_pos
      rw [hq_def] at hq1_raw hq2_raw
      have hsh_cast : ((Nat.shiftLeft (t60 - fx60) 60 : ℕ) : ℝ) = ((t60 : ℝ) - fx60) * 2 ^ 60 := by
        rw [nat_shl_eq, Nat.cast_mul, Nat.cast_sub hle_tf, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsh_cast] at hq1_raw hq2_raw
      clear hq_def hsh_cast
      have hnd : numApprox / denApprox = ((t60 : ℝ) - fx60) / dfx60 := by
        dsimp only [numApprox, denApprox]; field_simp [hS60.ne']
      rw [Nat.cast_add, show ((x60 : ℝ) + q) / 2 ^ 60 - (x + numApprox / denApprox) =
        (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 by rw [hnd]; dsimp only [x]; ring]
      have hlo : -(1 / 2 ^ 60) ≤ (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 := by
        have h1 : ((t60 : ℝ) - fx60) / dfx60 ≤ ((q : ℝ) + 1) / 2 ^ 60 := by
          rw [div_le_div_iff₀ hdr hS60]; linarith only [hq2_raw]
        rw [add_div] at h1; linarith only [h1]
      have hhi : (q : ℝ) / 2 ^ 60 - ((t60 : ℝ) - fx60) / dfx60 ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff₀ hS60 hdr]; linarith only [hq1_raw]
      exact abs_le.mpr ⟨hlo, by linarith only [hhi]⟩
    · rw [bsel_true]
      have hlt_tf : t60 < fx60 := Eq.mp Nat.blt_eq hblt
      simp only [Nat.sub_eq, nat_div_eq]
      generalize hq_def : (Nat.shiftLeft (fx60 - t60) 60) / dfx60 = q
      obtain ⟨hq1_raw, hq2_raw⟩ := div_bounds_nat (Nat.shiftLeft (fx60 - t60) 60) dfx60 hdfx_pos
      rw [hq_def] at hq1_raw hq2_raw
      have hsh_cast : ((Nat.shiftLeft (fx60 - t60) 60 : ℕ) : ℝ) = ((fx60 : ℝ) - t60) * 2 ^ 60 := by
        rw [nat_shl_eq, Nat.cast_mul, Nat.cast_sub hlt_tf.le, Nat.cast_pow, Nat.cast_ofNat]
      rw [hsh_cast] at hq1_raw hq2_raw
      clear hq_def hsh_cast
      have hnd : numApprox / denApprox = -(((fx60 : ℝ) - t60) / dfx60) := by
        dsimp only [numApprox, denApprox]; field_simp [hS60.ne']; ring
      have hq_div_le : (q : ℝ) / 2 ^ 60 ≤ ((fx60 : ℝ) - t60) / dfx60 := by
        rw [div_le_div_iff₀ hS60 hdr]; linarith only [hq1_raw]
      have hexact_ge43 := exactNewton_ge_43_100 he_lo hx0 hx2 hU_bound hU0 hU_hi
      have hne_eq : numExact / denExact = exactNewton eStar x - x := by
        dsimp only [numExact, denExact, tStar]; unfold exactNewton; ring
      have hq_le_x60 : q ≤ x60 := by
        have h1 := (abs_le.mp hquot_err).1
        rw [hnd, hne_eq] at h1
        have hlt_x : (q : ℝ) / 2 ^ 60 < (x60 : ℝ) / 2 ^ 60 := by
          have hx_def : x = (x60 : ℝ) / 2 ^ 60 := rfl
          have hc : (0 : ℝ) ≤ 2 / 2 ^ 60 := by positivity
          linarith only [hq_div_le, h1, hexact_ge43, hP_small, hx_def, hc]
        have hlt_nat : (q : ℝ) < x60 := (div_lt_div_iff_of_pos_right hS60).mp hlt_x
        exact ((Nat.cast_lt (α := ℝ)).mp hlt_nat).le
      rw [Nat.cast_sub hq_le_x60]
      rw [show ((x60 : ℝ) - q) / 2 ^ 60 - (x + numApprox / denApprox) =
        ((fx60 : ℝ) - t60) / dfx60 - (q : ℝ) / 2 ^ 60 by rw [hnd]; dsimp only [x]; ring]
      have hhi : ((fx60 : ℝ) - t60) / dfx60 - (q : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
        have h1 : ((fx60 : ℝ) - t60) / dfx60 ≤ ((q : ℝ) + 1) / 2 ^ 60 := by
          rw [div_le_div_iff₀ hdr hS60]; linarith only [hq2_raw]
        rw [add_div] at h1; linarith only [h1]
      exact abs_le.mpr ⟨by linarith only [hq_div_le], hhi⟩
  clear hraw_def
  have hexact_ge43 := exactNewton_ge_43_100 he_lo hx0 hx2 hU_bound hU0 hU_hi
  have hne_eq : x + numExact / denExact = exactNewton eStar x := by
    dsimp only [numExact, denExact, tStar]; unfold exactNewton; ring
  have hraw_exact : |(raw : ℝ) / 2 ^ 60 - exactNewton eStar x| ≤ P - 1 / 2 ^ 60 := by
    have htri := abs_sub_le ((raw : ℝ) / 2 ^ 60) (x + numApprox / denApprox) (x + numExact / denExact)
    have hsub : (x + numApprox / denApprox) - (x + numExact / denExact) =
        numApprox / denApprox - numExact / denExact := by ring
    rw [hsub, hne_eq] at htri
    linarith only [htri, hraw_err, hquot_err]
  have hraw_le_two60 : raw ≤ two60 := by
    have hub : (raw : ℝ) / 2 ^ 60 < 2 := by
      have h1 := (abs_le.mp hraw_exact).2
      have hc : (0 : ℝ) ≤ 1 / 2 ^ 60 := by positivity
      linarith only [h1, hexact_le, he_hi, hP_small, hc]
    have ht : (two60 : ℝ) = 2 * 2 ^ 60 := by
      rw [← htwo60_def, nat_shl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hlt_R : (raw : ℝ) < two60 := by rw [ht]; linarith [(div_lt_iff₀ hS60).mp hub]
    exact ((Nat.cast_lt (α := ℝ)).mp hlt_R).le
  clear htwo60_def
  have hmin_raw : B.natMin two60 raw = raw := by
    unfold B.natMin
    cases hb : Nat.blt two60 raw
    · rfl
    · have : two60 < raw := Eq.mp Nat.blt_eq hb; omega
  rw [hmin_raw]
  have hc_pos : (0 : ℝ) ≤ 1 / 2 ^ 60 := by positivity
  refine ⟨?_, hraw_exact.trans (by linarith only [hc_pos])⟩
  have hlo := (abs_le.mp hraw_exact).1
  linarith only [hlo, hexact_ge43, hP_small, hc_pos]

private theorem newtonStep60_contract_split {t60 x60 n : ℕ} {eStar Wx D U P D_split D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (_hDs_lo : 0 ≤ D_split) (_hDs_hi : D_split ≤ D) (_hDs_191 : D_split ≤ 191 / 100)
    (hWD1 : (Wx / 2) * D_split + D_split ^ 2 / 4 ≤ 1)
    (hWD2 : ((191 / 100 - D_split) / 2) * D + D ^ 2 / 4 ≤ 1)
    (hD'_poly1 : polyQPrim (Wx / 2) D_split + P ≤ D')
    (hD'_poly2 : polyQPrim ((191 / 100 - D_split) / 2) D + P ≤ D')
    (hD'_quad : 4 * U ^ 2 + P ≤ D') :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  obtain ⟨hlo, herr⟩ := newtonStep60_err he_lo he_hi ht_err hn hx_lo hx_hi hWx
    hD_bound hU_bound hD0 hD_hi hU0 hU_hi hP hP_small
  generalize hx'_def : (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 = x' at hlo herr ⊢
  clear hx'_def
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  change |x' - exactNewton eStar x| ≤ P at herr
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hex_le := exactNewton_le (eStar := eStar) (x := x) (by linarith) hx0
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  refine ⟨hlo, ?_, by linarith, herr⟩
  rcases le_total x eStar with hxe | hex
  · rcases le_total (eStar - x) D_split with hds | hds
    · have hp := exactNewton_poly_left hx0 hx_hi hxe hds hWD1
      linarith
    · have hx_sub : x ≤ 191 / 100 - D_split := by linarith
      have hp := exactNewton_poly_left hx0 hx_sub hxe (by linarith) hWD2
      linarith
  · have hq := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
    have hsq : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

private theorem newtonStep60_contract_quad {t60 x60 n : ℕ} {eStar Wx D U P D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (hD'_left : 2 * D ^ 2 + P ≤ D') (hD'_quad : 4 * U ^ 2 + P ≤ D') :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  obtain ⟨hlo, herr⟩ := newtonStep60_err he_lo he_hi ht_err hn hx_lo hx_hi hWx
    hD_bound hU_bound hD0 hD_hi hU0 hU_hi hP hP_small
  generalize hx'_def : (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 = x' at hlo herr ⊢
  clear hx'_def
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  change |x' - exactNewton eStar x| ≤ P at herr
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hex_le := exactNewton_le (eStar := eStar) (x := x) (by linarith) hx0
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  refine ⟨hlo, ?_, by linarith, herr⟩
  rcases le_total x eStar with hxe | hex
  · have hp := exactNewton_quad_left hx0 hxe (by linarith)
    have hsq : (eStar - x) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · have hq := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
    have hsq : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

/-! ## 5. 8-Step Accuracy of `newtonErfGuess96` & `YValLeft_ok_invV_near_collar` -/

theorem newtonErfGuess96_acc {tB : B} {eStar : ℝ}
    (htB_R : tB.R = 0)
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (htStar_lo : 442 / 1000 ≤ erfInt_real_aux eStar)
    (htStar_hi : erfInt_real_aux eStar ≤ 8794 / 10000)
    (htB_err : |tB.mid - erfInt_real_aux eStar| ≤ 1 / 2 ^ 64) :
    |(newtonErfGuess96 tB : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  have htB_mid_lo : 441 / 1000 ≤ tB.mid := by
    have h1 := (abs_le.mp htB_err).1
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    linarith
  have htB_mid_hi : tB.mid ≤ 881 / 1000 := by
    have h1 := (abs_le.mp htB_err).2
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 1000 := by norm_num
    linarith
  have hcO_le : B.cO ≤ tB.M := by
    have h1 : 0 ≤ ((tB.M : ℝ) - 2 ^ 192) / 2 ^ 96 := by unfold B.mid at htB_mid_lo; linarith
    have h2 : (B.cO : ℝ) ≤ tB.M := by
      rw [cO_eq]; linarith [(le_div_iff₀ hS).mp h1]
    exact (Nat.cast_le (α := ℝ)).mp h2
  have hloNat_mid : (B.loNat tB : ℝ) / 2 ^ 96 = tB.mid := by
    unfold B.loNat B.mid
    rw [htB_R, Nat.add_eq, Nat.add_zero, Nat.sub_eq, Nat.cast_sub hcO_le, cO_eq]
  unfold newtonErfGuess96
  dsimp only []
  generalize hq60_def : Nat.shiftRight (B.loNat tB) 36 = q60
  have hq60_approx : 0 ≤ tB.mid - (q60 : ℝ) / 2 ^ 60 ∧ tB.mid - (q60 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 60 := by
    obtain ⟨h1R, h2R⟩ := shr_bounds_nat (B.loNat tB) 36
    rw [hq60_def] at h1R h2R
    rw [← hloNat_mid, show (2 : ℝ) ^ 96 = 2 ^ 36 * 2 ^ 60 by norm_num]
    constructor
    · rw [sub_nonneg, div_le_div_iff₀ hS60 (by positivity)]; linarith
    · rw [show (B.loNat tB : ℝ) / (2 ^ 36 * 2 ^ 60) - (q60 : ℝ) / 2 ^ 60 =
        ((B.loNat tB : ℝ) - (q60 : ℝ) * 2 ^ 36) / (2 ^ 36 * 2 ^ 60) by ring,
        div_le_div_iff₀ (by positivity) hS60]
      linarith
  clear hq60_def
  have hq60_lt_two60 : q60 ≤ Nat.shiftLeft 2 60 := by
    have h1 : (q60 : ℝ) / 2 ^ 60 < 2 := by linarith [hq60_approx.1]
    have h2 : ((Nat.shiftLeft 2 60 : ℕ) : ℝ) = 2 * 2 ^ 60 := by
      rw [nat_shl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h3 : (q60 : ℝ) < Nat.shiftLeft 2 60 := by rw [h2]; linarith [(div_lt_iff₀ hS60).mp h1]
    exact ((Nat.cast_lt (α := ℝ)).mp h3).le
  generalize ht60_def : B.natMin (Nat.shiftLeft 2 60) q60 = t60
  have ht60_eq : t60 = q60 := by
    rw [← ht60_def]
    unfold B.natMin
    cases hb : Nat.blt (Nat.shiftLeft 2 60) q60
    · rfl
    · have : Nat.shiftLeft 2 60 < q60 := Eq.mp Nat.blt_eq hb; omega
  clear ht60_def
  have ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60 := by
    rw [ht60_eq]
    have h1 := abs_sub_le ((q60 : ℝ) / 2 ^ 60) tB.mid (erfInt_real_aux eStar)
    have h2 : |(q60 : ℝ) / 2 ^ 60 - tB.mid| ≤ 1 / 2 ^ 60 :=
      abs_le.mpr ⟨by linarith [hq60_approx.2], by linarith [hq60_approx.1]⟩
    have hc : (1 : ℝ) / 2 ^ 64 ≤ 1 / 2 ^ 60 := by norm_num
    linarith
  -- Initial iterate x0 = t60 / 2^60 bounds:
  have hx0_lo : 2 / 5 ≤ (t60 : ℝ) / 2 ^ 60 := by
    have h1 := (abs_le.mp ht_err).1
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_hi : (t60 : ℝ) / 2 ^ 60 ≤ 89 / 100 := by
    have h1 := (abs_le.mp ht_err).2
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_U : (t60 : ℝ) / 2 ^ 60 ≤ eStar + 0 := by
    have hsub := sub_erfInt_mono he_lo
    have h47 := erfInt_47_100_bounds.2
    have herr := (abs_le.mp ht_err).2
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 1000 := by norm_num
    linarith
  have hx0_D : eStar - 104 / 100 ≤ (t60 : ℝ) / 2 ^ 60 := by
    have hsub := sub_erfInt_mono he_hi
    have h191 := erfInt_191_100_gt
    have herr := (abs_le.mp ht_err).1
    have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 10000 := by norm_num
    linarith
  -- Step 1: n = 12, Wx = 89/100, D = 104/100, U = 0, Ds = 104/100 -> D1 = 70/100, U1 = 1/10^6
  have hstep1 := newtonStep60_contract_split
    (t60 := t60) (x60 := t60) (n := 12)
    (Wx := 89 / 100) (D := 104 / 100) (U := 0) (P := 1 / 10 ^ 6)
    (D_split := 104 / 100) (D' := 70 / 100)
    he_lo he_hi ht_err (by omega) hx0_lo hx0_hi (by norm_num) hx0_D hx0_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx1_def : newtonStep60 t60 t60 12 = x1 at hstep1 ⊢
  clear hx1_def
  obtain ⟨hx1_lo, hx1_D, hx1_U, hx1_err⟩ := hstep1
  have hx1_Wx : (x1 : ℝ) / 2 ^ 60 ≤ 29 / 20 := by
    let x0 := (t60 : ℝ) / 2 ^ 60
    have hx0_le_e : x0 ≤ eStar := by dsimp only [x0]; linarith
    have hnum_ub : erfInt_real_aux eStar - erfInt_real_aux x0 ≤ 21 / 100 := by
      have hsub := sub_erfInt_mono hx0_hi
      have h89 := erfInt_89_100_gt
      have herr := (abs_le.mp ht_err).1
      have hc : (2 : ℝ) / 2 ^ 60 ≤ 1 / 100 := by norm_num
      dsimp only [x0]; linarith
    have hden_lb : (2 / 5 : ℝ) ≤ Real.exp (-(x0 ^ 2)) := by
      have hx0_sq : x0 ^ 2 ≤ 4 / 5 := by dsimp only [x0]; nlinarith [hx0_lo, hx0_hi]
      have h1 : 1 - x0 ^ 2 / 4 ≤ Real.exp (-(x0 ^ 2) / 4) := by
        linarith [Real.add_one_le_exp (-(x0 ^ 2) / 4)]
      have hpow := pow_le_pow_left₀ (by norm_num) ((by linarith : (4 / 5 : ℝ) ≤ 1 - x0 ^ 2 / 4).trans h1) 4
      have hexp : (Real.exp (-(x0 ^ 2) / 4)) ^ 4 = Real.exp (-(x0 ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact (by norm_num : (2 / 5 : ℝ) ≤ (4 / 5 : ℝ) ^ 4).trans (hpow.trans_eq hexp)
    have hex_ub : exactNewton eStar x0 ≤ 283 / 200 := by
      unfold exactNewton
      have hdiv : (erfInt_real_aux eStar - erfInt_real_aux x0) / Real.exp (-(x0 ^ 2)) ≤
          (21 / 100) / (2 / 5) := by
        rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
        nlinarith [Real.exp_pos (-(x0 ^ 2))]
      dsimp only [x0] at hdiv ⊢; linarith [hx0_hi]
    have herr1 := (abs_le.mp hx1_err).2
    have hc : (1 : ℝ) / 10 ^ 6 ≤ 1 / 100 := by norm_num
    dsimp only [x0] at hex_ub
    linarith
  -- Step 2: n = 12, Wx = 29/20, D = 70/100, U = 1/10^6, Ds = 55/100 -> D2 = 45/100, U2 = 1/1000
  have hstep2 := newtonStep60_contract_split
    (t60 := t60) (x60 := x1) (n := 12)
    (Wx := 29 / 20) (D := 70 / 100) (U := 1 / 10 ^ 6) (P := 1 / 1000)
    (D_split := 55 / 100) (D' := 45 / 100)
    he_lo he_hi ht_err (by omega) hx1_lo hx1_Wx (by norm_num) hx1_D hx1_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx2_def : newtonStep60 t60 x1 12 = x2 at hstep2 ⊢
  clear hx2_def
  obtain ⟨hx2_lo, hx2_D, hx2_U, _⟩ := hstep2
  -- Step 3: n = 16, Wx = 192/100, D = 45/100, U = 1/1000, Ds = 35/100 -> D3 = 24/100, U3 = 21/10000
  have hstep3 := newtonStep60_contract_split
    (t60 := t60) (x60 := x2) (n := 16)
    (Wx := 192 / 100) (D := 45 / 100) (U := 1 / 1000) (P := 21 / 10000)
    (D_split := 35 / 100) (D' := 24 / 100)
    he_lo he_hi ht_err (by omega) hx2_lo (by linarith) (le_rfl) hx2_D hx2_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx3_def : newtonStep60 t60 x2 16 = x3 at hstep3 ⊢
  clear hx3_def
  obtain ⟨hx3_lo, hx3_D, hx3_U, _⟩ := hstep3
  -- Step 4: n = 20, Wx = 192/100, D = 24/100, U = 21/10000, Ds = 19/100 -> D4 = 84/1000, U4 = 3/10^6
  have hstep4 := newtonStep60_contract_split
    (t60 := t60) (x60 := x3) (n := 20)
    (Wx := 192 / 100) (D := 24 / 100) (U := 21 / 10000) (P := 3 / 10 ^ 6)
    (D_split := 19 / 100) (D' := 84 / 1000)
    he_lo he_hi ht_err (by omega) hx3_lo (by linarith) (le_rfl) hx3_D hx3_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx4_def : newtonStep60 t60 x3 20 = x4 at hstep4 ⊢
  clear hx4_def
  obtain ⟨hx4_lo, hx4_D, hx4_U, _⟩ := hstep4
  have hx4_Wx : (x4 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (3 : ℝ) / 10 ^ 6 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 5: n = 24, Wx = 192/100, D = 84/1000, U = 3/10^6, Ds = 70/1000 -> D5 = 122/10000, U5 = 2/10^9
  have hstep5 := newtonStep60_contract_split
    (t60 := t60) (x60 := x4) (n := 24)
    (Wx := 192 / 100) (D := 84 / 1000) (U := 3 / 10 ^ 6) (P := 2 / 10 ^ 9)
    (D_split := 70 / 1000) (D' := 122 / 10000)
    he_lo he_hi ht_err (by omega) hx4_lo hx4_Wx (le_rfl) hx4_D hx4_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [polyQPrim]) (by norm_num [polyQPrim]) (by norm_num)
  generalize hx5_def : newtonStep60 t60 x4 24 = x5 at hstep5 ⊢
  clear hx5_def
  obtain ⟨hx5_lo, hx5_D, hx5_U, _⟩ := hstep5
  have hx5_Wx : (x5 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (2 : ℝ) / 10 ^ 9 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 6: n = 28, Wx = 192/100, D = 122/10000, U = 2/10^9 -> D6 = 30/100000, U6 = 5/10^13
  have hstep6 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x5) (n := 28)
    (Wx := 192 / 100) (D := 122 / 10000) (U := 2 / 10 ^ 9) (P := 5 / 10 ^ 13) (D' := 30 / 100000)
    he_lo he_hi ht_err (by omega) hx5_lo hx5_Wx (le_rfl) hx5_D hx5_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx6_def : newtonStep60 t60 x5 28 = x6 at hstep6 ⊢
  clear hx6_def
  obtain ⟨hx6_lo, hx6_D, hx6_U, _⟩ := hstep6
  have hx6_Wx : (x6 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (5 : ℝ) / 10 ^ 13 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 7: n = 30, Wx = 192/100, D = 30/100000, U = 5/10^13 -> D7 = 181/10^9, U7 = 2/10^14
  have hstep7 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x6) (n := 30)
    (Wx := 192 / 100) (D := 30 / 100000) (U := 5 / 10 ^ 13) (P := 2 / 10 ^ 14) (D' := 181 / 10 ^ 9)
    he_lo he_hi ht_err (by omega) hx6_lo hx6_Wx (le_rfl) hx6_D hx6_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx7_def : newtonStep60 t60 x6 30 = x7 at hstep7 ⊢
  clear hx7_def
  obtain ⟨hx7_lo, hx7_D, hx7_U, _⟩ := hstep7
  have hx7_Wx : (x7 : ℝ) / 2 ^ 60 ≤ 192 / 100 := by
    have hc : (2 : ℝ) / 10 ^ 14 ≤ 1 / 100 := by norm_num
    linarith
  -- Step 8: n = 31, Wx = 192/100, D = 181/10^9, U = 2/10^14 -> D8 = 3/2^45, P8 = 11/10^15
  have hstep8 := newtonStep60_contract_quad
    (t60 := t60) (x60 := x7) (n := 31)
    (Wx := 192 / 100) (D := 181 / 10 ^ 9) (U := 2 / 10 ^ 14) (P := 11 / 10 ^ 15) (D' := 3 / 2 ^ 45)
    he_lo he_hi ht_err (by omega) hx7_lo hx7_Wx (le_rfl) hx7_D hx7_U
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Nat.factorial]) (by norm_num)
    (by norm_num) (by norm_num)
  generalize hx8_def : newtonStep60 t60 x7 31 = x8 at hstep8 ⊢
  clear hx8_def
  obtain ⟨_, hx8_D, hx8_U, _⟩ := hstep8
  have hsh8 : ((Nat.shiftLeft x8 36 : ℕ) : ℝ) / 2 ^ 96 = (x8 : ℝ) / 2 ^ 60 := by
    rw [nat_shl_eq, Nat.cast_mul]; push_cast; ring
  rw [hsh8]
  have hc8 : (11 : ℝ) / 10 ^ 15 ≤ 3 / 2 ^ 45 := by norm_num
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def halfSqrtPiB : B := B.div B.fastSqrtPi B.two

private theorem halfSqrtPiB_props :
    halfSqrtPiB.ok = true ∧
    Nat.blt halfSqrtPiB.R (Nat.shiftLeft 1 26) = true ∧
    B.le B.zero halfSqrtPiB = true ∧
    B.le halfSqrtPiB B.one = true := by
  decide +kernel

private theorem erfInt_diff_ge_div_52 {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 192 / 100) :
    (b - a) / 52 ≤ erfInt_real_aux b - erfInt_real_aux a := by
  let g : ℝ → ℝ := fun s => erfInt_real_aux s - s / 52
  have hg : ∀ s : ℝ, HasDerivAt g (Real.exp (-(s ^ 2)) - 1 / 52) s :=
    fun s => (erfInt_hasDerivAt s).sub ((hasDerivAt_id s).div_const 52)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s hs _ => ⟨_, hg s, by
      have hs_sq : s ^ 2 ≤ 37 / 10 := by nlinarith [ha, hs.1, hs.2, hb]
      have h1 : 1 - s ^ 2 / 32 ≤ Real.exp (-(s ^ 2) / 32) := by
        linarith [Real.add_one_le_exp (-(s ^ 2) / 32)]
      have hpow := pow_le_pow_left₀ (by norm_num)
        ((by linarith : (283 / 320 : ℝ) ≤ 1 - s ^ 2 / 32).trans h1) 32
      have hexp : (Real.exp (-(s ^ 2) / 32)) ^ 32 = Real.exp (-(s ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have hlb := (by norm_num : (1 / 52 : ℝ) ≤ (283 / 320 : ℝ) ^ 32).trans (hpow.trans_eq hexp)
      linarith⟩)
  dsimp only [g] at hle
  linarith

theorem B_max_rad_zero {a b : B} (haR : a.R = 0) (hbR : b.R = 0) :
    (B.max a b).ok = band a.ok b.ok ∧
    (B.max a b).R = 2 ∧
    (B.max a b).mid = max a.mid b.mid := by
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  have hm1 : B.natMax (Nat.add a.M b.R) (Nat.add b.M a.R) = B.natMax a.M b.M := by
    rw [haR, hbR]; rfl
  have hm2 : B.natMax (Nat.add a.M a.R) (Nat.add b.M b.R) = B.natMax a.M b.M := by
    rw [haR, hbR]; rfl
  unfold B.max B.maxR
  rw [hm1, hm2, hsh]
  unfold B.fromShifted B.mid
  generalize hm_def : B.natMax a.M b.M = m
  have hdiv : (m + m) / 2 = m := by omega
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_self, nat_shr_eq, pow_one, hdiv, Nat.zero_div]
  refine ⟨trivial, trivial, ?_⟩
  rw [← hm_def]
  unfold B.natMax
  cases hb : Nat.blt a.M b.M
  · have hle : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    have hleR : (b.M : ℝ) ≤ a.M := by exact_mod_cast hle
    rw [bsel_false, max_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  · have hlt : a.M < b.M := Eq.mp Nat.blt_eq hb
    have hleR : (a.M : ℝ) ≤ b.M := by exact_mod_cast hlt.le
    rw [bsel_true, max_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]

theorem B_min_rad_zero {a b : B} (haR : a.R = 0) (hbR : b.R = 0) :
    (B.min a b).ok = band a.ok b.ok ∧
    (B.min a b).R = 2 ∧
    (B.min a b).mid = min a.mid b.mid := by
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  have hm1 : B.natMin (Nat.add a.M b.R) (Nat.add b.M a.R) = B.natMin a.M b.M := by
    rw [haR, hbR]; rfl
  have hm2 : B.natMin (Nat.add a.M a.R) (Nat.add b.M b.R) = B.natMin a.M b.M := by
    rw [haR, hbR]; rfl
  unfold B.min B.minR
  rw [hm1, hm2, hsh]
  unfold B.fromShifted B.mid
  generalize hm_def : B.natMin a.M b.M = m
  have hdiv : (m + m) / 2 = m := by omega
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_self, nat_shr_eq, pow_one, hdiv, Nat.zero_div]
  refine ⟨trivial, trivial, ?_⟩
  rw [← hm_def]
  unfold B.natMin
  cases hb : Nat.blt a.M b.M
  · have hle : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    have hleR : (b.M : ℝ) ≤ a.M := by exact_mod_cast hle
    rw [bsel_false, min_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]
  · have hlt : a.M < b.M := Eq.mp Nat.blt_eq hb
    have hleR : (a.M : ℝ) ≤ b.M := by exact_mod_cast hlt.le
    rw [bsel_true, min_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]

private theorem erfcinv2cStep_eq_narrow {T : B} {g1 g2 pad mLo mHi : ℕ} {eLo eHi : B}
    (hT_ok : T.ok = true)
    (hnarrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false)
    (hpad : Nat.shiftLeft 1 54 = pad)
    (hmLo : B.natMax B.cO (Nat.sub (Nat.add B.cO g1) pad) = mLo)
    (hmHi : B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add (Nat.add B.cO g1) pad) = mHi)
    (heLo : (⟨mLo, 0, true⟩ : B) = eLo)
    (heHi : (⟨mHi, 0, true⟩ : B) = eHi) :
    erfcinv2cStep T g1 g2 =
      B.hull ⟨mLo, 0, erfcinv2cOk T eLo eHi⟩ ⟨mHi, 0, erfcinv2cOk T eLo eHi⟩ := by
  unfold erfcinv2cStep
  generalize erfcinv2cOk T = okFn
  generalize B.cO = cO_n at hmLo hmHi ⊢
  generalize B.cS = cS_n at hmHi ⊢
  dsimp only []
  rw [hnarrow, bsel_false, bsel_true, hT_ok, hpad, hmLo, hmHi, heLo, heHi]

private theorem natMax_cO_sub_pad_aux {cO_n g1 pad : ℕ} (hle : pad ≤ g1) :
    B.natMax cO_n (Nat.sub (Nat.add cO_n g1) pad) = cO_n + g1 - pad := by
  unfold B.natMax; simp only [Nat.add_eq, Nat.sub_eq]
  cases hb : Nat.blt cO_n (cO_n + g1 - pad)
  · rw [bsel_false]
    have : cO_n + g1 - pad ≤ cO_n := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
    omega
  · rfl

private theorem natMin_cO_twoS_add_pad_aux {cO_n cS_n g1 pad : ℕ} (hle : g1 + pad ≤ 2 * cS_n) :
    B.natMin (Nat.add cO_n (Nat.shiftLeft cS_n 1)) (Nat.add (Nat.add cO_n g1) pad) =
      cO_n + g1 + pad := by
  have hsh2 : Nat.shiftLeft cS_n 1 = 2 * cS_n := by rw [nat_shl_eq]; ring
  simp only [Nat.add_eq, hsh2]
  unfold B.natMin
  cases hb : Nat.blt (cO_n + 2 * cS_n) (cO_n + g1 + pad)
  · rfl
  · have : cO_n + 2 * cS_n < cO_n + g1 + pad := Eq.mp Nat.blt_eq hb; omega

private theorem hull_mk_eq_of_ok {mLo mHi : ℕ} {eLo eHi : B} {k : Bool}
    (hk : k = true) (heLo : (⟨mLo, 0, true⟩ : B) = eLo) (heHi : (⟨mHi, 0, true⟩ : B) = eHi) :
    B.hull ⟨mLo, 0, k⟩ ⟨mHi, 0, k⟩ = B.hull eLo eHi := by
  subst hk; subst heLo; subst heHi; rfl

private theorem collar_target_ok_rad {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96) :
    (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).ok = true ∧
    (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).rad ≤ 1 / 2 ^ 68 ∧
    Bmem (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)))
      ((Real.sqrt Real.pi / 2) * (1 - 2 * p.mid)) := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hc_296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hp_rad : p.rad = 0 := by unfold B.rad; rw [hp_R]; simp
  have hp_mem : Bmem p p.mid := Bmem_mid_of_rad_zero
  have hc_lo3 : 3 / 1024 ≤ p.mid := by linarith
  have hc_hi2 : p.mid ≤ 1 / 2 := by linarith
  have hk_ok : halfSqrtPiB.ok = true := halfSqrtPiB_props.1
  have hk_blt : Nat.blt halfSqrtPiB.R (Nat.shiftLeft 1 26) = true := halfSqrtPiB_props.2.1
  have hmem_k : Bmem halfSqrtPiB (Real.sqrt Real.pi / 2) := by
    unfold halfSqrtPiB; rw [B.fastSqrtPi_eq]; exact Bmem_div Bmem_sqrtPi Bmem_two
  have hk_rad : halfSqrtPiB.rad ≤ 1 / 2 ^ 70 := by
    have hlt := Eq.mp Nat.blt_eq hk_blt
    have hR : (halfSqrtPiB.R : ℝ) ≤ 2 ^ 26 := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hlt.le
      rw [nat_shl_eq] at hc; push_cast at hc; linarith
    unfold B.rad
    calc (halfSqrtPiB.R : ℝ) / 2 ^ 96 ≤ 2 ^ 26 / 2 ^ 96 := div_le_div_of_nonneg_right hR hS.le
      _ = 1 / 2 ^ 70 := by norm_num
  have hk_abs : |halfSqrtPiB.mid| + halfSqrtPiB.rad ≤ 2 := by
    have hin := hmem_k hk_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add halfSqrtPiB.mid (Real.sqrt Real.pi / 2)
    have habs : |Real.sqrt Real.pi / 2| = Real.sqrt Real.pi / 2 := abs_of_nonneg (by positivity)
    rw [habs] at htri
    have hsp : Real.sqrt Real.pi / 2 ≤ 1 := by
      have hpi4 : Real.pi ≤ 2 ^ 2 := by linarith [Real.pi_lt_d20]
      have hsp2 : Real.sqrt Real.pi ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt hpi4
      linarith
    have hc_kr : (1 : ℝ) / 2 ^ 70 ≤ 1 / 4 := by norm_num
    linarith
  have h2_mid : B.two.mid = 2 ∧ B.two.rad = 0 := by
    have hlb := B.two_exact.2.1; have hub := B.two_exact.2.2
    unfold B.lbOf at hlb; unfold B.ubOf at hub
    constructor <;> linarith
  have hp_abs : |p.mid| + p.rad ≤ 1 := by
    rw [hp_rad, abs_of_nonneg (by linarith)]; linarith
  obtain ⟨hp2_ok, hp2_rad⟩ := B_mul_ok_rad (a := B.two) (b := p) (A := 2) (K := 1)
    (by rw [h2_mid.1, h2_mid.2]; norm_num) hp_abs (by norm_num) (by norm_num)
  rw [B.two_exact.1, hp_ok] at hp2_ok; simp only [band] at hp2_ok
  rw [hp_rad, h2_mid.2] at hp2_rad
  have hp2_rad' : (B.mul B.two p).rad ≤ 4 / 2 ^ 96 := by linarith
  have hp2_mem : Bmem (B.mul B.two p) (2 * p.mid) := Bmem_mul Bmem_two hp_mem
  have hp2_mid_le : |(B.mul B.two p).mid| ≤ 2 := by
    have hin := hp2_mem hp2_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (B.mul B.two p).mid (2 * p.mid)
    have habs : |2 * p.mid| = 2 * p.mid := abs_of_nonneg (by linarith)
    rw [habs] at htri
    have hc4 : (4 : ℝ) / 2 ^ 96 ≤ 1 / 4 := by norm_num
    linarith
  have h1_mid : B.one.mid = 1 ∧ B.one.rad = 0 := by
    have hlb := B.one_exact.2.1; have hub := B.one_exact.2.2
    unfold B.lbOf at hlb; unfold B.ubOf at hub
    constructor <;> linarith
  obtain ⟨hs_ok, hs_rad⟩ := B_sub_ok_rad (a := B.one) (b := B.mul B.two p)
    (by linarith) (by rw [h1_mid.1]; linarith [abs_one_sub_le (B.mul B.two p).mid])
  rw [B.one_exact.1, hp2_ok] at hs_ok; simp only [band] at hs_ok
  rw [h1_mid.2, zero_add] at hs_rad
  have hs_mem : Bmem (B.sub B.one (B.mul B.two p)) (1 - 2 * p.mid) := Bmem_sub Bmem_one hp2_mem
  have hs_abs : |(B.sub B.one (B.mul B.two p)).mid| + (B.sub B.one (B.mul B.two p)).rad ≤ 2 := by
    have hin := hs_mem hs_ok; unfold Bin at hin
    have htri := abs_le_abs_sub_add (B.sub B.one (B.mul B.two p)).mid (1 - 2 * p.mid)
    have habs : |1 - 2 * p.mid| = 1 - 2 * p.mid := abs_of_nonneg (by linarith)
    rw [habs] at htri
    have hc4 : (4 : ℝ) / 2 ^ 96 ≤ 1 / 8 := by norm_num
    linarith
  obtain ⟨hT_ok, hT_rad_raw⟩ := B_mul_ok_rad (a := halfSqrtPiB) (b := B.sub B.one (B.mul B.two p))
    hk_abs hs_abs (by norm_num) (by norm_num)
  rw [hk_ok, hs_ok] at hT_ok; simp only [band] at hT_ok
  have hT_rad : (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).rad ≤ 1 / 2 ^ 68 := by
    rw [hs_rad] at hT_rad_raw
    have hc : 2 * ((4 : ℝ) / 2 ^ 96) + 2 * (1 / 2 ^ 70) + 4 / 2 ^ 96 ≤ 1 / 2 ^ 68 := by norm_num
    linarith only [hT_rad_raw, hp2_rad', hk_rad, hc]
  exact ⟨hT_ok, hT_rad, Bmem_mul hmem_k hs_mem⟩

private theorem collar_tLo_narrow_acc {T : B} {eStar tStar : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_lo : 442 / 1000 ≤ tStar) (ht_hi : tStar ≤ 8794 / 10000)
    (ht_spec : erfInt_real_aux eStar = tStar)
    (hT_ok : T.ok = true) (hT_rad : T.rad ≤ 1 / 2 ^ 68) (hT_mem : Bmem T tStar) :
    Nat.blt (Nat.shiftLeft 1 50) T.R = false ∧
    T.lowerBall.ok = true ∧ T.lowerBall.R = 0 ∧ T.lowerBall.mid = T.mid - T.rad ∧
    T.upperBall.ok = true ∧ T.upperBall.R = 0 ∧ T.upperBall.mid = T.mid + T.rad ∧
    |(newtonErfGuess96 T.lowerBall : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hT_in : |tStar - T.mid| ≤ T.rad := hT_mem hT_ok
  have hT_narrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false := by
    have hR : (T.R : ℝ) ≤ 2 ^ 28 := by
      have : (T.R : ℝ) / 2 ^ 96 ≤ 2 ^ 28 / 2 ^ 96 := by
        unfold B.rad at hT_rad; exact hT_rad.trans (by norm_num)
      exact (div_le_div_iff_of_pos_right hS).mp this
    have hlt50_R : (T.R : ℝ) < ((Nat.shiftLeft 1 50 : ℕ) : ℝ) := by
      rw [nat_shl_eq, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      have : (2 : ℝ) ^ 28 < 1 * 2 ^ 50 := by norm_num
      linarith
    have hlt50 : T.R < Nat.shiftLeft 1 50 := (Nat.cast_lt (α := ℝ)).mp hlt50_R
    cases hb : Nat.blt (Nat.shiftLeft 1 50) T.R
    · rfl
    · exfalso; exact lt_asymm hlt50 (Eq.mp Nat.blt_eq hb)
  have hTR_le_TM : T.R ≤ T.M := by
    have hc_tr : (1 : ℝ) / 2 ^ 68 ≤ 1 / 10 := by norm_num
    have hmid_pos : 0 ≤ T.mid - T.rad := by linarith [(abs_le.mp hT_in).2]
    unfold B.mid B.rad at hmid_pos
    have : 0 ≤ ((T.M : ℝ) - 2 ^ 192 - T.R) / 2 ^ 96 := by linarith
    have hnum := (le_div_iff₀ hS).mp this
    have hc_192 : (0 : ℝ) ≤ 2 ^ 192 := by positivity
    have hR : (T.R : ℝ) ≤ T.M := by linarith
    exact (Nat.cast_le (α := ℝ)).mp hR
  have htLo_R : T.lowerBall.R = 0 := Nat.sub_eq_zero_of_le hTR_le_TM
  have htLo_mid : T.lowerBall.mid = T.mid - T.rad := by
    unfold B.lowerBall B.mid B.rad
    simp only [Nat.sub_eq, Nat.cast_sub hTR_le_TM]; ring
  have htHi_mid : T.upperBall.mid = T.mid + T.rad := by
    unfold B.upperBall B.mid B.rad
    simp only [Nat.add_eq, Nat.cast_add]; ring
  have htLo_err : |T.lowerBall.mid - erfInt_real_aux eStar| ≤ 1 / 2 ^ 64 := by
    rw [htLo_mid, ht_spec]
    have h1 := (abs_le.mp hT_in).1; have h2 := (abs_le.mp hT_in).2
    have hr0 : 0 ≤ T.rad := B_rad_nonneg T
    have hc_64 : 2 * ((1 : ℝ) / 2 ^ 68) ≤ 1 / 2 ^ 64 := by norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg1_acc := newtonErfGuess96_acc htLo_R he_lo he_hi
    (ht_spec.symm ▸ ht_lo) (ht_spec.symm ▸ ht_hi) htLo_err
  exact ⟨hT_narrow, hT_ok, htLo_R, htLo_mid, hT_ok, rfl, htHi_mid, hg1_acc⟩

private theorem erfcinv2cStep_collar_ok_rad {T : B} {g1 g2 : ℕ} {eStar tStar : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_spec : erfInt_real_aux eStar = tStar)
    (hT_ok : T.ok = true) (hT_rad : T.rad ≤ 1 / 2 ^ 68) (hT_in : |tStar - T.mid| ≤ T.rad)
    (hT_narrow : Nat.blt (Nat.shiftLeft 1 50) T.R = false)
    (htLo_ok : T.lowerBall.ok = true) (htLo_R : T.lowerBall.R = 0)
    (htLo_mid : T.lowerBall.mid = T.mid - T.rad)
    (htHi_ok : T.upperBall.ok = true) (htHi_R : T.upperBall.R = 0)
    (htHi_mid : T.upperBall.mid = T.mid + T.rad)
    (hg1_acc : |(g1 : ℝ) / 2 ^ 96 - eStar| ≤ 3 / 2 ^ 45) :
    (erfcinv2cStep T g1 g2).ok = true ∧
    (erfcinv2cStep T g1 g2).rad ≤ 1 / 2 ^ 41 ∧
    |(erfcinv2cStep T g1 g2).mid| + (erfcinv2cStep T g1 g2).rad ≤ 2 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  generalize hpad_def : Nat.shiftLeft 1 54 = pad
  generalize hmLo_def : B.natMax B.cO (Nat.sub (Nat.add B.cO g1) pad) = mLo
  generalize hmHi_def : B.natMin (Nat.add B.cO (Nat.shiftLeft B.cS 1)) (Nat.add (Nat.add B.cO g1) pad) = mHi
  generalize heLo_def : (⟨mLo, 0, true⟩ : B) = eLo
  generalize heHi_def : (⟨mHi, 0, true⟩ : B) = eHi
  have hstep_eq : erfcinv2cStep T g1 g2 =
      B.hull ⟨mLo, 0, erfcinv2cOk T eLo eHi⟩ ⟨mHi, 0, erfcinv2cOk T eLo eHi⟩ :=
    erfcinv2cStep_eq_narrow hT_ok hT_narrow hpad_def hmLo_def hmHi_def heLo_def heHi_def
  have heLo_ok : eLo.ok = true := by rw [← heLo_def]
  have heHi_ok : eHi.ok = true := by rw [← heHi_def]
  have heLo_R : eLo.R = 0 := by rw [← heLo_def]
  have heHi_R : eHi.R = 0 := by rw [← heHi_def]
  have heLo_M : eLo.M = mLo := by rw [← heLo_def]
  have heHi_M : eHi.M = mHi := by rw [← heHi_def]
  have hpad_R : (pad : ℝ) / 2 ^ 96 = 8 / 2 ^ 45 := by
    rw [← hpad_def, nat_shl_eq, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]; norm_num
  have hpad_le_g1 : pad ≤ g1 := by
    have h1 : (pad : ℝ) / 2 ^ 96 ≤ (g1 : ℝ) / 2 ^ 96 := by
      rw [hpad_R]
      have hlo := (abs_le.mp hg1_acc).1
      have hc : (11 : ℝ) / 2 ^ 45 ≤ 47 / 100 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp ((div_le_div_iff_of_pos_right hS).mp h1)
  have hg1_pad_le : g1 + pad ≤ 2 * B.cS := by
    have h1 : ((g1 : ℝ) + pad) / 2 ^ 96 ≤ 2 := by
      rw [add_div, hpad_R]
      have hhi := (abs_le.mp hg1_acc).2
      have hc : (11 : ℝ) / 2 ^ 45 ≤ 9 / 100 := by norm_num
      linarith
    have h2 : ((g1 + pad : ℕ) : ℝ) ≤ ((2 * B.cS : ℕ) : ℝ) := by
      push_cast; rw [cS_eq]; linarith [(div_le_iff₀ hS).mp h1]
    exact (Nat.cast_le (α := ℝ)).mp h2
  have hmLo_eq : mLo = B.cO + g1 - pad :=
    hmLo_def.symm.trans (natMax_cO_sub_pad_aux hpad_le_g1)
  have hmHi_eq : mHi = B.cO + g1 + pad :=
    hmHi_def.symm.trans (natMin_cO_twoS_add_pad_aux hg1_pad_le)
  clear hmLo_def hmHi_def hg1_pad_le
  have heLo_mid : eLo.mid = (g1 : ℝ) / 2 ^ 96 - 8 / 2 ^ 45 := by
    unfold B.mid; rw [heLo_M, hmLo_eq]
    have hle : pad ≤ B.cO + g1 := Nat.le_trans hpad_le_g1 (Nat.le_add_left g1 B.cO)
    rw [Nat.cast_sub hle, Nat.cast_add, cO_eq, ← hpad_R]; ring
  have heHi_mid : eHi.mid = (g1 : ℝ) / 2 ^ 96 + 8 / 2 ^ 45 := by
    unfold B.mid; rw [heHi_M, hmHi_eq, Nat.cast_add, Nat.cast_add, cO_eq, ← hpad_R]; ring
  have heLo_bounds : 1 / 4 ≤ eLo.mid ∧ eLo.mid ≤ eStar - 5 / 2 ^ 45 := by
    rw [heLo_mid]
    have h1 := (abs_le.mp hg1_acc).1; have h2 := (abs_le.mp hg1_acc).2
    have hc : (11 : ℝ) / 2 ^ 45 ≤ 22 / 100 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have heHi_bounds : eStar + 5 / 2 ^ 45 ≤ eHi.mid ∧ eHi.mid ≤ 192 / 100 := by
    rw [heHi_mid]
    have h1 := (abs_le.mp hg1_acc).1; have h2 := (abs_le.mp hg1_acc).2
    have hc : (11 : ℝ) / 2 ^ 45 ≤ 1 / 100 := by norm_num
    exact ⟨by linarith, by linarith⟩
  have hc_545 : (0 : ℝ) ≤ 5 / 2 ^ 45 := by positivity
  have heLo_rad : eLo.rad = 0 := by unfold B.rad; rw [heLo_R]; simp
  have heHi_rad : eHi.rad = 0 := by unfold B.rad; rw [heHi_R]; simp
  have hchk1 : B.nonneg eLo = true :=
    nonneg_of_zero_le heLo_ok (by unfold B.lbOf; rw [heLo_rad]; linarith [heLo_bounds.1])
  have hchk2 : B.le eLo eHi = true :=
    le_true_of_ubOf_le_lbOf heLo_ok heHi_ok (by
      unfold B.ubOf B.lbOf; rw [heLo_rad, heHi_rad]
      linarith [hc_545, heLo_bounds.2, heHi_bounds.1])
  have hchk3 : B.le eHi B.two = true :=
    le_true_of_ubOf_le_lbOf heHi_ok B.two_exact.1
      (by unfold B.ubOf; rw [B.two_exact.2.1, heHi_rad]; linarith [heHi_bounds.2])
  obtain ⟨herfLo_ok, herfLo_rad⟩ := erfInt32_ok_rad (eB := eLo) heLo_ok heLo_R
    heLo_bounds.1 (by linarith [hc_545, heLo_bounds.2])
  obtain ⟨herfHi_ok, herfHi_rad⟩ := erfInt32_ok_rad (eB := eHi) heHi_ok heHi_R
    (by linarith [hc_545, heHi_bounds.1]) (by linarith [heHi_bounds.2])
  have hchk4 : B.le (erfInt32 eLo) T.lowerBall = true := by
    refine le_true_of_ubOf_le_lbOf herfLo_ok htLo_ok ?_
    have hin := (Bmem_erfInt32_aux (eB := eLo) Bmem_mid_of_rad_zero) herfLo_ok
    unfold Bin at hin
    have hgap := erfInt_diff_ge_div_52 (a := eLo.mid) (b := eStar)
      (by linarith [heLo_bounds.1]) (by linarith [hc_545, heLo_bounds.2]) (by linarith)
    have hgap5 : (5 / 2 ^ 45 : ℝ) / 52 ≤ (eStar - eLo.mid) / 52 :=
      div_le_div_of_nonneg_right (by linarith [heLo_bounds.2]) (by norm_num)
    have htLo_rad : T.lowerBall.rad = 0 := by unfold B.rad; rw [htLo_R]; simp
    unfold B.ubOf B.lbOf
    rw [htLo_rad, htLo_mid]
    have h1 := (abs_le.mp hin).1; have h2 := (abs_le.mp hT_in).2
    have hc_gap : 2 * ((3 : ℝ) / 2 ^ 51) + 1 / 2 ^ 68 ≤ (5 / 2 ^ 45) / 52 := by norm_num
    linarith only [h1, h2, herfLo_rad, hT_rad, hgap, hgap5, hc_gap, ht_spec]
  have hchk5 : B.le T.upperBall (erfInt32 eHi) = true := by
    refine le_true_of_ubOf_le_lbOf htHi_ok herfHi_ok ?_
    have hin := (Bmem_erfInt32_aux (eB := eHi) Bmem_mid_of_rad_zero) herfHi_ok
    unfold Bin at hin
    have hgap := erfInt_diff_ge_div_52 (a := eStar) (b := eHi.mid)
      (by linarith) (by linarith [hc_545, heHi_bounds.1]) heHi_bounds.2
    have hgap5 : (5 / 2 ^ 45 : ℝ) / 52 ≤ (eHi.mid - eStar) / 52 :=
      div_le_div_of_nonneg_right (by linarith [heHi_bounds.1]) (by norm_num)
    have htHi_rad : T.upperBall.rad = 0 := by unfold B.rad; rw [htHi_R]; simp
    unfold B.ubOf B.lbOf
    rw [htHi_rad, htHi_mid]
    have h1 := (abs_le.mp hin).2; have h2 := (abs_le.mp hT_in).1
    have hc_gap : 2 * ((3 : ℝ) / 2 ^ 51) + 1 / 2 ^ 68 ≤ (5 / 2 ^ 45) / 52 := by norm_num
    linarith only [h1, h2, herfHi_rad, hT_rad, hgap, hgap5, hc_gap, ht_spec]
  have hokBracket : erfcinv2cOk T eLo eHi = true :=
    band_eq_true_iff.mpr ⟨band_eq_true_iff.mpr ⟨hchk1, hchk2⟩,
      band_eq_true_iff.mpr ⟨hchk3, band_eq_true_iff.mpr ⟨hchk4, hchk5⟩⟩⟩
  have hmLo_le_mHi : eLo.M ≤ eHi.M := by
    rw [heLo_M, heHi_M, hmLo_eq, hmHi_eq]
    exact (Nat.sub_le (B.cO + g1) pad).trans (Nat.le_add_right (B.cO + g1) pad)
  have heB_eq : erfcinv2cStep T g1 g2 = B.hull eLo eHi :=
    hstep_eq.trans (hull_mk_eq_of_ok hokBracket heLo_def heHi_def)
  obtain ⟨heB_ok, heB_rad, heB_lb, heB_ub⟩ :=
    B_hull_rad_zero_ok_rad (a := eLo) (b := eHi) heLo_R heHi_R hmLo_le_mHi
  rw [heLo_ok, heHi_ok] at heB_ok; simp only [band] at heB_ok
  generalize heB_def : erfcinv2cStep T g1 g2 = eB at heB_eq ⊢
  clear heB_def hstep_eq hokBracket
  rw [← heB_eq] at heB_ok heB_rad heB_lb heB_ub
  have heB_rad_41 : eB.rad ≤ 1 / 2 ^ 41 := by
    rw [heLo_mid, heHi_mid] at heB_rad
    have hdiff : ((g1 : ℝ) / 2 ^ 96 + 8 / 2 ^ 45 - ((g1 : ℝ) / 2 ^ 96 - 8 / 2 ^ 45)) / 2 = 8 / 2 ^ 45 := by ring
    rw [hdiff] at heB_rad
    have hc : (8 : ℝ) / 2 ^ 45 + 3 / 2 ^ 96 ≤ 1 / 2 ^ 41 := by norm_num
    linarith only [heB_rad, hc]
  have heB_abs2 : |eB.mid| + eB.rad ≤ 2 := by
    unfold B.lbOf at heB_lb
    unfold B.ubOf at heB_ub
    have hc3 : (3 : ℝ) / 2 ^ 96 ≤ 1 / 100 := by norm_num
    have heB_rad_nn : 0 ≤ eB.rad := B_rad_nonneg eB
    rw [abs_of_nonneg (by linarith only [heLo_bounds.1, heB_lb, hc3, heB_rad_nn])]
    linarith only [heHi_bounds.2, heB_ub, hc3]
  exact ⟨heB_ok, heB_rad_41, heB_abs2⟩

theorem YValLeft_ok_invV_near_collar {p : B}
    (hp_ok : p.ok = true) (hp_R : p.R = 0)
    (hp_lo : 1 / 256 - 2 / 2 ^ 96 ≤ p.mid)
    (hp_hi : p.mid ≤ 1 / 4 + 2 / 2 ^ 96) :
    (YValLeft p).ok = true ∧ B.invV (YValLeft p) = true := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hc_296 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hp_mem : Bmem p p.mid := Bmem_mid_of_rad_zero
  have hc_lo3 : 3 / 1024 ≤ p.mid := by linarith
  have hc_hi2 : p.mid ≤ 1 / 2 := by linarith
  have hneq_half : B.exactEq p B.half = false := by
    cases heq : B.exactEq p B.half
    · rfl
    · exfalso; have := B.exactEq_sound heq hp_mem Bmem_half; linarith
  obtain ⟨he_lo, he_hi, ht_lo, ht_hi⟩ := e_ext_collar_bounds hp_lo hp_hi
  have ht_spec : erfInt_real_aux (e_ext p.mid) = (Real.sqrt Real.pi / 2) * (1 - 2 * p.mid) :=
    (e_ext_spec hc_lo3 (by linarith)).2
  generalize heStar_def : e_ext p.mid = eStar at he_lo he_hi ht_spec
  generalize htStar_def : (Real.sqrt Real.pi / 2) * (1 - 2 * p.mid) = tStar at ht_lo ht_hi ht_spec
  obtain ⟨hT_ok, hT_rad, hT_mem_raw⟩ := collar_target_ok_rad hp_ok hp_R hp_lo hp_hi
  rw [htStar_def] at hT_mem_raw
  have hy_eq_raw : YValLeft p =
      expNeg32 (B.sq (erfcinv2cStep (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)))
        (newtonErfGuess96 (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).lowerBall)
        (newtonErfGuess96 (B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p))).upperBall))) := by
    unfold YValLeft
    rw [hneq_half, bsel_false, erfcinv2c_eq_step, hneq_half, bsel_false]
    rfl
  generalize hT_def : B.mul halfSqrtPiB (B.sub B.one (B.mul B.two p)) = T at hT_ok hT_rad hT_mem_raw hy_eq_raw
  clear hT_def
  obtain ⟨hT_narrow, htLo_ok, htLo_R, htLo_mid, htHi_ok, htHi_R, htHi_mid, hg1_acc⟩ :=
    collar_tLo_narrow_acc he_lo he_hi ht_lo ht_hi ht_spec hT_ok hT_rad hT_mem_raw
  generalize hg1_def : newtonErfGuess96 T.lowerBall = g1 at hg1_acc hy_eq_raw
  generalize hg2_def : newtonErfGuess96 T.upperBall = g2 at hy_eq_raw
  clear hg1_def hg2_def
  obtain ⟨heB_ok, heB_rad_41, heB_abs2⟩ :=
    erfcinv2cStep_collar_ok_rad (g1 := g1) (g2 := g2) he_lo he_hi ht_spec
      hT_ok hT_rad (hT_mem_raw hT_ok) hT_narrow htLo_ok htLo_R htLo_mid htHi_ok htHi_R htHi_mid hg1_acc
  have heB_mem_raw : Bmem (erfcinv2cStep T g1 g2) eStar := by
    rw [← heStar_def]
    exact Bmem_erfcinv2cStep g1 g2 (htStar_def ▸ hT_mem_raw) hc_lo3 hc_hi2
  generalize heB_def : erfcinv2cStep T g1 g2 = eB at heB_ok heB_rad_41 heB_abs2 heB_mem_raw hy_eq_raw
  clear heB_def
  obtain ⟨hu_ok, hu_rad⟩ := B_sq_ok_rad (a := eB) (K := 2) heB_abs2
  rw [heB_ok] at hu_ok
  have hu_mem : Bmem (B.sq eB) (eStar ^ 2) := Bmem_sq heB_mem_raw
  generalize huB_def : B.sq eB = uB at hu_ok hu_rad hu_mem hy_eq_raw
  clear huB_def
  have hu_rad_38 : uB.rad ≤ 1 / 2 ^ 38 := by
    have hc : 4 * ((1 : ℝ) / 2 ^ 41) + 4 / 2 ^ 96 ≤ 1 / 2 ^ 38 := by norm_num
    linarith only [hu_rad, heB_rad_41, hc]
  have hu_in := hu_mem hu_ok; unfold Bin at hu_in
  have heStar_sq_lo : 1 / 5 ≤ eStar ^ 2 := by nlinarith only [he_lo]
  have heStar_sq_hi : eStar ^ 2 ≤ 37 / 10 := by nlinarith only [he_lo, he_hi]
  have hc_u38 : 2 * ((1 : ℝ) / 2 ^ 38) ≤ 1 / 10 := by norm_num
  have hu_lb : 0 ≤ uB.lbOf := by
    unfold B.lbOf; have h := (abs_le.mp hu_in).2; linarith only [h, heStar_sq_lo, hu_rad_38, hc_u38]
  have hu_ub : uB.ubOf ≤ 4 := by
    unfold B.ubOf; have h := (abs_le.mp hu_in).1; linarith only [h, heStar_sq_hi, hu_rad_38, hc_u38]
  obtain ⟨hexp_ok, hexp_rad⟩ := expNeg32_ok_rad hu_ok hu_mem hu_lb hu_ub
    (hu_rad_38.trans (by norm_num))
  rw [← hy_eq_raw] at hexp_ok hexp_rad
  have hy_mem : Bmem (YValLeft p) (Y_ext p.mid) := YValLeft_ext_sound hp_mem hc_lo3 hc_hi2
  generalize hyB_def : YValLeft p = yB at hexp_ok hexp_rad hy_mem ⊢
  clear hyB_def hy_eq_raw
  refine ⟨hexp_ok, ?_⟩
  have hy_rad : yB.rad ≤ 1 / 2 ^ 13 := by
    have hc : (2 : ℝ) ^ 46 / 2 ^ 96 + 2 ^ 24 * (1 / 2 ^ 38) + 2 ^ 30 / 2 ^ 96 ≤ 1 / 2 ^ 13 := by norm_num
    linarith only [hexp_rad, hu_rad_38, hc]
  have hy_in := hy_mem hexp_ok; unfold Bin at hy_in
  have hy_val_lb : 1 / 64 ≤ Y_ext p.mid := by
    unfold Y_ext; rw [heStar_def]; exact exp_neg_ge_of_le_37_10 heStar_sq_hi
  have hc13 : (1 : ℝ) / 2 ^ 13 ≤ 1 / 256 := by norm_num
  have hmid_pos : 1 / 128 ≤ yB.mid := by
    have h := (abs_le.mp hy_in).2; linarith only [h, hy_val_lb, hy_rad, hc13]
  have hy_rad_lt : yB.rad < |yB.mid| := by
    rw [abs_of_nonneg (by linarith only [hmid_pos])]
    linarith only [hy_rad, hc13, hmid_pos]
  rw [← am_eq_abs_mid] at hy_rad_lt
  unfold B.rad at hy_rad_lt
  have hlt_R : (yB.R : ℝ) < B.am yB :=
    (div_lt_div_iff_of_pos_right hS).mp hy_rad_lt
  have hlt_nat : yB.R < B.am yB := (Nat.cast_lt (α := ℝ)).mp hlt_R
  exact Nat.blt_eq.mpr hlt_nat

end

end YuHalf.Profile.NewtonOk

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Profile.IsoProfile`: Universal `C^{1,1}` Concave Symmetric Profile `S_iso` (Section 4)

Defines the real Gaussian-collar isoperimetric profile `S_iso : ℝ → ℝ` on `[0, 1]` and proves
soundness of all pure-core evaluators in `YuHalf.Cert.ProfileEval`:
* `erfInt_real e := ∫ t in (0 : ℝ)..e, Real.exp (-t²)` on `[0, 2]`.
* `e_iso c ∈ [0, 2]` on `c ∈ [1/256, 1/2]` solving `erfInt_real (e_iso c) = (√π / 2)(1 - 2c)`
  (defined via IVT on the compact interval `[0, 2]` — zero improper integrals needed because
  `S_iso` uses the linear collar `κ₀ c` on `[0, 1/256]`!).
* `Y_iso c := Real.exp (-(e_iso c)²)` and `Y_iso_deriv c := 2 √π (e_iso c)` on `[1/256, 1/2]`.
* Glued symmetric `C^{1,1}` profile `S_iso`, its continuous first derivative `S_iso_deriv`,
  and its piecewise-continuous second derivative `S_iso_deriv2` on `(0, 1) \ {a₁, a₂, 1-a₂, 1-a₁}`.
* `C^{1,1}` quadratic Taylor lower bound `c11_taylor_lower` across knots (Lemma 4.1(4)).
-/

namespace YuHalf.Profile

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

noncomputable section

/-! ## Finite Error-Integral `∫₀ᵉ exp(-t²) dt` and Compact Inverse `e_iso` on `[1/256, 1/2]` -/

def a1_iso : ℝ := 1 / 256
def a2_iso : ℝ := 1 / 4

noncomputable def erfInt_real (e : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..e, Real.exp (-(t ^ 2))

theorem Bmem_expNeg32 {uB : B} {u : ℝ} (hu : Bmem uB u) :
    Bmem (expNeg32 uB) (Real.exp (-u)) :=
  Bmem_expNeg32_aux hu

theorem Bmem_erfInt32 {eB : B} {e : ℝ} (he : Bmem eB e) :
    Bmem (erfInt32 eB) (erfInt_real e) :=
  Bmem_erfInt32_aux he

/-- Unique root `e ∈ [0, 2]` of `erfInt_real e = (√π / 2)(1 - 2c)` for `c ∈ [1/256, 1/2]`. -/
noncomputable def e_iso (c : ℝ) : ℝ :=
  if h : ∃ e ∈ Set.Icc (0 : ℝ) 2,
      erfInt_real e = (Real.sqrt Real.pi / 2) * (1 - 2 * c)
  then Classical.choose h
  else 0

theorem e_iso_eq_e_ext {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    e_iso c = e_ext c := by
  have hc_lo : 3 / 1024 ≤ c := by unfold a1_iso at hc0; linarith
  have hc_hi : c ≤ 1021 / 1024 := by linarith
  have hspec := e_ext_spec hc_lo hc_hi
  have hnn := e_ext_nonneg hc_lo hc1
  have hex : ∃ e ∈ Set.Icc (0 : ℝ) 2,
      erfInt_real e = (Real.sqrt Real.pi / 2) * (1 - 2 * c) :=
    ⟨e_ext c, ⟨hnn, hspec.1.2⟩, hspec.2⟩
  unfold e_iso
  rw [dif_pos hex]
  exact erfInt_strictMono.injective ((Classical.choose_spec hex).2.trans hspec.2.symm)

theorem e_iso_spec {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    e_iso c ∈ Set.Icc (0 : ℝ) 2 ∧
    erfInt_real (e_iso c) = (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
  rw [e_iso_eq_e_ext hc0 hc1]
  have hc_lo : 3 / 1024 ≤ c := by unfold a1_iso at hc0; linarith
  have hspec := e_ext_spec hc_lo (by linarith)
  exact ⟨⟨e_ext_nonneg hc_lo hc1, hspec.1.2⟩, hspec.2⟩

theorem Bmem_erfcinv2c {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Bmem (erfcinv2c cB) (e_iso c) := by
  rw [e_iso_eq_e_ext hc0 hc1]
  exact Bmem_erfcinv2c_ext hc (by unfold a1_iso at hc0; linarith) hc1

/-! ## `Y_iso`, Knots `a₁ = 1/256, a₂ = 1/4`, and `S_iso` -/

noncomputable def Y_iso (c : ℝ) : ℝ :=
  Real.exp (-(e_iso c) ^ 2)

noncomputable def Y_iso_deriv (c : ℝ) : ℝ :=
  2 * Real.sqrt Real.pi * e_iso c

theorem Y_iso_pos (c : ℝ) : 0 < Y_iso c := by
  unfold Y_iso; positivity

theorem Y_iso_eq_Y_ext {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Y_iso c = Y_ext c := by
  unfold Y_iso Y_ext; rw [e_iso_eq_e_ext hc0 hc1]

theorem Y_iso_deriv_eq_Y_ext_deriv {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    Y_iso_deriv c = Y_ext_deriv c := by
  unfold Y_iso_deriv Y_ext_deriv; rw [e_iso_eq_e_ext hc0 hc1]

private theorem e_iso_half : e_iso (1 / 2) = 0 := by
  rw [e_iso_eq_e_ext (by unfold a1_iso; norm_num) le_rfl, e_ext_half]

private theorem Y_iso_half : Y_iso (1 / 2) = 1 := by
  unfold Y_iso; rw [e_iso_half]; norm_num

private theorem Y_iso_deriv_half : Y_iso_deriv (1 / 2) = 0 := by
  unfold Y_iso_deriv; rw [e_iso_half]; ring

theorem Y_iso_hasDerivAt {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    HasDerivWithinAt Y_iso (Y_iso_deriv c) (Set.Icc a1_iso (1 / 2)) c := by
  have hc_lo : 3 / 1024 < c := by unfold a1_iso at hc0; linarith
  have hc_hi : c < 1021 / 1024 := by linarith
  rw [Y_iso_deriv_eq_Y_ext_deriv hc0 hc1]
  exact (Y_ext_hasDerivAt hc_lo hc_hi).hasDerivWithinAt.congr
    (fun x hx => Y_iso_eq_Y_ext hx.1 hx.2) (Y_iso_eq_Y_ext hc0 hc1)

private theorem YValDerivLeft_eq_of_ne_half {cB eB : B}
    (hne : B.exactEq cB B.half = false) (he : erfcinv2c cB = eB) :
    YValDerivLeft cB = (expNeg32 (B.sq eB), B.mul (B.mul B.two B.fastSqrtPi) eB) := by
  subst he
  unfold YValDerivLeft
  generalize erfcinv2c cB = eB
  rw [hne, bsel_false]

private theorem YValDerivLeft_eq_of_half {cB : B}
    (heq : B.exactEq cB B.half = true) :
    YValDerivLeft cB = (B.one, B.zero) := by
  unfold YValDerivLeft
  generalize erfcinv2c cB = eB
  rw [heq, bsel_true]

theorem YValDerivLeft_sound {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : a1_iso ≤ c) (hc1 : c ≤ 1 / 2) :
    let (yB, ypB) := YValDerivLeft cB
    Bmem yB (Y_iso c) ∧ Bmem ypB (Y_iso_deriv c) := by
  cases heq : B.exactEq cB B.half
  · have he := Bmem_erfcinv2c hc hc0 hc1
    generalize he_def : erfcinv2c cB = eB at he
    rw [YValDerivLeft_eq_of_ne_half heq he_def]
    dsimp only []
    refine ⟨?_, ?_⟩
    · unfold Y_iso
      exact Bmem_expNeg32 (Bmem_sq he)
    · unfold Y_iso_deriv
      rw [B.fastSqrtPi_eq]
      exact Bmem_mul (Bmem_mul Bmem_two Bmem_sqrtPi) he
  · rw [YValDerivLeft_eq_of_half heq]
    dsimp only []
    have hc_eq : c = 1 / 2 := B.exactEq_sound heq hc Bmem_half
    rw [hc_eq, Y_iso_half, Y_iso_deriv_half]
    exact ⟨Bmem_one, Bmem_zero⟩

noncomputable def wY1_real : ℝ := Y_iso a1_iso - a1_iso * Y_iso_deriv a1_iso
noncomputable def wY2_real : ℝ := Y_iso a2_iso - a2_iso * Y_iso_deriv a2_iso
noncomputable def rho_iso_real : ℝ := wY2_real / (wY2_real - wY1_real)
noncomputable def kap0_iso_real : ℝ :=
  Y_iso_deriv a2_iso + rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv a2_iso)

theorem Bmem_cA1 : Bmem cA1 a1_iso := by
  simpa [cA1, a1_iso] using Bmem_ofRat 1 256

theorem Bmem_cA2 : Bmem cA2 a2_iso := by
  simpa [cA2, a2_iso] using Bmem_ofRat 1 4

theorem Bmem_cY1 : Bmem cY1 (Y_iso a1_iso) :=
  (YValDerivLeft_sound Bmem_cA1 le_rfl (by unfold a1_iso; norm_num)).1

theorem Bmem_cY1p : Bmem cY1p (Y_iso_deriv a1_iso) :=
  (YValDerivLeft_sound Bmem_cA1 le_rfl (by unfold a1_iso; norm_num)).2

theorem Bmem_cY2 : Bmem cY2 (Y_iso a2_iso) :=
  (YValDerivLeft_sound Bmem_cA2 (by unfold a1_iso a2_iso; norm_num)
    (by unfold a2_iso; norm_num)).1

theorem Bmem_cY2p : Bmem cY2p (Y_iso_deriv a2_iso) :=
  (YValDerivLeft_sound Bmem_cA2 (by unfold a1_iso a2_iso; norm_num)
    (by unfold a2_iso; norm_num)).2

private theorem Bmem_wY1 : Bmem wY1 wY1_real :=
  Bmem_sub Bmem_cY1 (Bmem_mul Bmem_cA1 Bmem_cY1p)

private theorem Bmem_wY2 : Bmem wY2 wY2_real :=
  Bmem_sub Bmem_cY2 (Bmem_mul Bmem_cA2 Bmem_cY2p)

theorem Bmem_rhoIso : Bmem rhoIso rho_iso_real :=
  Bmem_div Bmem_wY2 (Bmem_sub Bmem_wY2 Bmem_wY1)

theorem Bmem_kap0Iso : Bmem kap0Iso kap0_iso_real :=
  Bmem_add Bmem_cY2p (Bmem_mul Bmem_rhoIso (Bmem_sub Bmem_cY1p Bmem_cY2p))

theorem rho_iso_gt_one_aux : 1 < rho_iso_real := by
  have hlt : B.lt B.one fastRhoIso = true := by decide +kernel
  exact B.lt_sound hlt Bmem_one (fastRhoIso_eq.symm ▸ Bmem_rhoIso)

theorem kap0_iso_pos_aux : 0 < kap0_iso_real := by
  have hpos : B.pos fastKap0Iso = true := by decide +kernel
  exact B.pos_sound hpos (fastKap0Iso_eq.symm ▸ Bmem_kap0Iso)

private theorem wY2_sub_wY1_ne_zero : wY2_real - wY1_real ≠ 0 := by
  intro h0
  have hgt := rho_iso_gt_one_aux
  unfold rho_iso_real at hgt
  rw [h0, div_zero] at hgt
  linarith

/-- Left half `[0, 1/2]` of the universal `C^{1,1}` profile `S_iso`. -/
noncomputable def S_iso_left (c : ℝ) : ℝ :=
  if c ≤ a1_iso then
    kap0_iso_real * c
  else if c ≤ a2_iso then
    kap0_iso_real * c - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (c - a1_iso) - Y_iso c)
  else
    Y_iso c

/-- Universal symmetric `C^{1,1}` profile `S_iso : ℝ → ℝ` on `[0, 1]`. -/
noncomputable def S_iso (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then S_iso_left c else S_iso_left (1 - c)

/-- Continuous first derivative `S_iso'` on `[0, 1]`. -/
noncomputable def S_iso_deriv_left (c : ℝ) : ℝ :=
  if c ≤ a1_iso then
    kap0_iso_real
  else if c ≤ a2_iso then
    kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv c)
  else
    Y_iso_deriv c

noncomputable def S_iso_deriv (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then S_iso_deriv_left c else -S_iso_deriv_left (1 - c)

/-- Piecewise second derivative `S_iso''` on `(0, 1) \ {a₁, a₂, 1-a₂, 1-a₁}`. -/
noncomputable def S_iso_deriv2_left (c : ℝ) : ℝ :=
  if c < a1_iso then 0
  else if c < a2_iso then -(2 * Real.pi * rho_iso_real) / Y_iso c
  else -(2 * Real.pi) / Y_iso c

noncomputable def S_iso_deriv2 (c : ℝ) : ℝ :=
  if c ≤ 1 / 2 then S_iso_deriv2_left c else S_iso_deriv2_left (1 - c)

/-! ## Analytical Properties of `S_iso` (Lemma 4.1) & Evaluator Soundness -/

theorem S_iso_symm (c : ℝ) : S_iso (1 - c) = S_iso c := by
  unfold S_iso
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · rw [if_neg (by linarith : ¬ 1 - c ≤ 1 / 2), if_pos hlt.le, sub_sub_cancel]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [if_pos (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 / 2), if_pos le_rfl, h]
  · rw [if_pos (by linarith : 1 - c ≤ 1 / 2), if_neg (by linarith : ¬ c ≤ 1 / 2)]

theorem S_iso_deriv2_symm (c : ℝ) : S_iso_deriv2 (1 - c) = S_iso_deriv2 c := by
  unfold S_iso_deriv2
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · rw [if_neg (by linarith : ¬ 1 - c ≤ 1 / 2), if_pos hlt.le, sub_sub_cancel]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [if_pos (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 / 2), if_pos le_rfl, h]
  · rw [if_pos (by linarith : 1 - c ≤ 1 / 2), if_neg (by linarith : ¬ c ≤ 1 / 2)]

theorem S_iso_deriv_symm (c : ℝ) : S_iso_deriv (1 - c) = -S_iso_deriv c := by
  unfold S_iso_deriv
  rcases lt_trichotomy c (1 / 2) with hlt | rfl | hgt
  · rw [if_neg (by linarith : ¬ 1 - c ≤ 1 / 2), if_pos hlt.le, sub_sub_cancel]
  · have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [if_pos (by linarith : (1 : ℝ) - 1 / 2 ≤ 1 / 2), if_pos le_rfl, h]
    unfold S_iso_deriv_left
    rw [if_neg (by unfold a1_iso; norm_num), if_neg (by unfold a2_iso; norm_num), Y_iso_deriv_half, neg_zero]
  · rw [if_pos (by linarith : 1 - c ≤ 1 / 2), if_neg (by linarith : ¬ c ≤ 1 / 2), neg_neg]

theorem S_iso_zero : S_iso 0 = 0 := by
  unfold S_iso S_iso_left
  rw [if_pos (by norm_num), if_pos (by unfold a1_iso; norm_num), mul_zero]

theorem S_iso_one : S_iso 1 = 0 := by
  rw [← sub_self 1, ← zero_add (1 - 1)]; simpa using (S_iso_symm 0).trans S_iso_zero

theorem S_iso_half : S_iso (1 / 2) = 1 := by
  unfold S_iso S_iso_left
  rw [if_pos le_rfl, if_neg (by unfold a1_iso; norm_num), if_neg (by unfold a2_iso; norm_num)]
  exact Y_iso_half

theorem S_iso_linear_collar {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ a1_iso) :
    S_iso c = kap0_iso_real * c := by
  let _ := hc0
  unfold S_iso S_iso_left
  have hhalf : c ≤ 1 / 2 := hc1.trans (by unfold a1_iso; norm_num)
  rw [if_pos hhalf, if_pos hc1]

private noncomputable def sPiece2 (c : ℝ) : ℝ :=
  kap0_iso_real * c - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (c - a1_iso) - Y_ext c)

private noncomputable def sPiece2Deriv (c : ℝ) : ℝ :=
  kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_ext_deriv c)

private theorem knot_a2_val : sPiece2 a2_iso = Y_ext a2_iso := by
  have hY : Y_ext a2_iso = Y_iso a2_iso :=
    (Y_iso_eq_Y_ext (by unfold a1_iso a2_iso; norm_num) (by unfold a2_iso; norm_num)).symm
  rw [hY]
  unfold sPiece2
  rw [hY]
  have hmul : rho_iso_real * (wY2_real - wY1_real) = wY2_real :=
    div_mul_cancel₀ wY2_real wY2_sub_wY1_ne_zero
  calc kap0_iso_real * a2_iso -
        rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (a2_iso - a1_iso) - Y_iso a2_iso)
      = a2_iso * Y_iso_deriv a2_iso + rho_iso_real * (wY2_real - wY1_real) := by
          unfold kap0_iso_real wY1_real wY2_real; ring
    _ = a2_iso * Y_iso_deriv a2_iso + wY2_real := by rw [hmul]
    _ = Y_iso a2_iso := by unfold wY2_real; ring

private theorem knot_a2_deriv : sPiece2Deriv a2_iso = Y_ext_deriv a2_iso := by
  have hYp : Y_ext_deriv a2_iso = Y_iso_deriv a2_iso :=
    (Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso a2_iso; norm_num) (by unfold a2_iso; norm_num)).symm
  unfold sPiece2Deriv kap0_iso_real
  rw [hYp]
  ring

private theorem S_iso_eq_sPiece2 {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ a2_iso) :
    S_iso c = sPiece2 c := by
  have hhalf : c ≤ 1 / 2 := hc1.trans (by unfold a2_iso; norm_num)
  unfold S_iso S_iso_left sPiece2
  rw [if_pos hhalf]
  rcases hc0.eq_or_lt with rfl | hlt
  · rw [if_pos le_rfl, ← Y_iso_eq_Y_ext le_rfl hhalf]; ring
  · rw [if_neg (not_le.mpr hlt), if_pos hc1, Y_iso_eq_Y_ext hc0 hhalf]

private theorem S_iso_deriv_eq_sPiece2Deriv {c : ℝ} (hc0 : a1_iso ≤ c) (hc1 : c ≤ a2_iso) :
    S_iso_deriv c = sPiece2Deriv c := by
  have hhalf : c ≤ 1 / 2 := hc1.trans (by unfold a2_iso; norm_num)
  unfold S_iso_deriv S_iso_deriv_left sPiece2Deriv
  rw [if_pos hhalf]
  rcases hc0.eq_or_lt with rfl | hlt
  · rw [if_pos le_rfl, ← Y_iso_deriv_eq_Y_ext_deriv le_rfl hhalf]; ring
  · rw [if_neg (not_le.mpr hlt), if_pos hc1, Y_iso_deriv_eq_Y_ext_deriv hc0 hhalf]

private theorem Y_ext_symm {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    Y_ext (1 - c) = Y_ext c := by
  unfold Y_ext
  rw [e_ext_symm hc0 hc1, neg_sq]

private theorem Y_ext_deriv_symm {c : ℝ} (hc0 : 3 / 1024 ≤ c) (hc1 : c ≤ 1021 / 1024) :
    Y_ext_deriv (1 - c) = -Y_ext_deriv c := by
  unfold Y_ext_deriv
  rw [e_ext_symm hc0 hc1]
  ring

theorem S_iso_eq_Y_ext_mid {c : ℝ} (hc0 : a2_iso ≤ c) (hc1 : c ≤ 3 / 4) :
    S_iso c = Y_ext c := by
  have hknot2 : kap0_iso_real * a2_iso -
      rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (a2_iso - a1_iso) - Y_iso a2_iso) =
      Y_ext a2_iso := by
    have hY := Y_iso_eq_Y_ext (c := a2_iso) (by unfold a1_iso a2_iso; norm_num) (by unfold a2_iso; norm_num)
    exact (congrArg (fun y => kap0_iso_real * a2_iso -
      rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (a2_iso - a1_iso) - y)) hY).trans knot_a2_val
  unfold S_iso S_iso_left
  by_cases hhalf : c ≤ 1 / 2
  · rw [if_pos hhalf]
    rcases hc0.eq_or_lt with rfl | hlt
    · rw [if_neg (by unfold a1_iso a2_iso; norm_num), if_pos le_rfl]
      exact hknot2
    · rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_le.mpr hlt),
        Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) hhalf]
  · rw [if_neg hhalf]
    have h1mc_hi : 1 - c < 1 / 2 := by linarith
    have h1mc_lo : a2_iso ≤ 1 - c := by unfold a2_iso; linarith
    have hYsym : Y_ext (1 - c) = Y_ext c :=
      Y_ext_symm (by unfold a2_iso at hc0; linarith) (by linarith)
    rw [← hYsym]
    rcases h1mc_lo.eq_or_lt with heq | hlt
    · rw [← heq, if_neg (by unfold a1_iso a2_iso; norm_num), if_pos le_rfl]
      exact hknot2
    · rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_le.mpr hlt),
        Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) h1mc_hi.le]

theorem S_iso_deriv_eq_Y_ext_deriv_mid {c : ℝ} (hc0 : a2_iso ≤ c) (hc1 : c ≤ 3 / 4) :
    S_iso_deriv c = Y_ext_deriv c := by
  have hknot2 : kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv a2_iso) =
      Y_ext_deriv a2_iso := by
    have hYp := Y_iso_deriv_eq_Y_ext_deriv (c := a2_iso) (by unfold a1_iso a2_iso; norm_num) (by unfold a2_iso; norm_num)
    exact (congrArg (fun y => kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - y)) hYp).trans knot_a2_deriv
  unfold S_iso_deriv S_iso_deriv_left
  by_cases hhalf : c ≤ 1 / 2
  · rw [if_pos hhalf]
    rcases hc0.eq_or_lt with rfl | hlt
    · rw [if_neg (by unfold a1_iso a2_iso; norm_num), if_pos le_rfl]
      exact hknot2
    · rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_le.mpr hlt),
        Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso a2_iso at *; linarith) hhalf]
  · rw [if_neg hhalf]
    have h1mc_hi : 1 - c < 1 / 2 := by linarith
    have h1mc_lo : a2_iso ≤ 1 - c := by unfold a2_iso; linarith
    have hYsym : Y_ext_deriv (1 - c) = -Y_ext_deriv c :=
      Y_ext_deriv_symm (by unfold a2_iso at hc0; linarith) (by linarith)
    have hneg : Y_ext_deriv c = -Y_ext_deriv (1 - c) := by linarith
    rw [hneg]; congr 1
    rcases h1mc_lo.eq_or_lt with heq | hlt
    · rw [← heq, if_neg (by unfold a1_iso a2_iso; norm_num), if_pos le_rfl]
      exact hknot2
    · rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_le.mpr hlt),
        Y_iso_deriv_eq_Y_ext_deriv (by unfold a1_iso a2_iso at *; linarith) h1mc_hi.le]

private theorem sPiece2_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt sPiece2 (sPiece2Deriv c) c := by
  unfold sPiece2 sPiece2Deriv
  have h1 : HasDerivAt (fun x => kap0_iso_real * x) (kap0_iso_real * 1) c :=
    (hasDerivAt_id c).const_mul kap0_iso_real
  have h2 : HasDerivAt (fun x => Y_iso a1_iso + Y_iso_deriv a1_iso * (x - a1_iso) - Y_ext x)
      (0 + Y_iso_deriv a1_iso * 1 - Y_ext_deriv c) c :=
    ((hasDerivAt_const c (Y_iso a1_iso)).add
      (((hasDerivAt_id c).sub_const a1_iso).const_mul (Y_iso_deriv a1_iso))).sub
      (Y_ext_hasDerivAt hc0 hc1)
  exact (h1.sub (h2.const_mul rho_iso_real)).congr_deriv (by ring)

private theorem hasDerivAt_glue_at {f g1 g2 : ℝ → ℝ} {p d : ℝ} {s1 s2 : Set ℝ}
    (hs1 : s1 ∈ nhds p) (hs2 : s2 ∈ nhds p)
    (hg1 : HasDerivAt g1 d p) (hg2 : HasDerivAt g2 d p)
    (heq1 : ∀ x ∈ s1, x ≤ p → f x = g1 x)
    (heq2 : ∀ x ∈ s2, p ≤ x → f x = g2 x) :
    HasDerivAt f d p := by
  have hw1 : HasDerivWithinAt f d (Set.Iic p) p := by
    have h := hg1.hasDerivWithinAt (s := Set.Iic p)
    rw [← hasDerivWithinAt_inter hs1] at h ⊢
    exact h.congr (fun x hx => heq1 x hx.2 hx.1) (heq1 p (mem_of_mem_nhds hs1) le_rfl)
  have hw2 : HasDerivWithinAt f d (Set.Ici p) p := by
    have h := hg2.hasDerivWithinAt (s := Set.Ici p)
    rw [← hasDerivWithinAt_inter hs2] at h ⊢
    exact h.congr (fun x hx => heq2 x hx.2 hx.1) (heq2 p (mem_of_mem_nhds hs2) le_rfl)
  exact (hw1.union hw2).hasDerivAt (Filter.univ_mem' (fun x => le_total x p))

private theorem S_iso_hasDerivAt_lt_3_4 {c : ℝ} (hc0 : 0 < c) (hc1 : c < 3 / 4) :
    HasDerivAt S_iso (S_iso_deriv c) c := by
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hd : S_iso_deriv c = kap0_iso_real := by
      unfold S_iso_deriv S_iso_deriv_left
      rw [if_pos (by unfold a1_iso at hlt1; linarith), if_pos hlt1.le]
    rw [hd]
    have hlin : HasDerivAt (fun x => kap0_iso_real * x) kap0_iso_real c :=
      ((hasDerivAt_id c).const_mul kap0_iso_real).congr_deriv (by ring)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hc0 hlt1] with x hx
    exact S_iso_linear_collar hx.1.le hx.2.le
  · have hd : S_iso_deriv a1_iso = kap0_iso_real := by
      unfold S_iso_deriv S_iso_deriv_left
      rw [if_pos (by unfold a1_iso; norm_num), if_pos le_rfl]
    rw [hd]
    have hd2 : sPiece2Deriv a1_iso = kap0_iso_real := by
      unfold sPiece2Deriv
      rw [← Y_iso_deriv_eq_Y_ext_deriv le_rfl (by unfold a1_iso; norm_num)]; ring
    exact hasDerivAt_glue_at
      (Ioo_mem_nhds (by unfold a1_iso; norm_num : (0 : ℝ) < a1_iso)
        (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (Ioo_mem_nhds (by unfold a1_iso; norm_num : (3 / 1024 : ℝ) < a1_iso)
        (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (((hasDerivAt_id a1_iso).const_mul kap0_iso_real).congr_deriv (by ring))
      ((sPiece2_hasDerivAt (by unfold a1_iso; norm_num) (by unfold a1_iso; norm_num)).congr_deriv hd2)
      (fun x hx hle => S_iso_linear_collar hx.1.le hle)
      (fun x hx hge => S_iso_eq_sPiece2 hge hx.2.le)
  · rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
    · rw [S_iso_deriv_eq_sPiece2Deriv hgt1.le hlt2.le]
      refine (sPiece2_hasDerivAt (by unfold a1_iso at hgt1; linarith)
        (by unfold a2_iso at hlt2; linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact S_iso_eq_sPiece2 hx.1.le hx.2.le
    · rw [S_iso_deriv_eq_Y_ext_deriv_mid le_rfl (by unfold a2_iso; norm_num)]
      exact hasDerivAt_glue_at
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        ((sPiece2_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num)).congr_deriv knot_a2_deriv)
        (Y_ext_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num))
        (fun x hx hle => S_iso_eq_sPiece2 hx.1.le hle)
        (fun x hx hge => S_iso_eq_Y_ext_mid hge hx.2.le)
    · rw [S_iso_deriv_eq_Y_ext_deriv_mid hgt2.le hc1.le]
      refine (Y_ext_hasDerivAt (by unfold a2_iso at hgt2; linarith) (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt2 hc1] with x hx
      exact S_iso_eq_Y_ext_mid hx.1.le hx.2.le

theorem S_iso_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    HasDerivAt S_iso (S_iso_deriv c) c := by
  by_cases hc34 : c < 3 / 4
  · exact S_iso_hasDerivAt_lt_3_4 hc0 hc34
  · have h1mc0 : 0 < 1 - c := by linarith
    have h1mc34 : 1 - c < 3 / 4 := by linarith
    have hcomp := (S_iso_hasDerivAt_lt_3_4 h1mc0 h1mc34).comp c
      (((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring : (0 : ℝ) - 1 = -1))
    have hfn : (S_iso ∘ fun x => 1 - x) = S_iso := by
      ext x; exact S_iso_symm x
    rw [hfn, S_iso_deriv_symm c] at hcomp
    exact hcomp.congr_deriv (by ring)

theorem S_iso_continuousOn : ContinuousOn S_iso (Set.Icc 0 1) := by
  intro c hc
  rcases hc.1.eq_or_lt with rfl | hc0
  · have hlin : ContinuousWithinAt (fun x => kap0_iso_real * x) (Set.Icc 0 1) 0 :=
      (continuous_const.mul continuous_id).continuousWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by rw [S_iso_zero, mul_zero])
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (by unfold a1_iso; norm_num : (0 : ℝ) < a1_iso)] with x hx hxIcc
    exact S_iso_linear_collar hxIcc.1 (le_of_lt hx)
  · rcases hc.2.eq_or_lt with rfl | hc1
    · have hlin : ContinuousWithinAt (fun x => kap0_iso_real * (1 - x)) (Set.Icc 0 1) 1 :=
        (continuous_const.mul (continuous_const.sub continuous_id)).continuousWithinAt
      refine hlin.congr_of_eventuallyEq ?_ (by rw [S_iso_one]; ring)
      rw [eventuallyEq_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds (by unfold a1_iso; norm_num : (1 : ℝ) - a1_iso < 1)] with x hx hxIcc
      have hx_gt : 1 - a1_iso < x := hx
      have hsym := (S_iso_symm x).symm
      exact hsym.trans (S_iso_linear_collar (by linarith [hxIcc.2]) (by linarith))
    · exact (S_iso_hasDerivAt hc0 hc1).continuousAt.continuousWithinAt

private theorem continuousAt_glue_at {f g1 g2 : ℝ → ℝ} {p : ℝ} {s1 s2 : Set ℝ}
    (hs1 : s1 ∈ nhds p) (hs2 : s2 ∈ nhds p)
    (hg1 : ContinuousAt g1 p) (hg2 : ContinuousAt g2 p)
    (heq1 : ∀ x ∈ s1, x ≤ p → f x = g1 x)
    (heq2 : ∀ x ∈ s2, p ≤ x → f x = g2 x) :
    ContinuousAt f p := by
  rw [Metric.continuousAt_iff] at hg1 hg2 ⊢
  obtain ⟨r1, hr1_pos, hr1⟩ := Metric.mem_nhds_iff.mp hs1
  obtain ⟨r2, hr2_pos, hr2⟩ := Metric.mem_nhds_iff.mp hs2
  intro ε hε
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := hg1 ε hε
  obtain ⟨δ2, hδ2_pos, hδ2⟩ := hg2 ε hε
  refine ⟨min (min r1 r2) (min δ1 δ2),
    lt_min (lt_min hr1_pos hr2_pos) (lt_min hδ1_pos hδ2_pos), ?_⟩
  intro x hx
  have hfp1 : f p = g1 p := heq1 p (mem_of_mem_nhds hs1) le_rfl
  have hfp2 : f p = g2 p := heq2 p (mem_of_mem_nhds hs2) le_rfl
  rcases le_total x p with hle | hge
  · have hx1 : x ∈ s1 := hr1 (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _)))
    rw [heq1 x hx1 hle, hfp1]
    exact hδ1 (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _)))
  · have hx2 : x ∈ s2 := hr2 (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _)))
    rw [heq2 x hx2 hge, hfp2]
    exact hδ2 (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _)))

private theorem sPiece2Deriv_hasDerivAt {c : ℝ} (hc0 : 3 / 1024 < c) (hc1 : c < 1021 / 1024) :
    HasDerivAt sPiece2Deriv (-(2 * Real.pi * rho_iso_real) / Y_ext c) c := by
  unfold sPiece2Deriv
  have h1 := ((hasDerivAt_const c (Y_iso_deriv a1_iso)).sub (Y_ext_deriv_hasDerivAt hc0 hc1)).const_mul rho_iso_real
  exact ((hasDerivAt_const c kap0_iso_real).sub h1).congr_deriv (by ring)

private theorem S_iso_deriv_continuousAt_lt_3_4 {c : ℝ} (hc1 : c < 3 / 4) :
    ContinuousAt S_iso_deriv c := by
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hc_const : ContinuousAt (fun _ : ℝ => kap0_iso_real) c := continuousAt_const
    refine hc_const.congr ?_
    filter_upwards [Iio_mem_nhds hlt1] with x hx
    have hx_lt : x < a1_iso := hx
    unfold S_iso_deriv S_iso_deriv_left
    rw [if_pos (hx_lt.le.trans (by unfold a1_iso; norm_num)), if_pos hx_lt.le]
  · exact continuousAt_glue_at
      (Iio_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (Ioo_mem_nhds (by unfold a1_iso; norm_num : (3 / 1024 : ℝ) < a1_iso)
        (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso))
      (continuousAt_const (y := kap0_iso_real))
      (sPiece2Deriv_hasDerivAt (by unfold a1_iso; norm_num) (by unfold a1_iso; norm_num)).continuousAt
      (fun x _ hle => by
        unfold S_iso_deriv S_iso_deriv_left
        rw [if_pos (hle.trans (by unfold a1_iso; norm_num)), if_pos hle])
      (fun x hx hge => S_iso_deriv_eq_sPiece2Deriv hge hx.2.le)
  · rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
    · refine (sPiece2Deriv_hasDerivAt (by unfold a1_iso at hgt1; linarith)
        (by unfold a2_iso at hlt2; linarith)).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact (S_iso_deriv_eq_sPiece2Deriv hx.1.le hx.2.le).symm
    · exact continuousAt_glue_at
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        (Ioo_mem_nhds (by unfold a1_iso a2_iso; norm_num : a1_iso < a2_iso)
          (by unfold a2_iso; norm_num : a2_iso < 3 / 4))
        (sPiece2Deriv_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num)).continuousAt
        (Y_ext_deriv_hasDerivAt (by unfold a2_iso; norm_num) (by unfold a2_iso; norm_num)).continuousAt
        (fun x hx hle => S_iso_deriv_eq_sPiece2Deriv hx.1.le hle)
        (fun x hx hge => S_iso_deriv_eq_Y_ext_deriv_mid hge hx.2.le)
    · refine (Y_ext_deriv_hasDerivAt (by unfold a2_iso at hgt2; linarith)
        (by linarith)).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hgt2 hc1] with x hx
      exact (S_iso_deriv_eq_Y_ext_deriv_mid hx.1.le hx.2.le).symm

theorem S_iso_deriv_continuous : Continuous S_iso_deriv := by
  rw [continuous_iff_continuousAt]
  intro c
  by_cases hc34 : c < 3 / 4
  · exact S_iso_deriv_continuousAt_lt_3_4 hc34
  · have h1mc : 1 - c < 3 / 4 := by linarith
    have hcomp : ContinuousAt (fun x => -S_iso_deriv (1 - x)) c :=
      ((S_iso_deriv_continuousAt_lt_3_4 h1mc).comp (continuous_const.sub continuous_id).continuousAt).neg
    have hfn : (fun x => -S_iso_deriv (1 - x)) = S_iso_deriv := by
      ext x; rw [S_iso_deriv_symm, neg_neg]
    rwa [hfn] at hcomp

theorem S_iso_deriv_continuousOn : ContinuousOn S_iso_deriv (Set.Icc 0 1) :=
  S_iso_deriv_continuous.continuousOn

private theorem S_iso_deriv_hasDerivAt_lt_3_4 {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 3 / 4) (hne1 : c ≠ a1_iso) (hne2 : c ≠ a2_iso) :
    HasDerivAt S_iso_deriv (S_iso_deriv2 c) c := by
  rcases lt_trichotomy c a1_iso with hlt1 | rfl | hgt1
  · have hd2 : S_iso_deriv2 c = 0 := by
      unfold S_iso_deriv2 S_iso_deriv2_left
      rw [if_pos (by unfold a1_iso at hlt1; linarith), if_pos hlt1]
    rw [hd2]
    refine (hasDerivAt_const c kap0_iso_real).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hc0 hlt1] with x hx
    unfold S_iso_deriv S_iso_deriv_left
    rw [if_pos (by unfold a1_iso at hx; linarith [hx.2]), if_pos hx.2.le]
  · exact absurd rfl hne1
  · rcases lt_trichotomy c a2_iso with hlt2 | rfl | hgt2
    · have hd2 : S_iso_deriv2 c = -(2 * Real.pi * rho_iso_real) / Y_ext c := by
        unfold S_iso_deriv2 S_iso_deriv2_left
        have hhalf : c ≤ 1 / 2 := by unfold a2_iso at hlt2; linarith
        rw [if_pos hhalf, if_neg (not_lt.mpr hgt1.le), if_pos hlt2, Y_iso_eq_Y_ext hgt1.le hhalf]
      rw [hd2]
      refine (sPiece2Deriv_hasDerivAt (by unfold a1_iso at hgt1; linarith)
        (by unfold a2_iso at hlt2; linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt1 hlt2] with x hx
      exact S_iso_deriv_eq_sPiece2Deriv hx.1.le hx.2.le
    · exact absurd rfl hne2
    · have hd2 : S_iso_deriv2 c = -(2 * Real.pi) / Y_ext c := by
        unfold S_iso_deriv2 S_iso_deriv2_left
        by_cases hhalf : c ≤ 1 / 2
        · rw [if_pos hhalf, if_neg (by unfold a1_iso a2_iso at *; linarith),
            if_neg (not_lt.mpr hgt2.le), Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) hhalf]
        · rw [if_neg hhalf]
          have h1mc_gt2 : a2_iso < 1 - c := by unfold a2_iso; linarith
          have h1mc_half : 1 - c ≤ 1 / 2 := by linarith
          rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_lt.mpr h1mc_gt2.le),
            Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) h1mc_half,
            Y_ext_symm (by unfold a2_iso at hgt2; linarith) (by linarith)]
      rw [hd2]
      refine (Y_ext_deriv_hasDerivAt (by unfold a2_iso at hgt2; linarith)
        (by linarith)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hgt2 hc1] with x hx
      exact S_iso_deriv_eq_Y_ext_deriv_mid hx.1.le hx.2.le

theorem S_iso_deriv_antitoneOn : AntitoneOn S_iso_deriv (Set.Icc 0 1) := by
  let K : Finset ℝ := {a1_iso, a2_iso, 1 - a2_iso, 1 - a1_iso}
  have hmono : MonotoneOn (-S_iso_deriv) (Set.Icc 0 1) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset K S_iso_deriv_continuousOn.neg ?_
    intro c hc hcK
    simp only [K, Finset.mem_insert, Finset.mem_singleton, not_or] at hcK
    obtain ⟨hne1, hne2, hne3, hne4⟩ := hcK
    have hd : HasDerivAt S_iso_deriv (S_iso_deriv2 c) c := by
      by_cases hc34 : c < 3 / 4
      · exact S_iso_deriv_hasDerivAt_lt_3_4 hc.1 hc34 hne1 hne2
      · have h1mc0 : 0 < 1 - c := by linarith [hc.2]
        have h1mc34 : 1 - c < 3 / 4 := by linarith
        have h1ne1 : 1 - c ≠ a1_iso := fun h => hne4 (by linarith)
        have h1ne2 : 1 - c ≠ a2_iso := fun h => hne3 (by linarith)
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
          ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
        have hcomp := (S_iso_deriv_hasDerivAt_lt_3_4 h1mc0 h1mc34 h1ne1 h1ne2).comp c hsub
        have hfn : (S_iso_deriv ∘ fun x => 1 - x) = -S_iso_deriv := by
          ext x; exact S_iso_deriv_symm x
        rw [hfn, S_iso_deriv2_symm c] at hcomp
        simpa using hcomp.neg
    refine ⟨-S_iso_deriv2 c, hd.neg, ?_⟩
    have hle0 : ∀ w : ℝ, S_iso_deriv2_left w ≤ 0 := by
      intro w
      unfold S_iso_deriv2_left
      split_ifs
      · exact le_rfl
      · have hrho : 0 < rho_iso_real := lt_trans zero_lt_one rho_iso_gt_one_aux
        have hpos : 0 < (2 * Real.pi * rho_iso_real) / Y_iso w := div_pos (by positivity) (Y_iso_pos w)
        rw [neg_div]; linarith
      · have hpos : 0 < (2 * Real.pi) / Y_iso w := div_pos (by positivity) (Y_iso_pos w)
        rw [neg_div]; linarith
    unfold S_iso_deriv2
    split_ifs <;> linarith [hle0 c, hle0 (1 - c)]
  intro x hx y hy hxy
  have h := hmono hx hy hxy
  simp only [Pi.neg_apply] at h
  linarith

theorem S_iso_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) S_iso := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) S_iso_continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun c hc => (S_iso_hasDerivAt hc.1 hc.2).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy hxy
    rw [(S_iso_hasDerivAt hx.1 hx.2).deriv, (S_iso_hasDerivAt hy.1 hy.2).deriv]
    exact S_iso_deriv_antitoneOn ⟨hx.1.le, hx.2.le⟩ ⟨hy.1.le, hy.2.le⟩ hxy

theorem S_iso_strictMonoOn_left : StrictMonoOn S_iso (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (S_iso_continuousOn.mono (Set.Icc_subset_Icc_right (by norm_num))) ?_
  rw [interior_Icc]
  intro c hc
  rw [(S_iso_hasDerivAt hc.1 (by linarith [hc.2])).deriv]
  have hpos_mid : ∀ x : ℝ, a2_iso ≤ x → x < 1 / 2 → 0 < S_iso_deriv x := by
    intro x hx0 hx1
    rw [S_iso_deriv_eq_Y_ext_deriv_mid hx0 (by linarith)]
    unfold Y_ext_deriv
    have he_pos : 0 < e_ext x := by
      rw [← e_ext_half]
      exact e_ext_strictAntiOn ⟨by unfold a2_iso at hx0; linarith, by linarith⟩
        ⟨by norm_num, by norm_num⟩ hx1
    positivity
  by_cases hc2 : a2_iso ≤ c
  · exact hpos_mid c hc2 hc.2
  · exact lt_of_lt_of_le (hpos_mid a2_iso le_rfl (by unfold a2_iso; norm_num))
      (S_iso_deriv_antitoneOn ⟨hc.1.le, by linarith [hc.2]⟩
        ⟨by unfold a2_iso; norm_num, by unfold a2_iso; norm_num⟩ (le_of_not_ge hc2))

theorem S_iso_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : 0 ≤ S_iso c := by
  by_cases hhalf : c ≤ 1 / 2
  · rw [← S_iso_zero]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hc0, hhalf⟩ hc0
  · rw [← S_iso_symm c, ← S_iso_zero]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨le_rfl, by norm_num⟩
      ⟨by linarith, by linarith⟩ (by linarith)

theorem S_iso_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) : 0 < S_iso c := by
  by_cases hhalf : c ≤ 1 / 2
  · rw [← S_iso_zero]
    exact S_iso_strictMonoOn_left ⟨le_rfl, by norm_num⟩ ⟨hc0.le, hhalf⟩ hc0
  · rw [← S_iso_symm c, ← S_iso_zero]
    exact S_iso_strictMonoOn_left ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem S_iso_le_one {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : S_iso c ≤ 1 := by
  rw [← S_iso_half]
  by_cases hhalf : c ≤ 1 / 2
  · exact S_iso_strictMonoOn_left.monotoneOn ⟨hc0, hhalf⟩ ⟨by norm_num, le_rfl⟩ hhalf
  · rw [← S_iso_symm c]
    exact S_iso_strictMonoOn_left.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by norm_num, le_rfl⟩ (by linarith)

theorem S_iso_antitoneOn_right : AntitoneOn S_iso (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  rw [← S_iso_symm x, ← S_iso_symm y]
  exact S_iso_strictMonoOn_left.monotoneOn
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

theorem S_iso_sub_le_kap0_mul {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    S_iso b - S_iso a ≤ kap0_iso_real * (b - a) := by
  let g : ℝ → ℝ := fun x => kap0_iso_real * x - S_iso x
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuousOn_const.mul continuousOn_id).sub
      (S_iso_continuousOn.mono (Set.Icc_subset_Icc ha0 hb1))
  have hd0 : S_iso_deriv 0 = kap0_iso_real := by
    unfold S_iso_deriv S_iso_deriv_left
    rw [if_pos (by norm_num), if_pos (by unfold a1_iso; norm_num)]
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab hg_cont (fun x hx _ => by
    refine ⟨kap0_iso_real - S_iso_deriv x, ?_, ?_⟩
    · exact (((hasDerivAt_id x).const_mul kap0_iso_real).congr_deriv (by ring)).sub
        (S_iso_hasDerivAt (lt_of_le_of_lt ha0 hx.1) (lt_of_lt_of_le hx.2 hb1))
    · rw [← hd0]
      exact sub_nonneg.mpr (S_iso_deriv_antitoneOn ⟨le_rfl, by norm_num⟩
        ⟨(lt_of_le_of_lt ha0 hx.1).le, (lt_of_lt_of_le hx.2 hb1).le⟩
        (lt_of_le_of_lt ha0 hx.1).le))
  dsimp only [g] at hle
  linarith

theorem S_iso_le_kap0_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    S_iso c ≤ kap0_iso_real * c := by
  have h := S_iso_sub_le_kap0_mul le_rfl hc0 hc1
  rw [S_iso_zero] at h
  linarith

/-! ## Evaluator Soundness: `SValDerivPt_sound` & `SD2Encl_sound` -/

private theorem cA1_exact : cA1.ok = true ∧ cA1.R = 0 ∧ cA1.mid = a1_iso := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_cA1 (by decide +kernel))).symm

private theorem cA2_exact : cA2.ok = true ∧ cA2.R = 0 ∧ cA2.mid = a2_iso := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_cA2 (by decide +kernel))).symm

private theorem half_exact_R : B.half.ok = true ∧ B.half.R = 0 ∧ B.half.mid = 1 / 2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (eq_mid_of_Bin_rad_zero (by decide +kernel) (Bmem_half (by decide +kernel))).symm

private def sResLeft (p : B) (yp : B × B) : B × B :=
  bsel (B.exactEq p B.zero) (B.zero, fastKap0Iso)
    (bsel (B.exactEq p B.half) (B.one, B.zero)
      (bsel (B.le p cA1) (B.mul fastKap0Iso p, fastKap0Iso)
        (bsel (B.le cA2 p) yp
          (B.sub (B.mul fastKap0Iso p)
             (B.mul fastRhoIso (B.sub (B.add fastCY1 (B.mul fastCY1p (B.sub p cA1))) yp.1)),
           B.sub fastKap0Iso (B.mul fastRhoIso (B.sub fastCY1p yp.2))))))

private theorem Bmem_fastKap0Iso : Bmem fastKap0Iso kap0_iso_real :=
  fastKap0Iso_eq.symm ▸ Bmem_kap0Iso

private theorem Bmem_fastRhoIso : Bmem fastRhoIso rho_iso_real :=
  fastRhoIso_eq.symm ▸ Bmem_rhoIso

private theorem Bmem_fastCY1 : Bmem fastCY1 (Y_iso a1_iso) :=
  fastCY1_eq.symm ▸ Bmem_cY1

private theorem Bmem_fastCY1p : Bmem fastCY1p (Y_iso_deriv a1_iso) :=
  fastCY1p_eq.symm ▸ Bmem_cY1p

private theorem Bmem_fastPi : Bmem B.fastPi Real.pi :=
  B.fastPi_eq.symm ▸ Bmem_pi

private theorem sResLeft_sound {p : B} {w : ℝ}
    (hp_ok : p.ok = true) (hp_R : p.R = 0) (hp : Bmem p w) (hw0 : 0 ≤ w) (hw1 : w ≤ 1 / 2) :
    let res := sResLeft p (YValDerivLeft p)
    Bmem res.1 (S_iso_left w) ∧ Bmem res.2 (S_iso_deriv_left w) := by
  have _ := hw0
  generalize hyp_def : YValDerivLeft p = yp
  unfold sResLeft
  cases heq0 : B.exactEq p B.zero
  · rw [bsel_false]
    cases heqH : B.exactEq p B.half
    · rw [bsel_false]
      cases hle1 : B.le p cA1
      · rw [bsel_false]
        have hw_gt1 : a1_iso < w :=
          le_false_of_rad_zero hp_ok cA1_exact.1 hp_R cA1_exact.2.1 hp Bmem_cA1 hle1
        have hyp_sound := YValDerivLeft_sound hp hw_gt1.le hw1
        rw [hyp_def] at hyp_sound
        cases hle2 : B.le cA2 p
        · rw [bsel_false]
          have hw_lt2 : w < a2_iso :=
            le_false_of_rad_zero cA2_exact.1 hp_ok cA2_exact.2.1 hp_R Bmem_cA2 hp hle2
          have hsv : S_iso_left w =
              kap0_iso_real * w - rho_iso_real * (Y_iso a1_iso + Y_iso_deriv a1_iso * (w - a1_iso) - Y_iso w) := by
            unfold S_iso_left; rw [if_neg (not_le.mpr hw_gt1), if_pos hw_lt2.le]
          have hsd : S_iso_deriv_left w =
              kap0_iso_real - rho_iso_real * (Y_iso_deriv a1_iso - Y_iso_deriv w) := by
            unfold S_iso_deriv_left; rw [if_neg (not_le.mpr hw_gt1), if_pos hw_lt2.le]
          rw [hsv, hsd]
          exact ⟨Bmem_sub (Bmem_mul Bmem_fastKap0Iso hp)
              (Bmem_mul Bmem_fastRhoIso
                (Bmem_sub (Bmem_add Bmem_fastCY1 (Bmem_mul Bmem_fastCY1p (Bmem_sub hp Bmem_cA1))) hyp_sound.1)),
            Bmem_sub Bmem_fastKap0Iso (Bmem_mul Bmem_fastRhoIso (Bmem_sub Bmem_fastCY1p hyp_sound.2))⟩
        · rw [bsel_true]
          have hw_ge2 : a2_iso ≤ w := B.le_sound hle2 Bmem_cA2 hp
          have hsv : S_iso_left w = Y_iso w := by
            have h := S_iso_eq_Y_ext_mid hw_ge2 (by linarith)
            unfold S_iso at h; rw [if_pos hw1] at h
            exact h.trans (Y_iso_eq_Y_ext hw_gt1.le hw1).symm
          have hsd : S_iso_deriv_left w = Y_iso_deriv w := by
            have h := S_iso_deriv_eq_Y_ext_deriv_mid hw_ge2 (by linarith)
            unfold S_iso_deriv at h; rw [if_pos hw1] at h
            exact h.trans (Y_iso_deriv_eq_Y_ext_deriv hw_gt1.le hw1).symm
          rw [hsv, hsd]
          exact hyp_sound
      · rw [bsel_true]
        have hw_le1 : w ≤ a1_iso := B.le_sound hle1 hp Bmem_cA1
        have hsv : S_iso_left w = kap0_iso_real * w := by unfold S_iso_left; rw [if_pos hw_le1]
        have hsd : S_iso_deriv_left w = kap0_iso_real := by unfold S_iso_deriv_left; rw [if_pos hw_le1]
        rw [hsv, hsd]
        exact ⟨Bmem_mul Bmem_fastKap0Iso hp, Bmem_fastKap0Iso⟩
    · rw [bsel_true]
      have hw_eq : w = 1 / 2 := B.exactEq_sound heqH hp Bmem_half
      rw [hw_eq]
      have hsv : S_iso_left (1 / 2) = 1 := by
        unfold S_iso_left
        rw [if_neg (by unfold a1_iso; norm_num), if_neg (by unfold a2_iso; norm_num)]
        exact Y_iso_half
      have hsd : S_iso_deriv_left (1 / 2) = 0 := by
        unfold S_iso_deriv_left
        rw [if_neg (by unfold a1_iso; norm_num), if_neg (by unfold a2_iso; norm_num), Y_iso_deriv_half]
      rw [hsv, hsd]
      exact ⟨Bmem_one, Bmem_zero⟩
  · rw [bsel_true]
    have hw_eq : w = 0 := B.exactEq_sound heq0 hp Bmem_zero
    rw [hw_eq]
    have hsv : S_iso_left 0 = 0 := by
      unfold S_iso_left; rw [if_pos (by unfold a1_iso; norm_num), mul_zero]
    have hsd : S_iso_deriv_left 0 = kap0_iso_real := by
      unfold S_iso_deriv_left; rw [if_pos (by unfold a1_iso; norm_num)]
    rw [hsv, hsd]
    exact ⟨Bmem_zero, Bmem_fastKap0Iso⟩

private theorem SValDerivExactPt_eq (p0 : B) :
    SValDerivExactPt p0 =
      let okPt := band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one)))
      let isRight := B.lt B.half p0
      let p := bsel isRight (B.sub B.one p0) p0
      let resLeft := sResLeft p (YValDerivLeft p)
      let sv := resLeft.1
      let sdv := bsel isRight (B.neg resLeft.2) resLeft.2
      (⟨sv.M, sv.R, band okPt sv.ok⟩, ⟨sdv.M, sdv.R, band okPt sdv.ok⟩) := rfl

private theorem Bmem_and_ok (b : B) (okPt : Bool) {x : ℝ} (h : okPt = true → Bmem b x) :
    Bmem ⟨b.M, b.R, band okPt b.ok⟩ x := by
  intro hok
  obtain ⟨hokPt, hb_ok⟩ := band_eq_true_iff.mp hok
  exact h hokPt hb_ok

private theorem SValDerivExactPt_sound {p0 : B} {x : ℝ} (hx : Bmem p0 x) :
    let (vB, dB) := SValDerivExactPt p0
    Bmem vB (S_iso x) ∧ Bmem dB (S_iso_deriv x) := by
  rw [SValDerivExactPt_eq]
  dsimp only []
  have hmain : band p0.ok (band (Nat.beq p0.R 0) (band (B.nonneg p0) (B.le p0 B.one))) = true →
      let isRight := B.lt B.half p0
      let p := bsel isRight (B.sub B.one p0) p0
      let resLeft := sResLeft p (YValDerivLeft p)
      Bmem resLeft.1 (S_iso x) ∧
      Bmem (bsel isRight (B.neg resLeft.2) resLeft.2) (S_iso_deriv x) := by
    intro hokPt
    obtain ⟨hp0_ok, h1⟩ := band_eq_true_iff.mp hokPt
    obtain ⟨hbeqR, h2⟩ := band_eq_true_iff.mp h1
    obtain ⟨hnn, hle1⟩ := band_eq_true_iff.mp h2
    have hp0_R : p0.R = 0 := Nat.eq_of_beq_eq_true hbeqR
    have hx0 : 0 ≤ x := B.nonneg_sound hnn hx
    have hx1 : x ≤ 1 := B.le_sound hle1 hx Bmem_one
    dsimp only []
    cases hisR : B.lt B.half p0
    · simp only [bsel_false]
      have hx_half : x ≤ 1 / 2 :=
        lt_false_of_rad_zero half_exact_R.1 hp0_ok half_exact_R.2.1 hp0_R Bmem_half hx hisR
      have hsv : S_iso x = S_iso_left x := by unfold S_iso; rw [if_pos hx_half]
      have hsd : S_iso_deriv x = S_iso_deriv_left x := by unfold S_iso_deriv; rw [if_pos hx_half]
      rw [hsv, hsd]
      exact sResLeft_sound hp0_ok hp0_R hx hx0 hx_half
    · simp only [bsel_true]
      have hx_gt : 1 / 2 < x := B.lt_sound hisR Bmem_half hx
      obtain ⟨hsub_ok, hsub_R⟩ := sub_one_rad_zero hp0_ok hp0_R hx hx1
      have hres := sResLeft_sound hsub_ok hsub_R (Bmem_sub Bmem_one hx) (by linarith) (by linarith)
      have hsv : S_iso x = S_iso_left (1 - x) := by unfold S_iso; rw [if_neg (not_le.mpr hx_gt)]
      have hsd : S_iso_deriv x = -S_iso_deriv_left (1 - x) := by
        unfold S_iso_deriv; rw [if_neg (not_le.mpr hx_gt)]
      rw [hsv, hsd]
      exact ⟨hres.1, Bmem_neg hres.2⟩
  exact ⟨Bmem_and_ok _ _ (fun h => (hmain h).1), Bmem_and_ok _ _ (fun h => (hmain h).2)⟩

private theorem SValDerivExactPt_ok_false {p0 : B} (h : p0.ok = false) :
    (SValDerivExactPt p0).1.ok = false ∧ (SValDerivExactPt p0).2.ok = false := by
  rw [SValDerivExactPt_eq, h]
  exact ⟨rfl, rfl⟩

private theorem SValDerivPt_eq (cB : B) :
    SValDerivPt cB =
      bsel (B.exactEq cB.lower01 cB.upper01) (SValDerivExactPt cB.lower01)
        (let pl := SValDerivExactPt cB.lower01
         let ph := SValDerivExactPt cB.upper01
         let lo := B.min pl.1 ph.1
         let hi := bsel (band (B.lt cB.lower01 B.half) (B.lt B.half cB.upper01)) B.one (B.max pl.1 ph.1)
         (B.hull lo hi, B.hull ph.2 pl.2)) := rfl

private theorem band_true_left (b : Bool) : band true b = b := by
  cases b <;> rfl

theorem SValDerivPt_sound {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    let (vB, dB) := SValDerivPt cB
    Bmem vB (S_iso c) ∧ Bmem dB (S_iso_deriv c) := by
  dsimp only []
  rw [SValDerivPt_eq]
  cases hc_ok : cB.ok
  · have hcl_ok : cB.lower01.ok = false := hc_ok
    obtain ⟨hpl1, hpl2⟩ := SValDerivExactPt_ok_false hcl_ok
    cases B.exactEq cB.lower01 cB.upper01
    · rw [bsel_false]
      dsimp only []
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : (SValDerivExactPt cB.lower01).1.ok = true :=
          (band_eq_true_iff.mp (band_eq_true_iff.mp h).1).1
        rw [hpl1] at h1; cases h1
      · have h2 : (SValDerivExactPt cB.lower01).2.ok = true :=
          (band_eq_true_iff.mp h).2
        rw [hpl2] at h2; cases h2
    · rw [bsel_true]
      exact ⟨fun h => (by rw [hpl1] at h; cases h), fun h => (by rw [hpl2] at h; cases h)⟩
  · obtain ⟨hcl_ok_eq, hch_ok_eq, _, _, hcl0, hcl_le, hch_ge, hch1⟩ :=
      B.lower01_upper01_spec (hc hc_ok) hc0 hc1
    have hcl_ok : cB.lower01.ok = true := hcl_ok_eq.trans hc_ok
    have hch_ok : cB.upper01.ok = true := hch_ok_eq.trans hc_ok
    have hcl_R : cB.lower01.R = 0 := rfl
    have hch_R : cB.upper01.R = 0 :=
      congrArg B.R (rfl : cB.upper01 = ⟨Nat.add B.cO (B.natMin B.cS (B.hiNat cB)), 0, cB.ok⟩)
    have hpl := SValDerivExactPt_sound (p0 := cB.lower01) Bmem_mid_of_rad_zero
    have hph := SValDerivExactPt_sound (p0 := cB.upper01) Bmem_mid_of_rad_zero
    cases heq : B.exactEq cB.lower01 cB.upper01
    · rw [bsel_false]
      dsimp only []
      have hpl1 : Bmem (SValDerivExactPt cB.lower01).1 (S_iso cB.lower01.mid) := hpl.1
      have hpl2 : Bmem (SValDerivExactPt cB.lower01).2 (S_iso_deriv cB.lower01.mid) := hpl.2
      have hph1 : Bmem (SValDerivExactPt cB.upper01).1 (S_iso cB.upper01.mid) := hph.1
      have hph2 : Bmem (SValDerivExactPt cB.upper01).2 (S_iso_deriv cB.upper01.mid) := hph.2
      refine ⟨?_, ?_⟩
      · have hlo_mem := Bmem_min hpl1 hph1
        have hlo_le : min (S_iso cB.lower01.mid) (S_iso cB.upper01.mid) ≤ S_iso c :=
          S_iso_concaveOn.min_le_of_mem_Icc ⟨hcl0, by linarith⟩ ⟨by linarith, hch1⟩ ⟨hcl_le, hch_ge⟩
        cases hstrad : band (B.lt cB.lower01 B.half) (B.lt B.half cB.upper01)
        · rw [bsel_false]
          have hhi_le : S_iso c ≤ max (S_iso cB.lower01.mid) (S_iso cB.upper01.mid) := by
            cases hlt1 : B.lt cB.lower01 B.half
            · have hge_half : 1 / 2 ≤ cB.lower01.mid :=
                lt_false_of_rad_zero hcl_ok half_exact_R.1 hcl_R half_exact_R.2.1
                  Bmem_mid_of_rad_zero Bmem_half hlt1
              exact (S_iso_antitoneOn_right ⟨hge_half, by linarith⟩ ⟨by linarith, hc1⟩ hcl_le).trans
                (le_max_left _ _)
            · rw [hlt1, band_true_left] at hstrad
              have hle_half : cB.upper01.mid ≤ 1 / 2 :=
                lt_false_of_rad_zero half_exact_R.1 hch_ok half_exact_R.2.1 hch_R
                  Bmem_half Bmem_mid_of_rad_zero hstrad
              exact (S_iso_strictMonoOn_left.monotoneOn ⟨hc0, by linarith⟩ ⟨by linarith, hle_half⟩ hch_ge).trans
                (le_max_right _ _)
          exact Bmem_hull hlo_mem (Bmem_max hpl1 hph1)
            ⟨(min_le_left _ _).trans hlo_le, hhi_le.trans (le_max_right _ _)⟩
        · rw [bsel_true]
          exact Bmem_hull hlo_mem Bmem_one
            ⟨(min_le_left _ _).trans hlo_le, (S_iso_le_one hc0 hc1).trans (le_max_right _ _)⟩
      · exact Bmem_hull hph2 hpl2
          ⟨(min_le_left _ _).trans (S_iso_deriv_antitoneOn ⟨hc0, hc1⟩ ⟨by linarith, hch1⟩ hch_ge),
           (S_iso_deriv_antitoneOn ⟨hcl0, by linarith⟩ ⟨hc0, hc1⟩ hcl_le).trans (le_max_right _ _)⟩
    · rw [bsel_true]
      have heqm : cB.lower01.mid = cB.upper01.mid :=
        B.exactEq_sound heq Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      have hce : c = cB.lower01.mid := by linarith
      rw [hce]
      exact hpl

theorem Bmem_SValPt {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Bmem (SValPt cB) (S_iso c) :=
  (SValDerivPt_sound hc hc0 hc1).1

theorem Bmem_SDerivPt {cB : B} {c : ℝ} (hc : Bmem cB c) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Bmem (SDerivPt cB) (S_iso_deriv c) :=
  (SValDerivPt_sound hc hc0 hc1).2

/-- `SD2Encl` encloses `S_iso_deriv2 u` for every non-knot `u ∈ [uLo, uHi] ⊆ [0, 1]`. -/
def IsIsoKnot (u : ℝ) : Prop :=
  u = a1_iso ∨ u = a2_iso ∨ u = 1 - a2_iso ∨ u = 1 - a1_iso

theorem S_iso_deriv_hasDerivAt {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hknot : ¬IsIsoKnot c) :
    HasDerivAt S_iso_deriv (S_iso_deriv2 c) c := by
  have hne1 : c ≠ a1_iso := fun h => hknot (Or.inl h)
  have hne2 : c ≠ a2_iso := fun h => hknot (Or.inr (Or.inl h))
  have hne3 : c ≠ 1 - a2_iso := fun h => hknot (Or.inr (Or.inr (Or.inl h)))
  have hne4 : c ≠ 1 - a1_iso := fun h => hknot (Or.inr (Or.inr (Or.inr h)))
  by_cases hc34 : c < 3 / 4
  · exact S_iso_deriv_hasDerivAt_lt_3_4 hc0 hc34 hne1 hne2
  · have h1mc0 : 0 < 1 - c := by linarith
    have h1mc34 : 1 - c < 3 / 4 := by linarith
    have h1ne1 : 1 - c ≠ a1_iso := fun h => hne4 (by linarith)
    have h1ne2 : 1 - c ≠ a2_iso := fun h => hne3 (by linarith)
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) c :=
      ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).congr_deriv (by ring)
    have hcomp := (S_iso_deriv_hasDerivAt_lt_3_4 h1mc0 h1mc34 h1ne1 h1ne2).comp c hsub
    have hfn : (S_iso_deriv ∘ fun x => 1 - x) = -S_iso_deriv := by
      ext x; exact S_iso_deriv_symm x
    rw [hfn, S_iso_deriv2_symm c] at hcomp
    simpa using hcomp.neg

private theorem mk_M_raw (M R : Nat) (k : Bool) : (B.mk M R k).M = M := rfl
private theorem mk_R_raw (M R : Nat) (k : Bool) : (B.mk M R k).R = R := rfl
private theorem mk_ok_raw (M R : Nat) (k : Bool) : (B.mk M R k).ok = k := rfl

private theorem lower01_eq_mk (a : B) :
    a.lower01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.loNat a))) 0 a.ok := rfl

private theorem upper01_eq_mk (a : B) :
    a.upper01 = B.mk (Nat.add B.cO (B.natMin B.cS (B.hiNat a))) 0 a.ok := rfl

private theorem lower01_ok (a : B) : (a.lower01).ok = a.ok :=
  (congrArg B.ok (lower01_eq_mk a)).trans (mk_ok_raw _ _ _)

private theorem upper01_ok (a : B) : (a.upper01).ok = a.ok :=
  (congrArg B.ok (upper01_eq_mk a)).trans (mk_ok_raw _ _ _)

private theorem lower01_R (a : B) : (a.lower01).R = 0 :=
  (congrArg B.R (lower01_eq_mk a)).trans (mk_R_raw _ _ _)

private theorem upper01_R (a : B) : (a.upper01).R = 0 :=
  (congrArg B.R (upper01_eq_mk a)).trans (mk_R_raw _ _ _)

private theorem lower01_M_raw (a : B) :
    (a.lower01).M = Nat.add B.cO (B.natMin B.cS (B.loNat a)) :=
  (congrArg B.M (lower01_eq_mk a)).trans (mk_M_raw _ _ _)

private theorem upper01_M_raw (a : B) :
    (a.upper01).M = Nat.add B.cO (B.natMin B.cS (B.hiNat a)) :=
  (congrArg B.M (upper01_eq_mk a)).trans (mk_M_raw _ _ _)

private theorem natMin_eq_right_of_le {x y : ℕ} (h : y ≤ x) : B.natMin x y = y := by
  unfold B.natMin
  cases hb : Nat.blt x y
  · rfl
  · exfalso; exact Nat.not_lt_of_ge h (Eq.mp Nat.blt_eq hb)

private theorem lower01_mid_eq_lbOf {a : B} (h0 : 0 ≤ a.lbOf) (h1 : a.lbOf ≤ 1) :
    (a.lower01).mid = a.lbOf := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hcO : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hcS : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  have hM_raw := lower01_M_raw a
  unfold B.loNat at hM_raw
  generalize B.cO = cO_n at hcO hM_raw
  generalize B.cS = cS_n at hcS hM_raw
  unfold B.lbOf B.mid B.rad at h0 h1 ⊢
  have hge : cO_n + a.R ≤ a.M := by
    have hR : (cO_n : ℝ) + a.R ≤ a.M := by
      rw [hcO]
      linarith [(le_div_iff₀ hS).mp (by linarith : 0 ≤ ((a.M : ℝ) - 2 ^ 192 - a.R) / 2 ^ 96)]
    exact_mod_cast hR
  have hle : a.M - (cO_n + a.R) ≤ cS_n := by
    have hR : ((a.M - (cO_n + a.R) : ℕ) : ℝ) ≤ cS_n := by
      rw [Nat.cast_sub hge, Nat.cast_add, hcO, hcS]
      linarith [(div_le_one hS).mp (by linarith : ((a.M : ℝ) - 2 ^ 192 - a.R) / 2 ^ 96 ≤ 1)]
    exact_mod_cast hR
  simp only [Nat.add_eq, Nat.sub_eq] at hM_raw
  rw [hM_raw, natMin_eq_right_of_le hle, Nat.cast_add, Nat.cast_sub hge, Nat.cast_add, hcO]
  ring

private theorem upper01_mid_eq_ubOf {a : B} (h0 : 0 ≤ a.ubOf) (h1 : a.ubOf ≤ 1) :
    (a.upper01).mid = a.ubOf := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hcO : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num
  have hcS : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num
  have hM_raw := upper01_M_raw a
  unfold B.hiNat at hM_raw
  generalize B.cO = cO_n at hcO hM_raw
  generalize B.cS = cS_n at hcS hM_raw
  unfold B.ubOf B.mid B.rad at h0 h1 ⊢
  have hge : cO_n ≤ a.M + a.R := by
    have hR : (cO_n : ℝ) ≤ (a.M : ℝ) + a.R := by
      rw [hcO]
      linarith [(le_div_iff₀ hS).mp (by linarith : 0 ≤ ((a.M : ℝ) - 2 ^ 192 + a.R) / 2 ^ 96)]
    exact_mod_cast hR
  have hle : (a.M + a.R) - cO_n ≤ cS_n := by
    have hR : (((a.M + a.R) - cO_n : ℕ) : ℝ) ≤ cS_n := by
      rw [Nat.cast_sub hge, Nat.cast_add, hcO, hcS]
      linarith [(div_le_one hS).mp (by linarith : ((a.M : ℝ) - 2 ^ 192 + a.R) / 2 ^ 96 ≤ 1)]
    exact_mod_cast hR
  simp only [Nat.add_eq, Nat.sub_eq] at hM_raw
  rw [hM_raw, natMin_eq_right_of_le hle, Nat.cast_add, Nat.cast_sub hge, Nat.cast_add, hcO]
  ring

private theorem lt_true_of_rad_zero {a b : B}
    (ha_ok : a.ok = true) (hb_ok : b.ok = true)
    (ha_R : a.R = 0) (hb_R : b.R = 0) (hlt : a.mid < b.mid) :
    B.lt a b = true := by
  unfold B.mid at hlt
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hM : (a.M : ℝ) < b.M := by linarith [(div_lt_div_iff_of_pos_right hS).mp hlt]
  have hMnat : a.M < b.M := (Nat.cast_lt (α := ℝ)).mp hM
  unfold B.lt
  rw [ha_ok, hb_ok, ha_R, hb_R]
  simp only [band, Nat.add_eq, Nat.add_zero]
  rw [Nat.blt_eq.mpr hMnat]

private theorem sd2_wPair_spec {ul uh : B} {u : ℝ}
    (hul_ok : ul.ok = true) (huh_ok : uh.ok = true)
    (hul_R : ul.R = 0) (huh_R : uh.R = 0)
    (hul0 : 0 ≤ ul.mid) (hul_u : ul.mid ≤ u) (hu_uh : u ≤ uh.mid) (huh1 : uh.mid ≤ 1) :
    let wPair :=
      bsel (B.le uh B.half) (ul, uh)
        (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
          ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
    let w := if u ≤ 1 / 2 then u else 1 - u
    wPair.1.ok = true ∧ wPair.2.ok = true ∧ wPair.1.R = 0 ∧ wPair.2.R = 0 ∧
    0 ≤ wPair.1.mid ∧ wPair.1.mid ≤ w ∧ w ≤ wPair.2.mid ∧ wPair.2.mid ≤ 1 / 2 := by
  dsimp only []
  cases hle1 : B.le uh B.half
  · rw [bsel_false]
    obtain ⟨h1uh_ok, h1uh_R⟩ := sub_one_rad_zero huh_ok huh_R Bmem_mid_of_rad_zero huh1
    have h1uh_mid : (B.sub B.one uh).mid = 1 - uh.mid :=
      (eq_mid_of_Bin_rad_zero h1uh_R ((Bmem_sub Bmem_one Bmem_mid_of_rad_zero) h1uh_ok)).symm
    obtain ⟨h1uh_lo_ok_eq, _, _, _, h1uh_lo0, h1uh_lo_le, _, _⟩ :=
      B.lower01_upper01_spec (Bmem_sub Bmem_one Bmem_mid_of_rad_zero h1uh_ok)
        (by linarith) (by linarith)
    have h1uh_lo_ok : (B.sub B.one uh).lower01.ok = true := h1uh_lo_ok_eq.trans h1uh_ok
    cases hle2 : B.le B.half ul
    · rw [bsel_false]
      have hmin_mem := Bmem_min (a := ul) (b := (B.sub B.one uh).lower01)
        Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      have hmin_ok : (B.min ul (B.sub B.one uh).lower01).ok = true := by
        change band ul.ok (B.sub B.one uh).lower01.ok = true
        rw [hul_ok, h1uh_lo_ok]; rfl
      have hmin_ge0 : 0 ≤ min ul.mid (B.sub B.one uh).lower01.mid := le_min hul0 h1uh_lo0
      have hmin_le_w : min ul.mid (B.sub B.one uh).lower01.mid ≤ (if u ≤ 1 / 2 then u else 1 - u) := by
        split_ifs with hu_half
        · exact (min_le_left _ _).trans hul_u
        · exact (min_le_right _ _).trans (h1uh_lo_le.trans (by linarith))
      have hw_le_half : (if u ≤ 1 / 2 then u else 1 - u) ≤ 1 / 2 := by
        split_ifs with hu_half <;> linarith
      obtain ⟨hwLo_ok_eq, _, _, _, hwLo0, hwLo_le, _, _⟩ :=
        B.lower01_upper01_spec (hmin_mem hmin_ok) hmin_ge0 (hmin_le_w.trans (by linarith))
      exact ⟨hwLo_ok_eq.trans hmin_ok, half_exact_R.1, rfl, half_exact_R.2.1,
        hwLo0, hwLo_le.trans hmin_le_w, hw_le_half.trans half_exact_R.2.2.symm.le,
        half_exact_R.2.2.le⟩
    · rw [bsel_true]
      have hul_ge_half : 1 / 2 ≤ ul.mid :=
        B.le_sound hle2 Bmem_half Bmem_mid_of_rad_zero
      obtain ⟨h1ul_ok, h1ul_R⟩ :=
        sub_one_rad_zero hul_ok hul_R Bmem_mid_of_rad_zero (hu_uh.trans huh1 |>.trans' hul_u)
      have h1ul_mid : (B.sub B.one ul).mid = 1 - ul.mid :=
        (eq_mid_of_Bin_rad_zero h1ul_R ((Bmem_sub Bmem_one Bmem_mid_of_rad_zero) h1ul_ok)).symm
      have h1ul_rad : (B.sub B.one ul).rad = 0 := by unfold B.rad; rw [h1ul_R]; simp
      have h1ul_ub : (B.sub B.one ul).ubOf = 1 - ul.mid := by
        unfold B.ubOf; rw [h1ul_mid, h1ul_rad, add_zero]
      have hwHi_mid : (B.sub B.one ul).upper01.mid = 1 - ul.mid := by
        rw [upper01_mid_eq_ubOf (by rw [h1ul_ub]; linarith) (by rw [h1ul_ub]; linarith), h1ul_ub]
      have hw_eq : (if u ≤ 1 / 2 then u else 1 - u) = 1 - u := by
        split_ifs with hu_half <;> linarith
      rw [hw_eq]
      have h1ul_hi_ok : (B.sub B.one ul).upper01.ok = true := (upper01_ok _).trans h1ul_ok
      exact ⟨h1uh_lo_ok, h1ul_hi_ok, lower01_R _, upper01_R _, h1uh_lo0,
        h1uh_lo_le.trans (by linarith), by rw [hwHi_mid]; linarith, by rw [hwHi_mid]; linarith⟩
  · rw [bsel_true]
    have huh_half : uh.mid ≤ 1 / 2 := B.le_sound hle1 Bmem_mid_of_rad_zero Bmem_half
    have hw_eq : (if u ≤ 1 / 2 then u else 1 - u) = u := if_pos (hu_uh.trans huh_half)
    rw [hw_eq]
    exact ⟨hul_ok, huh_ok, hul_R, huh_R, hul0, hul_u, hu_uh, huh_half⟩

private theorem sd2_piece2_bounds {wLo wHi : B}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hw_ord : wLo.mid ≤ wHi.mid)
    (hguard : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
      (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))) = true) :
    let pLo := (B.max wLo cA1).lower01
    let pHi := (B.min wHi cA2).upper01
    pLo.ok = true ∧ pHi.ok = true ∧ pLo.R = 0 ∧ pHi.R = 0 ∧
    pLo.mid = max wLo.mid a1_iso - 2 / 2 ^ 96 ∧
    pHi.mid = min wHi.mid a2_iso + 2 / 2 ^ 96 ∧
    1 / 256 - 2 / 2 ^ 96 ≤ pLo.mid ∧ pLo.mid ≤ 1 / 4 + 2 / 2 ^ 96 ∧
    1 / 256 - 2 / 2 ^ 96 ≤ pHi.mid ∧ pHi.mid ≤ 1 / 4 + 2 / 2 ^ 96 ∧
    (YValLeft pLo).ok = true ∧ B.invV (YValLeft pLo) = true ∧
    (YValLeft pHi).ok = true ∧ B.invV (YValLeft pHi) = true := by
  have _ := hw_ord
  have hw_dom : wLo.mid ≤ a2_iso ∧ a1_iso ≤ wHi.mid := by
    rcases bor_eq_true_iff.mp hguard with h1 | h2
    · obtain ⟨hlt1, hlt2⟩ := band_eq_true_iff.mp h1
      exact ⟨(B.lt_sound hlt1 Bmem_mid_of_rad_zero Bmem_cA2).le,
             (B.lt_sound hlt2 Bmem_cA1 Bmem_mid_of_rad_zero).le⟩
    · obtain ⟨heqW, hborA⟩ := band_eq_true_iff.mp h2
      have heq_mid : wLo.mid = wHi.mid :=
        B.exactEq_sound heqW Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero
      rcases bor_eq_true_iff.mp hborA with heq1 | heq2
      · have hm : wLo.mid = a1_iso := B.exactEq_sound heq1 Bmem_mid_of_rad_zero Bmem_cA1
        exact ⟨by unfold a1_iso a2_iso at *; linarith, by linarith⟩
      · have hm : wLo.mid = a2_iso := B.exactEq_sound heq2 Bmem_mid_of_rad_zero Bmem_cA2
        exact ⟨by linarith, by unfold a1_iso a2_iso at *; linarith⟩
  obtain ⟨hmax_ok, hmax_R, hmax_mid⟩ := B_max_rad_zero hwLo_R cA1_exact.2.1
  rw [hwLo_ok, cA1_exact.1] at hmax_ok
  rw [cA1_exact.2.2] at hmax_mid
  simp only [band] at hmax_ok
  obtain ⟨hmin_ok, hmin_R, hmin_mid⟩ := B_min_rad_zero hwHi_R cA2_exact.2.1
  rw [hwHi_ok, cA2_exact.1] at hmin_ok
  rw [cA2_exact.2.2] at hmin_mid
  simp only [band] at hmin_ok
  have hmax_rad : (B.max wLo cA1).rad = 2 / 2 ^ 96 := by
    unfold B.rad; rw [hmax_R]; norm_num
  have hmin_rad : (B.min wHi cA2).rad = 2 / 2 ^ 96 := by
    unfold B.rad; rw [hmin_R]; norm_num
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have ha1 : a1_iso = 1 / 256 := rfl
  have ha2 : a2_iso = 1 / 4 := rfl
  have hmax_lo : a1_iso ≤ max wLo.mid a1_iso := le_max_right _ _
  have hmax_hi : max wLo.mid a1_iso ≤ a2_iso := max_le hw_dom.1 (by linarith)
  have hmin_lo : a1_iso ≤ min wHi.mid a2_iso := le_min hw_dom.2 (by linarith)
  have hmin_hi : min wHi.mid a2_iso ≤ a2_iso := min_le_right _ _
  have hpLo_mid : (B.max wLo cA1).lower01.mid = max wLo.mid a1_iso - 2 / 2 ^ 96 := by
    have hlb : (B.max wLo cA1).lbOf = max wLo.mid a1_iso - 2 / 2 ^ 96 := by
      unfold B.lbOf; rw [hmax_mid, hmax_rad]
    rw [lower01_mid_eq_lbOf (by rw [hlb]; linarith) (by rw [hlb]; linarith), hlb]
  have hpHi_mid : (B.min wHi cA2).upper01.mid = min wHi.mid a2_iso + 2 / 2 ^ 96 := by
    have hub : (B.min wHi cA2).ubOf = min wHi.mid a2_iso + 2 / 2 ^ 96 := by
      unfold B.ubOf; rw [hmin_mid, hmin_rad]
    rw [upper01_mid_eq_ubOf (by rw [hub]; linarith) (by rw [hub]; linarith), hub]
  have hpLo_lo : 1 / 256 - 2 / 2 ^ 96 ≤ (B.max wLo cA1).lower01.mid := by
    rw [hpLo_mid]; linarith
  have hpLo_hi : (B.max wLo cA1).lower01.mid ≤ 1 / 4 + 2 / 2 ^ 96 := by
    rw [hpLo_mid]; linarith
  have hpHi_lo : 1 / 256 - 2 / 2 ^ 96 ≤ (B.min wHi cA2).upper01.mid := by
    rw [hpHi_mid]; linarith
  have hpHi_hi : (B.min wHi cA2).upper01.mid ≤ 1 / 4 + 2 / 2 ^ 96 := by
    rw [hpHi_mid]; linarith
  have hpLo_ok : (B.max wLo cA1).lower01.ok = true := (lower01_ok _).trans hmax_ok
  have hpHi_ok : (B.min wHi cA2).upper01.ok = true := (upper01_ok _).trans hmin_ok
  obtain ⟨hyLo_ok, hyLo_inv⟩ :=
    YValLeft_ok_invV_near_collar hpLo_ok (lower01_R _) hpLo_lo hpLo_hi
  obtain ⟨hyHi_ok, hyHi_inv⟩ :=
    YValLeft_ok_invV_near_collar hpHi_ok (upper01_R _) hpHi_lo hpHi_hi
  exact ⟨hpLo_ok, hpHi_ok, lower01_R _, upper01_R _, hpLo_mid, hpHi_mid,
    hpLo_lo, hpLo_hi, hpHi_lo, hpHi_hi, hyLo_ok, hyLo_inv, hyHi_ok, hyHi_inv⟩

private theorem bor_true_left (b : Bool) : bor true b = true := rfl

private theorem B_neg_ok (a : B) : (B.neg a).ok = a.ok := rfl

private theorem B_hull_ok (a b : B) : (B.hull a b).ok = band a.ok b.ok := rfl

private theorem mergeB_ok_of_right {cur nxt : B} (h : nxt.ok = true) :
    (mergeB cur nxt).ok = true := by
  unfold mergeB
  cases hcur : cur.ok
  · exact h
  · rw [bsel_true, B_hull_ok, hcur, h]; rfl

private theorem twoPiRho_ok : (B.mul (B.mul B.two B.fastPi) fastRhoIso).ok = true := by
  decide +kernel

private theorem le_ok_left_right {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true := by
  unfold B.le at h
  exact band_eq_true_iff.mp (band_eq_true_iff.mp h).1

private def sd2Acc1 (wLo wHi : B) : B :=
  bsel (bor (B.lt wLo cA1) (band (B.exactEq wLo wHi) (B.exactEq wLo cA1)))
    (mergeB ⟨0, 0, false⟩ B.zero)
    ⟨0, 0, false⟩

private def sd2Nxt2 (wLo wHi : B) : B :=
  let pLo := (B.max wLo cA1).lower01
  let pHi := (B.min wHi cA2).upper01
  let yLo := YValLeft pLo
  let yHi := bsel (B.exactEq pLo pHi) yLo (YValLeft pHi)
  let twoPiRho := B.mul (B.mul B.two B.fastPi) fastRhoIso
  B.hull (B.neg (B.div twoPiRho yLo)) (B.neg (B.div twoPiRho yHi))

private theorem sd2Nxt2_eq (wLo wHi : B) :
    sd2Nxt2 wLo wHi =
      B.hull
        (B.neg (B.div (B.mul (B.mul B.two B.fastPi) fastRhoIso) (YValLeft (B.max wLo cA1).lower01)))
        (B.neg (B.div (B.mul (B.mul B.two B.fastPi) fastRhoIso)
          (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
            (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01)))) := rfl

private def sd2Acc2 (wLo wHi : B) : B :=
  bsel (bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
            (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))))
    (mergeB (sd2Acc1 wLo wHi) (sd2Nxt2 wLo wHi))
    (sd2Acc1 wLo wHi)

private def sd2Nxt3 (wLo wHi : B) : B :=
  let pLo := (B.max wLo cA2).lower01
  let pHi := wHi.upper01
  let yLo := YValLeft pLo
  let yHi :=
    bsel (B.exactEq pHi B.half) B.one
      (bsel (B.exactEq pLo pHi) yLo (YValLeft pHi))
  let twoPi := B.mul B.two B.fastPi
  B.hull (B.neg (B.div twoPi yLo)) (B.neg (B.div twoPi yHi))

private theorem sd2Nxt3_eq (wLo wHi : B) :
    sd2Nxt3 wLo wHi =
      B.hull
        (B.neg (B.div (B.mul B.two B.fastPi) (YValLeft (B.max wLo cA2).lower01)))
        (B.neg (B.div (B.mul B.two B.fastPi)
          (bsel (B.exactEq wHi.upper01 B.half) B.one
            (bsel (B.exactEq (B.max wLo cA2).lower01 wHi.upper01)
              (YValLeft (B.max wLo cA2).lower01) (YValLeft wHi.upper01))))) := rfl

private def sd2Acc3 (wLo wHi : B) : B :=
  bsel (bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2)))
    (mergeB (sd2Acc2 wLo wHi) (sd2Nxt3 wLo wHi))
    (sd2Acc2 wLo wHi)

private theorem SD2Encl_eq (uLo uHi : B) :
    SD2Encl uLo uHi =
      let ul := uLo.lower01
      let uh := uHi.upper01
      let wPair :=
        bsel (B.le uh B.half) (ul, uh)
          (bsel (B.le B.half ul) ((B.sub B.one uh).lower01, (B.sub B.one ul).upper01)
            ((B.min ul (B.sub B.one uh).lower01).lower01, B.half))
      let acc3 := sd2Acc3 wPair.1 wPair.2
      ⟨acc3.M, acc3.R, band (B.le ul uh) acc3.ok⟩ := rfl

private theorem sd2Nxt2_ok_of_guard {wLo wHi : B}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hw_ord : wLo.mid ≤ wHi.mid)
    (hg2 : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
      (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))) = true) :
    (sd2Nxt2 wLo wHi).ok = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hyLo_ok, hyLo_inv, hyHi_ok, hyHi_inv⟩ :=
    sd2_piece2_bounds hwLo_ok hwHi_ok hwLo_R hwHi_R hw_ord hg2
  have hyHi'_ok : (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
      (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01)).ok = true ∧
      B.invV (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
      (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01)) = true := by
    cases B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01
    · rw [bsel_false]; exact ⟨hyHi_ok, hyHi_inv⟩
    · rw [bsel_true]; exact ⟨hyLo_ok, hyLo_inv⟩
  rw [sd2Nxt2_eq, B_hull_ok, B_neg_ok, B_neg_ok, B_div_ok, B_div_ok,
    twoPiRho_ok, hyLo_ok, hyLo_inv, hyHi'_ok.1, hyHi'_ok.2]
  rfl

private theorem sd2Acc3_sound_piece2 {wLo wHi : B} {w : ℝ}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hwLo_w : wLo.mid ≤ w) (hw_wHi : w ≤ wHi.mid) (hwHi_half : wHi.mid ≤ 1 / 2)
    (hw_gt1 : a1_iso < w) (hw_lt2 : w < a2_iso) :
    Bmem (sd2Acc3 wLo wHi) (S_iso_deriv2_left w) := by
  have hval : S_iso_deriv2_left w = -(2 * Real.pi * rho_iso_real) / Y_ext w := by
    unfold S_iso_deriv2_left
    rw [if_neg (not_lt.mpr hw_gt1.le), if_pos hw_lt2,
      Y_iso_eq_Y_ext hw_gt1.le (by unfold a2_iso at hw_lt2; linarith)]
  rw [hval]
  have hlt_wLo_cA2 : B.lt wLo cA2 = true :=
    lt_true_of_rad_zero hwLo_ok cA2_exact.1 hwLo_R cA2_exact.2.1
      (hwLo_w.trans_lt (hw_lt2.trans_eq cA2_exact.2.2.symm))
  have hlt_cA1_wHi : B.lt cA1 wHi = true :=
    lt_true_of_rad_zero cA1_exact.1 hwHi_ok cA1_exact.2.1 hwHi_R
      ((cA1_exact.2.2.trans_lt hw_gt1).trans_le hw_wHi)
  have hg2 : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
      (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2))) = true := by
    rw [hlt_wLo_cA2, hlt_cA1_wHi]; rfl
  obtain ⟨_, _, _, _, hpLo_mid, hpHi_mid, hpLo_lo, _, _, hpHi_hi, _, _, _, _⟩ :=
    sd2_piece2_bounds hwLo_ok hwHi_ok hwLo_R hwHi_R (hwLo_w.trans hw_wHi) hg2
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have hpLo_3 : 3 / 1024 ≤ (B.max wLo cA1).lower01.mid := by linarith
  have hpHi_half : (B.min wHi cA2).upper01.mid ≤ 1 / 2 := by linarith
  have hpLo_le_w : (B.max wLo cA1).lower01.mid ≤ w := by
    rw [hpLo_mid]; have := max_le hwLo_w hw_gt1.le; linarith
  have hw_le_pHi : w ≤ (B.min wHi cA2).upper01.mid := by
    rw [hpHi_mid]; have := le_min hw_wHi hw_lt2.le; linarith
  have hyLo_mem : Bmem (YValLeft (B.max wLo cA1).lower01) (Y_ext (B.max wLo cA1).lower01.mid) :=
    YValLeft_ext_sound Bmem_mid_of_rad_zero hpLo_3 (hpLo_le_w.trans (hw_wHi.trans hwHi_half))
  have hyHi_mem : Bmem (bsel (B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01)
      (YValLeft (B.max wLo cA1).lower01) (YValLeft (B.min wHi cA2).upper01))
      (Y_ext (B.min wHi cA2).upper01.mid) := by
    cases heqP : B.exactEq (B.max wLo cA1).lower01 (B.min wHi cA2).upper01
    · rw [bsel_false]
      exact YValLeft_ext_sound Bmem_mid_of_rad_zero (hpLo_3.trans (hpLo_le_w.trans hw_le_pHi)) hpHi_half
    · rw [bsel_true, ← B.exactEq_sound heqP Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero]
      exact hyLo_mem
  have hY_lo : Y_ext (B.max wLo cA1).lower01.mid ≤ Y_ext w :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3, hpLo_le_w.trans (hw_wHi.trans hwHi_half)⟩
      ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩ hpLo_le_w
  have hY_hi : Y_ext w ≤ Y_ext (B.min wHi cA2).upper01.mid :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩
      ⟨hpLo_3.trans (hpLo_le_w.trans hw_le_pHi), hpHi_half⟩ hw_le_pHi
  have hYLo_pos : 0 < Y_ext (B.max wLo cA1).lower01.mid := by unfold Y_ext; positivity
  have hY_pos : 0 < Y_ext w := by unfold Y_ext; positivity
  have hnum_pos : 0 ≤ 2 * Real.pi * rho_iso_real := by have := rho_iso_gt_one_aux; positivity
  have htwoPiRho_mem : Bmem (B.mul (B.mul B.two B.fastPi) fastRhoIso) (2 * Real.pi * rho_iso_real) :=
    Bmem_mul (Bmem_mul Bmem_two Bmem_fastPi) Bmem_fastRhoIso
  have hnxt2_mem : Bmem (sd2Nxt2 wLo wHi) (-(2 * Real.pi * rho_iso_real) / Y_ext w) := by
    rw [sd2Nxt2_eq, neg_div]
    refine Bmem_hull (Bmem_neg (Bmem_div htwoPiRho_mem hyLo_mem))
      (Bmem_neg (Bmem_div htwoPiRho_mem hyHi_mem))
      ⟨(min_le_left _ _).trans (neg_le_neg ?_), (neg_le_neg ?_).trans (le_max_right _ _)⟩
    · exact div_le_div_of_nonneg_left hnum_pos hYLo_pos hY_lo
    · exact div_le_div_of_nonneg_left hnum_pos hY_pos hY_hi
  have hacc2_ok : (sd2Acc2 wLo wHi).ok = true := by
    unfold sd2Acc2
    rw [hg2, bsel_true]
    exact mergeB_ok_of_right (sd2Nxt2_ok_of_guard hwLo_ok hwHi_ok hwLo_R hwHi_R (hwLo_w.trans hw_wHi) hg2)
  have hacc2_mem : Bmem (sd2Acc2 wLo wHi) (-(2 * Real.pi * rho_iso_real) / Y_ext w) := by
    unfold sd2Acc2
    rw [hg2, bsel_true]
    exact Bmem_mergeB_right hnxt2_mem
  unfold sd2Acc3
  cases bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2))
  · rw [bsel_false]; exact hacc2_mem
  · rw [bsel_true]; exact Bmem_mergeB_left hacc2_ok hacc2_mem

private theorem sd2Acc3_sound_piece3 {wLo wHi : B} {w : ℝ}
    (hwLo_ok : wLo.ok = true) (hwHi_ok : wHi.ok = true)
    (hwLo_R : wLo.R = 0) (hwHi_R : wHi.R = 0)
    (hwLo_w : wLo.mid ≤ w) (hw_wHi : w ≤ wHi.mid) (hwHi_half : wHi.mid ≤ 1 / 2)
    (hw_gt2 : a2_iso < w) :
    Bmem (sd2Acc3 wLo wHi) (S_iso_deriv2_left w) := by
  have _ := hwLo_ok
  unfold sd2Acc3
  have hval : S_iso_deriv2_left w = -(2 * Real.pi) / Y_ext w := by
    unfold S_iso_deriv2_left
    rw [if_neg (by unfold a1_iso a2_iso at *; linarith), if_neg (not_lt.mpr hw_gt2.le),
      Y_iso_eq_Y_ext (by unfold a1_iso a2_iso at *; linarith) (hw_wHi.trans hwHi_half)]
  rw [hval]
  have hlt_cA2_wHi : B.lt cA2 wHi = true :=
    lt_true_of_rad_zero cA2_exact.1 hwHi_ok cA2_exact.2.1 hwHi_R
      ((cA2_exact.2.2.trans_lt hw_gt2).trans_le hw_wHi)
  rw [hlt_cA2_wHi, bor_true_left, bsel_true]
  apply Bmem_mergeB_right
  rw [sd2Nxt3_eq]
  obtain ⟨_, hmax_R, hmax_mid⟩ := B_max_rad_zero hwLo_R cA2_exact.2.1
  rw [cA2_exact.2.2] at hmax_mid
  have hmax_rad : (B.max wLo cA2).rad = 2 / 2 ^ 96 := by
    unfold B.rad; rw [hmax_R]; norm_num
  have hc2 : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
  have ha2 : a2_iso = 1 / 4 := rfl
  have hmax_lo : a2_iso ≤ max wLo.mid a2_iso := le_max_right _ _
  have hmax_hi : max wLo.mid a2_iso ≤ w := max_le hwLo_w hw_gt2.le
  have hpLo_mid : (B.max wLo cA2).lower01.mid = max wLo.mid a2_iso - 2 / 2 ^ 96 := by
    have hlb : (B.max wLo cA2).lbOf = max wLo.mid a2_iso - 2 / 2 ^ 96 := by
      unfold B.lbOf; rw [hmax_mid, hmax_rad]
    rw [lower01_mid_eq_lbOf (by rw [hlb]; linarith)
      (by rw [hlb]; linarith [hw_wHi, hwHi_half]), hlb]
  have hpHi_mid : wHi.upper01.mid = wHi.mid := by
    have hub : wHi.ubOf = wHi.mid := by
      unfold B.ubOf B.rad; rw [hwHi_R]; simp
    rw [upper01_mid_eq_ubOf (by rw [hub]; linarith [hw_gt2, hw_wHi])
      (by rw [hub]; linarith), hub]
  have hpLo_3 : 3 / 1024 ≤ (B.max wLo cA2).lower01.mid := by
    rw [hpLo_mid]; linarith
  have hpLo_le_w : (B.max wLo cA2).lower01.mid ≤ w := by rw [hpLo_mid]; linarith
  have hw_le_pHi : w ≤ wHi.upper01.mid := by rw [hpHi_mid]; exact hw_wHi
  have hpHi_half : wHi.upper01.mid ≤ 1 / 2 := by rw [hpHi_mid]; exact hwHi_half
  have hyLo_mem : Bmem (YValLeft (B.max wLo cA2).lower01) (Y_ext (B.max wLo cA2).lower01.mid) :=
    YValLeft_ext_sound Bmem_mid_of_rad_zero hpLo_3 (hpLo_le_w.trans (hw_wHi.trans hwHi_half))
  have hyHi_mem : Bmem
      (bsel (B.exactEq wHi.upper01 B.half) B.one
        (bsel (B.exactEq (B.max wLo cA2).lower01 wHi.upper01)
          (YValLeft (B.max wLo cA2).lower01) (YValLeft wHi.upper01)))
      (Y_ext wHi.upper01.mid) := by
    cases heqH : B.exactEq wHi.upper01 B.half
    · rw [bsel_false]
      cases heqP : B.exactEq (B.max wLo cA2).lower01 wHi.upper01
      · rw [bsel_false]
        exact YValLeft_ext_sound Bmem_mid_of_rad_zero (hpLo_3.trans (hpLo_le_w.trans hw_le_pHi)) hpHi_half
      · rw [bsel_true, ← B.exactEq_sound heqP Bmem_mid_of_rad_zero Bmem_mid_of_rad_zero]
        exact hyLo_mem
    · rw [bsel_true, B.exactEq_sound heqH Bmem_mid_of_rad_zero Bmem_half]
      have h1 : Y_ext (1 / 2) = 1 := by unfold Y_ext; rw [e_ext_half]; norm_num
      rw [h1]; exact Bmem_one
  have hY_lo : Y_ext (B.max wLo cA2).lower01.mid ≤ Y_ext w :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3, hpLo_le_w.trans (hw_wHi.trans hwHi_half)⟩
      ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩ hpLo_le_w
  have hY_hi : Y_ext w ≤ Y_ext wHi.upper01.mid :=
    Y_ext_strictMonoOn_left.monotoneOn ⟨hpLo_3.trans hpLo_le_w, hw_wHi.trans hwHi_half⟩
      ⟨hpLo_3.trans (hpLo_le_w.trans hw_le_pHi), hpHi_half⟩ hw_le_pHi
  have hYLo_pos : 0 < Y_ext (B.max wLo cA2).lower01.mid := by unfold Y_ext; positivity
  have hY_pos : 0 < Y_ext w := by unfold Y_ext; positivity
  have htwoPi_mem : Bmem (B.mul B.two B.fastPi) (2 * Real.pi) :=
    Bmem_mul Bmem_two Bmem_fastPi
  rw [neg_div]
  refine Bmem_hull (Bmem_neg (Bmem_div htwoPi_mem hyLo_mem))
    (Bmem_neg (Bmem_div htwoPi_mem hyHi_mem))
    ⟨(min_le_left _ _).trans (neg_le_neg ?_), (neg_le_neg ?_).trans (le_max_right _ _)⟩
  · exact div_le_div_of_nonneg_left (by positivity) hYLo_pos hY_lo
  · exact div_le_div_of_nonneg_left (by positivity) hY_pos hY_hi

theorem SD2Encl_sound {uLoB uHiB : B} {uLo uHi u : ℝ}
    (hlo : Bmem uLoB uLo) (hhi : Bmem uHiB uHi)
    (hdom : 0 ≤ uLo ∧ uHi ≤ 1) (hu : uLo ≤ u ∧ u ≤ uHi) (hknot : ¬IsIsoKnot u) :
    Bmem (SD2Encl uLoB uHiB) (S_iso_deriv2 u) := by
  rw [SD2Encl_eq]
  dsimp only []
  apply Bmem_and_ok
  intro hokOrd
  obtain ⟨hul_ok_raw, huh_ok_raw⟩ := le_ok_left_right hokOrd
  have hul_ok_base : uLoB.ok = true := (lower01_ok uLoB).symm.trans hul_ok_raw
  have huh_ok_base : uHiB.ok = true := (upper01_ok uHiB).symm.trans huh_ok_raw
  obtain ⟨_, _, _, _, hul0, hul_le, _, _⟩ :=
    B.lower01_upper01_spec (hlo hul_ok_base) hdom.1 (hu.1.trans (hu.2.trans hdom.2))
  obtain ⟨_, _, _, _, _, _, huh_ge, huh1⟩ :=
    B.lower01_upper01_spec (hhi huh_ok_base) (hdom.1.trans (hu.1.trans hu.2)) hdom.2
  have hwPair := sd2_wPair_spec hul_ok_raw huh_ok_raw (lower01_R uLoB) (upper01_R uHiB) hul0
    (hul_le.trans hu.1) (hu.2.trans huh_ge) huh1
  generalize hwPair_def : bsel (B.le uHiB.upper01 B.half) (uLoB.lower01, uHiB.upper01)
      (bsel (B.le B.half uLoB.lower01)
        ((B.sub B.one uHiB.upper01).lower01, (B.sub B.one uLoB.lower01).upper01)
        ((B.min uLoB.lower01 (B.sub B.one uHiB.upper01).lower01).lower01, B.half)) = wp
    at hwPair ⊢
  clear hwPair_def
  rcases wp with ⟨wLo, wHi⟩
  dsimp only [] at hwPair ⊢
  obtain ⟨hwLo_ok, hwHi_ok, hwLo_R, hwHi_R, _, hwLo_w, hw_wHi, hwHi_half⟩ := hwPair
  let w : ℝ := if u ≤ 1 / 2 then u else 1 - u
  change wLo.mid ≤ w at hwLo_w
  change w ≤ wHi.mid at hw_wHi
  have hsd2_eq : S_iso_deriv2 u = S_iso_deriv2_left w := by
    unfold S_iso_deriv2; dsimp [w]; split_ifs <;> rfl
  rw [hsd2_eq]
  have hne1 : u ≠ a1_iso := fun h => hknot (Or.inl h)
  have hne2 : u ≠ a2_iso := fun h => hknot (Or.inr (Or.inl h))
  have hne3 : u ≠ 1 - a2_iso := fun h => hknot (Or.inr (Or.inr (Or.inl h)))
  have hne4 : u ≠ 1 - a1_iso := fun h => hknot (Or.inr (Or.inr (Or.inr h)))
  have hw_ne1 : w ≠ a1_iso := by
    dsimp [w]; split_ifs with h <;> intro heq
    · exact hne1 heq
    · exact hne4 (by linarith)
  have hw_ne2 : w ≠ a2_iso := by
    dsimp [w]; split_ifs with h <;> intro heq
    · exact hne2 heq
    · exact hne3 (by linarith)
  rcases lt_trichotomy w a1_iso with hw_lt1 | hw_eq1 | hw_gt1
  · have hval : S_iso_deriv2_left w = 0 := by unfold S_iso_deriv2_left; rw [if_pos hw_lt1]
    rw [hval]
    have hlt_wLo_cA1 : B.lt wLo cA1 = true :=
      lt_true_of_rad_zero hwLo_ok cA1_exact.1 hwLo_R cA1_exact.2.1
        (hwLo_w.trans_lt (hw_lt1.trans_eq cA1_exact.2.2.symm))
    have hacc1_ok : (sd2Acc1 wLo wHi).ok = true := by
      unfold sd2Acc1; rw [hlt_wLo_cA1, bor_true_left, bsel_true]; rfl
    have hacc1_mem : Bmem (sd2Acc1 wLo wHi) 0 := by
      unfold sd2Acc1; rw [hlt_wLo_cA1, bor_true_left, bsel_true]
      exact Bmem_mergeB_right Bmem_zero
    have hacc2 : (sd2Acc2 wLo wHi).ok = true ∧ Bmem (sd2Acc2 wLo wHi) 0 := by
      unfold sd2Acc2
      cases hg2 : bor (band (B.lt wLo cA2) (B.lt cA1 wHi))
          (band (B.exactEq wLo wHi) (bor (B.exactEq wLo cA1) (B.exactEq wLo cA2)))
      · rw [bsel_false]; exact ⟨hacc1_ok, hacc1_mem⟩
      · rw [bsel_true]
        exact ⟨mergeB_ok_of_right (sd2Nxt2_ok_of_guard hwLo_ok hwHi_ok hwLo_R hwHi_R (hwLo_w.trans hw_wHi) hg2),
          Bmem_mergeB_left hacc1_ok hacc1_mem⟩
    unfold sd2Acc3
    cases bor (B.lt cA2 wHi) (band (B.exactEq wLo wHi) (B.exactEq wHi cA2))
    · rw [bsel_false]; exact hacc2.2
    · rw [bsel_true]; exact Bmem_mergeB_left hacc2.1 hacc2.2
  · exact absurd hw_eq1 hw_ne1
  · rcases lt_trichotomy w a2_iso with hw_lt2 | hw_eq2 | hw_gt2
    · exact sd2Acc3_sound_piece2 hwLo_ok hwHi_ok hwLo_R hwHi_R hwLo_w hw_wHi hwHi_half hw_gt1 hw_lt2
    · exact absurd hw_eq2 hw_ne2
    · exact sd2Acc3_sound_piece3 hwLo_ok hwHi_ok hwLo_R hwHi_R hwLo_w hw_wHi hwHi_half hw_gt2

/-- Lemma 4.1(4): `C^{1,1}` quadratic Taylor lower bound across finite knot sets. -/
theorem c11_taylor_lower {H H' H'' : ℝ → ℝ} {K : Finset ℝ} {cA cB L2 : ℝ}
    (hc : cA ≤ cB)
    (hC1 : ∀ x ∈ Set.Icc cA cB, HasDerivWithinAt H (H' x) (Set.Icc cA cB) x)
    (hH'_cont : ContinuousOn H' (Set.Icc cA cB))
    (hC2 : ∀ x ∈ Set.Ioo cA cB, x ∉ K → HasDerivAt H' (H'' x) x ∧ L2 ≤ H'' x) :
    let cM := (cA + cB) / 2
    ∀ c ∈ Set.Icc cA cB,
      H cM + H' cM * (c - cM) + (L2 / 2) * (c - cM) ^ 2 ≤ H c := by
  intro cM c hc_mem
  have hcM_mem : cM ∈ Set.Icc cA cB := ⟨by dsimp [cM]; linarith, by dsimp [cM]; linarith⟩
  have hH_cont : ContinuousOn H (Set.Icc cA cB) :=
    fun x hx => (hC1 x hx).continuousWithinAt
  have hH_deriv : ∀ x ∈ Set.Ioo cA cB, HasDerivAt H (H' x) x :=
    fun x hx => (hC1 x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  let g' : ℝ → ℝ := fun x => H' x - (H' cM + L2 * (x - cM))
  have hg'_cont : ContinuousOn g' (Set.Icc cA cB) :=
    hH'_cont.sub (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
  have hg'_mono : MonotoneOn g' (Set.Icc cA cB) := by
    refine monotoneOn_Icc_of_hasDerivAt_nonneg_off_finset K hg'_cont ?_
    intro x hx hxK
    obtain ⟨hd, hL2⟩ := hC2 x hx hxK
    refine ⟨H'' x - L2, ?_, sub_nonneg.mpr hL2⟩
    have hp : HasDerivAt (fun x => H' cM + L2 * (x - cM)) L2 x :=
      ((hasDerivAt_const x (H' cM)).add (((hasDerivAt_id x).sub_const cM).const_mul L2)).congr_deriv (by ring)
    exact hd.sub hp
  have hg'_cM : g' cM = 0 := by dsimp [g']; ring
  let g : ℝ → ℝ := fun x => H x - (H cM + H' cM * (x - cM) + (L2 / 2) * (x - cM) ^ 2)
  have hg_cM : g cM = 0 := by dsimp [g]; ring
  have hg_cont : ContinuousOn g (Set.Icc cA cB) :=
    hH_cont.sub
      ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)))
  have hg_deriv : ∀ x ∈ Set.Ioo cA cB, HasDerivAt g (g' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y => y - cM) 1 x := (hasDerivAt_id x).sub_const cM
    have h2 : HasDerivAt (fun y => H cM + H' cM * (y - cM) + (L2 / 2) * (y - cM) ^ 2)
        (H' cM + L2 * (x - cM)) x :=
      (((hasDerivAt_const x (H cM)).add (h1.const_mul (H' cM))).add
        ((h1.pow 2).const_mul (L2 / 2))).congr_deriv (by ring)
    exact (hH_deriv x hx).sub h2
  suffices h0 : 0 ≤ g c by
    dsimp [g] at h0; linarith
  rcases le_total cM c with hle | hle
  · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
      (hg_cont.mono (Set.Icc_subset_Icc hcM_mem.1 hc_mem.2))
      (fun x hx _ => by
        have hxIoo : x ∈ Set.Ioo cA cB := ⟨lt_of_le_of_lt hcM_mem.1 hx.1, lt_of_lt_of_le hx.2 hc_mem.2⟩
        refine ⟨g' x, hg_deriv x hxIoo, ?_⟩
        rw [← hg'_cM]
        exact hg'_mono hcM_mem ⟨hxIoo.1.le, hxIoo.2.le⟩ hx.1.le)
    linarith
  · have h := le_of_hasDerivAt_nonneg_off_finset ∅ hle
      (hg_cont.neg.mono (Set.Icc_subset_Icc hc_mem.1 hcM_mem.2))
      (fun x hx _ => by
        have hxIoo : x ∈ Set.Ioo cA cB := ⟨lt_of_le_of_lt hc_mem.1 hx.1, lt_of_lt_of_le hx.2 hcM_mem.2⟩
        refine ⟨-g' x, (hg_deriv x hxIoo).neg, ?_⟩
        have hle' := hg'_mono ⟨hxIoo.1.le, hxIoo.2.le⟩ hcM_mem hx.2.le
        linarith)
    simp only [Pi.neg_apply] at h
    linarith

end

end YuHalf.Profile

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuHalf.Cert.Check3Eval`: Check 3 Pure-Core Verifier (`n ≤ 3` Base Cases & `n = 4` `b₄` Bound)

Pure Lean 4 core (`YuHalf.Cert.KernelEval` and `YuHalf.Cert.ProfileEval` only — zero Mathlib imports,
zero external data). Implements `check3All : Bool`, matching `run_check3()` in
`refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 1475–1611):
* **3a (`checkMono3Base`)**: Enumerates all 256 truth tables `mask < 256` on `{0, 1}³`, verifies
  exact counts (`2` constants, `3` dictators, `15` strict non-constant non-dictators), and for each of
  the 15 strict functions certifies `√(y(d) · z(d)) - S_iso(k / 8) ≥ 2221670 / 100000000 > 0`
  uniformly across all 64 contiguous rational intervals partitioning `d ∈ [0, 1/20]`.
* **3b (`checkMono4B4`)**: Enumerates all monotone truth tables on `{0, 1}⁴` as pairs `(lo8, hi8)` of
  monotone `{0, 1}³` truth tables with `lo8 ≤ hi8` bitwise (verifying count `= 168`), and checks
  `∑_{b=0}^3 Inf_b(h) ≤ b₄(2 E[h] - 1)` (scaled by `8`, i.e., `totDiff ≤ min(12, 18 - |2 k4 - 16|, 4 min(k4, 16 - k4))`).
-/

namespace YuHalf.Cert.Check3Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval

/-! ## Bitwise Truth-Table Helpers on `{0, 1}³` and `{0, 1}⁴` -/

def bitAt (mask x : Nat) : Nat :=
  Nat.land (Nat.shiftRight mask x) 1

def popcount3Bits (v : Nat) : Nat :=
  Nat.add (Nat.land v 1)
    (Nat.add (Nat.land (Nat.shiftRight v 1) 1) (Nat.land (Nat.shiftRight v 2) 1))

def checkMono3Pair (mask u : Nat) : Nat → Bool
  | 0 => true
  | v + 1 =>
    let okUV :=
      bsel (Nat.beq (Nat.land u v) u)
        (bsel (Nat.blt (bitAt mask v) (bitAt mask u)) false true)
        true
    band okUV (checkMono3Pair mask u v)

def checkMono3Row (mask : Nat) : Nat → Bool
  | 0 => true
  | u + 1 => band (checkMono3Pair mask u 8) (checkMono3Row mask u)

/-- `true` iff `mask < 256` defines a monotone Boolean function on `{0, 1}³`. -/
def isMono3 (mask : Nat) : Bool :=
  checkMono3Row mask 8

def popcount8Loop (mask : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => Nat.add (bitAt mask x) (popcount8Loop mask x)

def popcount8 (mask : Nat) : Nat :=
  popcount8Loop mask 8

def isDict3 (mask : Nat) : Bool :=
  bor (Nat.beq mask 0xAA) (bor (Nat.beq mask 0xCC) (Nat.beq mask 0xF0))

def dualMaskLoop (mask : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 =>
    let b := Nat.sub 1 (bitAt mask (Nat.sub 7 x))
    Nat.add (Nat.shiftLeft b x) (dualMaskLoop mask x)

def dualMask3 (mask : Nat) : Nat :=
  dualMaskLoop mask 8

/-! ## Cancellation-Free Vertex Evaluator `G((T_ρ f)(x)) / s(d)` on `d_iv ⊆ [0, 1/20]` -/

def countDiffLoop (mask bx x : Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, acc => acc
  | y + 1, (c1, c2, c3) =>
    let acc' :=
      bsel (Nat.beq (bitAt mask y) bx) (c1, c2, c3)
        (let hd := popcount3Bits (Nat.xor x y)
         bsel (Nat.beq hd 1) (Nat.add c1 1, c2, c3)
           (bsel (Nat.beq hd 2) (c1, Nat.add c2 1, c3)
             (bsel (Nat.beq hd 3) (c1, c2, Nat.add c3 1) (c1, c2, c3))))
    countDiffLoop mask bx x y acc'

def evalGVertexOverS (mask x : Nat) (dIv : B) : B :=
  let bx := bitAt mask x
  let (c1, c2, c3) := countDiffLoop mask bx x 8 (0, 0, 0)
  let om := B.sub B.one dIv
  let bc1 := B.ofInt (Int.ofNat c1)
  let bc2 := B.ofInt (Int.ofNat c2)
  let bc3 := B.ofInt (Int.ofNat c3)
  let q := B.add (B.mul bc1 (B.sq om))
    (B.add (B.mul bc2 (B.mul dIv om)) (B.mul bc3 (B.sq dIv)))
  let sd := B.sqrtNonneg dIv
  let sDen := B.mul B.two (B.sub B.one (B.div sd (B.add B.one (B.sqrt om))))
  bsel (Nat.beq bx 1)
    (bsel (Nat.blt 0 c1)
      (let sqQ := B.sqrt q
       let tArg := B.mul sd sqQ
       B.div (B.mul sqQ (gtildeVal tArg)) sDen)
      (let q2 := B.add (B.mul bc2 om) (B.mul bc3 dIv)
       let sqQ2 := B.sqrtNonneg q2
       B.div (B.mul (B.mul sd sqQ2) (gtildeVal (B.mul dIv sqQ2))) sDen))
    (let tArg := B.sqrtNonneg (B.mul dIv q)
     B.div (B.mul (B.mul sd q) (B.sub fourL (B.mul tArg (psiVal tArg)))) sDen)

def sumVerticesLoop (mask : Nat) (dIv : B) : Nat → B → B
  | 0, acc => acc
  | x + 1, acc => sumVerticesLoop mask dIv x (B.add acc (evalGVertexOverS mask x dIv))

def avgGOverS (mask : Nat) (dIv : B) : B :=
  B.div (sumVerticesLoop mask dIv 8 B.zero) B.eight

/-! ## 3a. All 64 Contiguous `d`-Intervals in `[0, 1/20]` (`[0, 160/3200]`) -/

def dIntervalAt (idx : Nat) : B :=
  bsel (Nat.blt idx 16)
    (B.hull (B.ofRat (Int.ofNat idx) 3200) (B.ofRat (Int.ofNat (Nat.add idx 1)) 3200))
    (let j := Nat.sub idx 16
     let lo := Nat.add 16 (Nat.mul 3 j)
     let hi := Nat.add 16 (Nat.mul 3 (Nat.add j 1))
     B.hull (B.ofRat (Int.ofNat lo) 3200) (B.ofRat (Int.ofNat hi) 3200))

def minStrictMargin : B := B.ofRat 2221670 100000000

def checkStrictMaskLoop (mask dualM : Nat) (sc : B) : Nat → Bool
  | 0 => true
  | idx + 1 =>
    let dIv := dIntervalAt idx
    let yIv := avgGOverS mask dIv
    let zIv := avgGOverS dualM dIv
    let gap := B.sub (B.sqrt (B.mul yIv zIv)) sc
    band (B.le minStrictMargin gap) (checkStrictMaskLoop mask dualM sc idx)

def collectMono3Loop : Nat → List Nat → List Nat
  | 0, acc => acc
  | m + 1, acc =>
    collectMono3Loop m (bsel (isMono3 m) (m :: acc) acc)

def mono3List : List Nat := collectMono3Loop 256 []

def checkMono3List : List Nat → Nat → Nat → Nat → Bool
  | [], nC, nD, nS =>
    band (Nat.beq nC 2) (band (Nat.beq nD 3) (Nat.beq nS 15))
  | mask :: rest, nC, nD, nS =>
    let k := popcount8 mask
    bsel (bor (Nat.beq k 0) (Nat.beq k 8))
      (checkMono3List rest (Nat.add nC 1) nD nS)
      (bsel (isDict3 mask)
        (checkMono3List rest nC (Nat.add nD 1) nS)
        (let sc := SValPt (B.ofRat (Int.ofNat k) 8)
         let dualM := dualMask3 mask
         band (checkStrictMaskLoop mask dualM sc 64)
           (checkMono3List rest nC nD (Nat.add nS 1))))

def checkMono3Base : Bool :=
  band (Nat.beq mono3List.length 20) (checkMono3List mono3List 0 0 0)

/-! ## 3b. All 168 Monotone `n = 4` Truth Tables for `b₄` Influence Bound -/

def totDiff3 (mask : Nat) : Nat :=
  let d0 := popcount8 (Nat.xor (Nat.land mask 0x55) (Nat.land (Nat.shiftRight mask 1) 0x55))
  let d1 := popcount8 (Nat.xor (Nat.land mask 0x33) (Nat.land (Nat.shiftRight mask 2) 0x33))
  let d2 := popcount8 (Nat.xor (Nat.land mask 0x0F) (Nat.land (Nat.shiftRight mask 4) 0x0F))
  Nat.add d0 (Nat.add d1 d2)

def b4Bound32 (k4 : Nat) : Nat :=
  let twoK := Nat.mul 2 k4
  let absDiff := Nat.add (Nat.sub twoK 16) (Nat.sub 16 twoK)
  let bMid := Nat.sub 18 absDiff
  let bEnd := Nat.mul 4 (B.natMin k4 (Nat.sub 16 k4))
  B.natMin 12 (B.natMin bMid bEnd)

def checkMono4Inner (lo8 kLo dLo : Nat) : List Nat → Nat → Bool × Nat
  | [], cnt => (true, cnt)
  | hi8 :: rest, cnt =>
    bsel (Nat.beq (Nat.land lo8 hi8) lo8)
      (let kHi := popcount8 hi8
       let dHi := totDiff3 hi8
       let d3 := Nat.sub kHi kLo
       let tot := Nat.add (Nat.add dLo dHi) d3
       let bnd := b4Bound32 (Nat.add kLo kHi)
       let okHere := bsel (Nat.blt bnd tot) false true
       let (okRest, cnt') := checkMono4Inner lo8 kLo dLo rest (Nat.add cnt 1)
       (band okHere okRest, cnt'))
      (checkMono4Inner lo8 kLo dLo rest cnt)

def checkMono4Outer (allM3 : List Nat) : List Nat → Nat → Bool
  | [], cnt => Nat.beq cnt 168
  | lo8 :: rest, cnt =>
    let (okRow, cnt') := checkMono4Inner lo8 (popcount8 lo8) (totDiff3 lo8) allM3 cnt
    band okRow (checkMono4Outer allM3 rest cnt')

def checkMono4B4 : Bool :=
  checkMono4Outer mono3List mono3List 0

/-- Master Check 3 certificate predicate (`n ≤ 3` base cases + `n = 4` `b₄` bound). -/
def check3All : Bool :=
  band checkMono3Base checkMono4B4

theorem check3All_true : check3All = true := by decide +kernel

end YuHalf.Cert.Check3Eval


