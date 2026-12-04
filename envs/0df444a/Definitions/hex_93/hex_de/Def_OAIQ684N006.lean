-- Prove2me | Definitions.hex_93.hex_de.Def_OAIQ684N006
-- name    : OAIQ684N006
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:24:39.765419+00:00
-- url     : https://prove2.me/theorems/93de115d-d6e7-5cba-a586-1b484eed980b
-- title:
--   Definitions bundle OAIQ684N006 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1217 declarations of OpenAI's Lean: 560 definitions, 24 inductive types or structures, 5 instances and 628 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Atoll.bank`, `OAI.Computability.IntegerMultiplication.Atoll.board`, `OAI.Computability.IntegerMultiplication.Atoll.bridgeT`, `OAI.Computability.IntegerMultiplication.Atoll.coat`, `OAI.Computability.IntegerMultiplication.Atoll.coatB`, `OAI.Computability.IntegerMultiplication.Atoll.column`, `OAI.Computability.IntegerMultiplication.Atoll.curve`, `OAI.Computability.IntegerMultiplication.Atoll.digitCoat`, `OAI.Computability.IntegerMultiplication.Atoll.drawer`, `OAI.Computability.IntegerMultiplication.Atoll.firstLayout`, `OAI.Computability.IntegerMultiplication.Atoll.flag`, `OAI.Computability.IntegerMultiplication.Atoll.flange`, `OAI.Computability.IntegerMultiplication.Atoll.follow`, `OAI.Computability.IntegerMultiplication.Atoll.followB`, `OAI.Computability.IntegerMultiplication.Atoll.hull`, `OAI.Computability.IntegerMultiplication.Atoll.lastLayout`, `OAI.Computability.IntegerMultiplication.Atoll.leading`, `OAI.Computability.IntegerMultiplication.Atoll.leanValue`, `OAI.Computability.IntegerMultiplication.Atoll.longT`, `OAI.Computability.IntegerMultiplication.Atoll.new_v`, `OAI.Computability.IntegerMultiplication.Atoll.old`, `OAI.Computability.IntegerMultiplication.Atoll.orderMW`, `OAI.Computability.IntegerMultiplication.Atoll.present`, `OAI.Computability.IntegerMultiplication.Atoll.rowBit`, `OAI.Computability.IntegerMultiplication.Atoll.slide`, `OAI.Computability.IntegerMultiplication.Atoll.smoke`, `OAI.Computability.IntegerMultiplication.Atoll.splash`, `OAI.Computability.IntegerMultiplication.Atoll.stage`, `OAI.Computability.IntegerMultiplication.Atoll.tip`, `OAI.Computability.IntegerMultiplication.Atoll.trailing`, `OAI.Computability.IntegerMultiplication.Atoll.window`, `OAI.Computability.IntegerMultiplication.Atoll.x1`, `OAI.Computability.IntegerMultiplication.Atoll.xA`, `OAI.Computability.IntegerMultiplication.Atoll.xB`, `OAI.Computability.IntegerMultiplication.Axon.E`, `OAI.Computability.IntegerMultiplication.Axon.Mb`, `OAI.Computability.IntegerMultiplication.Axon.R`, `OAI.Computability.IntegerMultiplication.Axon.Scr`, `OAI.Computability.IntegerMultiplication.Axon.beyond`, `OAI.Computability.IntegerMultiplication.Axon.branch` and 544 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Atoll_Braid`, `IntegerMultiplication_Atoll_Cord`, `IntegerMultiplication_Atoll_Dye`, `IntegerMultiplication_Atoll_Ensemble`, `IntegerMultiplication_Atoll_Gramme`, `IntegerMultiplication_Atoll_Opera`, `IntegerMultiplication_Atoll_Port`, `IntegerMultiplication_Atoll_Rank`, `IntegerMultiplication_Atoll_Shift`, `IntegerMultiplication_Atoll_Shuffle`, `IntegerMultiplication_Atoll_Squall`, `IntegerMultiplication_Axon_Count`, `IntegerMultiplication_Axon_Factor`, `IntegerMultiplication_Axon_Rad`, `IntegerMultiplication_Axon_Tuple`, `IntegerMultiplication_Binary`, `IntegerMultiplication_Birch_Shell`, `IntegerMultiplication_Bits_Multiply`, `IntegerMultiplication_Brief_Blot`, `IntegerMultiplication_Brief_Curve`, `IntegerMultiplication_Brief_Fraction`, `IntegerMultiplication_Brief_Launch`, `IntegerMultiplication_Brief_Mantissa`, `IntegerMultiplication_Brief_News`, `IntegerMultiplication_Brief_Plan`, `IntegerMultiplication_Brief_Signed`, `IntegerMultiplication_Bureau_Remark`, `IntegerMultiplication_Bureau_Sure`, `IntegerMultiplication_Bureau_Tour`, `IntegerMultiplication_Cap_Convolve`, `IntegerMultiplication_Cap_Harmony`, `IntegerMultiplication_Cap_Inverse`, `IntegerMultiplication_Cap_Mix`, `IntegerMultiplication_Cap_Straw`, `IntegerMultiplication_Carry_Figure`, `IntegerMultiplication_Code_Altitude`, `IntegerMultiplication_Code_Padding`, `IntegerMultiplication_Compass_Idle`, `IntegerMultiplication_Compass_Screen`, `IntegerMultiplication_Cone_Banner`, `IntegerMultiplication_Cone_Brigade`, `IntegerMultiplication_Cone_Emit`, `IntegerMultiplication_Cone_Loop`, `IntegerMultiplication_Cone_Pipe`, `IntegerMultiplication_Cone_Rows`, `IntegerMultiplication_Cone_Stroke`, `IntegerMultiplication_Curtain_Choice`, `IntegerMultiplication_Curtain_Flux`, `IntegerMultiplication_Curtain_Lace`, `IntegerMultiplication_Curtain_Reflection`, `IntegerMultiplication_Dune_Mask`, `IntegerMultiplication_Earth_Fire`, `IntegerMultiplication_Earth_Half`, `IntegerMultiplication_Echo_Global`, `IntegerMultiplication_Echo_Pad`, `IntegerMultiplication_Echo_Sample`, `IntegerMultiplication_Echo_Shade`, `IntegerMultiplication_Echo_Stability`, `IntegerMultiplication_Fourier_Bounds`, `IntegerMultiplication_Fourier_Coefficient`, `IntegerMultiplication_Fourier_CosTail`, `IntegerMultiplication_Fourier_Index`, `IntegerMultiplication_Fourier_Line`, `IntegerMultiplication_Fourier_Mixer`, `IntegerMultiplication_Fourier_Nearest`, `IntegerMultiplication_Fourier_Phase`, `IntegerMultiplication_Fourier_Recover`, `IntegerMultiplication_Fourier_Residual`, `IntegerMultiplication_Fourier_RestoreTable`, `IntegerMultiplication_Fourier_Truncate`, `IntegerMultiplication_Fourier_Window`, `IntegerMultiplication_Garden_Hay`, `IntegerMultiplication_Grid_Bond`, `IntegerMultiplication_Grid_Comp`, `IntegerMultiplication_Grid_Estimate`, `IntegerMultiplication_Grid_Faith`, `IntegerMultiplication_Grid_Moon`, `IntegerMultiplication_Grid_Signs`, `IntegerMultiplication_Grid_Stage`, `IntegerMultiplication_Grid_Tax`, `IntegerMultiplication_Grid_Value`, `IntegerMultiplication_Halo_Color`, `IntegerMultiplication_Halo_Diagram`, `IntegerMultiplication_Halo_Group`, `IntegerMultiplication_Halo_Lyric`, `IntegerMultiplication_Halo_Minor`, `IntegerMultiplication_Halo_Strand`, `IntegerMultiplication_Haze_Padding`, `IntegerMultiplication_Hook_Compass`, `IntegerMultiplication_Hook_Drive`, `IntegerMultiplication_Hook_Epos`, `IntegerMultiplication_Hook_Frequency`, `IntegerMultiplication_Hook_Gather`, `IntegerMultiplication_Hook_Gloss`, `IntegerMultiplication_Hook_Inlet`, `IntegerMultiplication_Hook_Pulse`, `IntegerMultiplication_Hook_Swap`, `IntegerMultiplication_Hook_Tell`, `IntegerMultiplication_Larch_Split`, `IntegerMultiplication_Larch_Stroke`, `IntegerMultiplication_Loom_Canal`, `IntegerMultiplication_Loom_Concert`, `IntegerMultiplication_Loom_Cube`, `IntegerMultiplication_Loom_Graduate`, `IntegerMultiplication_Loom_Horizon`, `IntegerMultiplication_Loom_Image`, `IntegerMultiplication_Loom_Priority`, `IntegerMultiplication_Loom_Rotor`, `IntegerMultiplication_Loom_Shuttling`, `IntegerMultiplication_Loom_Skein`, `IntegerMultiplication_Loom_Slot`, `IntegerMultiplication_Loom_Tracks`, `IntegerMultiplication_Moira_Crest`, `IntegerMultiplication_Moira_Cube`, `IntegerMultiplication_Moira_Equipo`, `IntegerMultiplication_Moira_Sage`, `IntegerMultiplication_Moira_Sheet`, `IntegerMultiplication_Morse_Alex`, `IntegerMultiplication_Morse_Buckle`, `IntegerMultiplication_Morse_Canon`, `IntegerMultiplication_Morse_Catalogue`, `IntegerMultiplication_Morse_Club`, `IntegerMultiplication_Morse_Opus`, `IntegerMultiplication_Morse_Pilot`, `IntegerMultiplication_Morse_Tablet`, `IntegerMultiplication_Morse_Valve`, `IntegerMultiplication_Net_Bank`, `IntegerMultiplication_Net_Butter`, `IntegerMultiplication_Net_NetworkBasic`, `IntegerMultiplication_Net_Scalar`, `IntegerMultiplication_Net_Schedule`, `IntegerMultiplication_Net_Special`, `IntegerMultiplication_Net_Spectrum`, `IntegerMultiplication_Net_Triple`, `IntegerMultiplication_Net_Weight`, `IntegerMultiplication_Olive_Axis`, `IntegerMultiplication_Olive_Grove`, `IntegerMultiplication_Olive_Header`, `IntegerMultiplication_Olive_Market`, `IntegerMultiplication_Olive_Pawn`, `IntegerMultiplication_Olive_Roll`, `IntegerMultiplication_Olive_Roses`, `IntegerMultiplication_Olive_Static`, `IntegerMultiplication_Olive_Step`, `IntegerMultiplication_Packed_Rank`, `IntegerMultiplication_Packed_Tower`, `IntegerMultiplication_Param_Axis`, `IntegerMultiplication_Param_Costs`, `IntegerMultiplication_Param_Cut`, `IntegerMultiplication_Param_Progression`, `IntegerMultiplication_Param_Shape`, `IntegerMultiplication_Param_Space`, `IntegerMultiplication_Param_Spacing`, `IntegerMultiplication_Param_Wage`, `IntegerMultiplication_Phase_Align`, `IntegerMultiplication_Phase_Dawn`, `IntegerMultiplication_Phase_Guild`, `IntegerMultiplication_Phase_Moment`, `IntegerMultiplication_Phase_Rig`, `IntegerMultiplication_Phase_Room`, `IntegerMultiplication_Phase_Stamp`, `IntegerMultiplication_Phase_Uturn`, `IntegerMultiplication_Phase_Wing`, `IntegerMultiplication_Rivulet_Market`, `IntegerMultiplication_Rivulet_Menu`, `IntegerMultiplication_Rivulet_Order`, `IntegerMultiplication_Rivulet_Pass`, `IntegerMultiplication_Scale_Deeds`, `IntegerMultiplication_Scale_Hoard`, `IntegerMultiplication_Scale_Season`, `IntegerMultiplication_Scale_Stars`, `IntegerMultiplication_Short`, `IntegerMultiplication_Spindle_Frame`, `IntegerMultiplication_Spindle_Parcel`, `IntegerMultiplication_Spindle_Power`, `IntegerMultiplication_Spindle_Rate`, `IntegerMultiplication_Spindle_Silver`, `IntegerMultiplication_Staff_Tabs`, `IntegerMultiplication_Strip_Cars`, `IntegerMultiplication_Strip_Dims`, `IntegerMultiplication_Strip_Fat`, `IntegerMultiplication_Strip_Fleet`, `IntegerMultiplication_Strip_Halo`, `IntegerMultiplication_Strip_Header`, `IntegerMultiplication_Strip_Lens`, `IntegerMultiplication_Strip_Mask`, `IntegerMultiplication_Strip_Narrow`, `IntegerMultiplication_Strip_Rails`, `IntegerMultiplication_Strip_Relay`, `IntegerMultiplication_Thin_Edge`, `IntegerMultiplication_Thin_Exchange`, `IntegerMultiplication_Thin_Flight`, `IntegerMultiplication_Thin_Mirror`, `IntegerMultiplication_Thin_Rank`, `IntegerMultiplication_Thin_Rift`, `IntegerMultiplication_Thin_Wisp`, `IntegerMultiplication_Well_Along`, `IntegerMultiplication_Well_Mist`, `IntegerMultiplication_Well_Stretch`, `IntegerMultiplication_Winds`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N000` and `OAIQ684N001` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N011`, `OAIQ684N012`, `OAIQ684N013`, `OAIQ684N014` and `OAIQ684N016`; the statements `OAI_Computability_NearSquareRoot_PhaseStream_indexed_rel_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_Prepared_adjoint_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_scaleByImaginary_error_q684` and `OAI_Computability_NearSquareRoot_ProductMatrixLayers_execute_q684`; the proofs of `OAI_Computability_NearSquareRoot_PhaseStream_indexed_rel_q684`, `OAI_Computability_NearSquareRoot_PhaseTable_scaleByImaginary_error_q684` and `OAI_Computability_NearSquareRoot_ProductMatrixLayers_execute_q684`.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory at commit 3344da5

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.PowersetCard
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_cb.hex_08.Def_OAIQ684N000
import Definitions.hex_41.hex_4d.Def_OAIQ684N001

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Phase
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fourier.wrap_phase
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open scoped BigOperators Real
open Complex

theorem cos_cis (a : ℝ) :
    ((Real.cos (π*a) : ℝ) : ℂ) = (cis (a/2)+cis (-a/2))/2 := by
  unfold cis
  have h : a/2*(2*π) = π*a := by ring
  have g : -a/2*(2*π) = -(π*a) := by ring
  rw [h,g,ofReal_neg,exp_mul_I,exp_mul_I,cos_neg,sin_neg, ofReal_cos]
  ring

theorem cis_pow (a : ℝ) (i : ℕ) : (cis a)^i = cis (i*a) := by
  induction i with
  | zero => simp
  | succ i hi => rw [pow_succ,Nat.cast_add_one,add_mul,cis_add,one_mul,hi]

theorem phase_add (n) (i j : ℤ) :
    phase n (i+j)=phase n i*phase n j := by rw [phase, Int.cast_add, add_div,cis_add]; rfl

theorem phase_pow (n : ℕ) (i : ℤ) (j : ℕ) :
    phase n i ^ j = phase n (i*j) := by
  rw [phase,cis_pow,phase,Int.cast_mul,Int.cast_natCast]
  congr 1
  ring

/-- Character cancellation, with integer condition. -/
theorem sum_phase (n : ℕ) [NeZero n] (i : ℤ) :
    ∑ k : Fin n, phase n (i*(k.val : ℕ)) = if (n:ℤ)∣i then ↑n else 0 := by
  split
  · next h =>
    obtain ⟨x,h⟩ := h
    have e (k : Fin n) : phase n (i*(k.val : ℕ))=1 := by
      rw [phase_eq_one, h, mul_assoc]
      exact dvd_mul_right _ _
    simp [e]
  · next h =>
    simp_rw [← phase_pow, Fin.sum_univ_eq_sum_range (fun k => phase n i ^ k)]
    refine (mul_right_injective₀ (show phase n i-1≠0 from sub_ne_zero.mpr (by simpa [phase_eq_one] using h))) ?_
    beta_reduce
    rw [mul_comm (phase n i - 1), geom_sum_mul, phase_pow, phase_divides, mul_zero, sub_self]

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Index
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.win_bound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
variable (n : ℕ) [NeZero n]

theorem wrap_eq (i j : ℤ) : wrap n i = wrap n j ↔ i ≡ j [ZMOD (n:ℤ)] :=
  ⟨fun h => by simpa [Int.ModEq] using congrArg rep h, fun h => by
    have e : rep (wrap n i)=rep (wrap n j) := by simpa [Int.ModEq] using h
    exact Fin.ext (Int.natCast_inj.mp e)⟩

theorem phase_congr {i j : ℤ} (h : wrap n i=wrap n j) : phase n i=phase n j := by
  rw [phase_inj]
  exact Int.modEq_iff_dvd.mp ((wrap_eq n j i).mp h.symm)

theorem wrap_add (x : Spot n) (i j : ℤ) :
    wrap n (rep (wrap n (rep x+i))+j)=wrap n (rep x+(i+j)) := by
  rw [wrap_eq,rep_wrap]
  have e : (rep x+i)%(n : ℤ) ≡ rep x+i [ZMOD (n : ℤ)] := by simp [Int.ModEq]
  simpa [add_assoc] using e.add_right j

theorem wrap_mul (i j : ℤ) :
    wrap n (rep (wrap n i)*j) = wrap n (i*j) := by
  rw [wrap_eq, rep_wrap]
  have e : i%(n : ℤ) ≡ i [ZMOD (n:ℤ)] := by simp [Int.ModEq]
  exact e.mul_right j

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Window
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Fourier.coef_nonneg
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A window with finite Fourier expansion
-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open scoped BigOperators Real
open Finset Complex

theorem unoff_offset (D r : ℕ) : unoff D (offset D r)=r := by simp [offset,unoff]

theorem sum_offset {X : Type*} [AddCommMonoid X] (f : ℤ → X) (D : ℕ) :
    (∑ i ∈ range (2*D+1), f (offset D i)) = ∑ i ∈ rad D, f i :=
  Finset.sum_bij' (fun i _ => offset D i) (fun i _ => unoff D i)
    (by simp [offset]; omega)
    (by simp [unoff]; omega)
    (fun i _ => unoff_offset D i)
    (by simp [offset,unoff]; omega)
    (by simp)

theorem window_phase (D n : ℕ) (i : ℤ) :
    (window D n i : ℂ) = ∑ r ∈ rad D, (coef D r : ℂ) * phase n (r*i) := by
  unfold window
  push_cast
  -- target Complex.cos rather than coerced?
  have he := cos_cis ((i:ℝ)/n)
  push_cast at he
  rw [he,div_pow,add_pow,← sum_offset (fun r => (coef D r : ℂ)*phase n (r*i))]
  simp only [pow_two_D,div_eq_mul_inv, sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  have hm : offset D r ∈ rad D := by simp [offset]; simp at hr; omega
  rw [mul_assoc (cis _ ^ r)] -- actually regroup want mul then cis
  rw [cis_pow,cis_pow, coef,ite_eq_left hm,unoff_offset]
  push_cast
  rw [← mul_assoc, ← cis_add]
  have ha : phase n (offset D r * i) =
    cis ((r:ℝ)*((i:ℝ)/(n:ℝ)/2)+ ((2*D-r:ℕ):ℝ)*(-((i:ℝ)/n)/2)) := by
    unfold phase
    congr 1
    rw [twoD_sub _ _ hr]
    simp only [Int.cast_mul, offset, Int.cast_sub, Int.cast_natCast]
    ring
  rw [ha]
  ring_nf

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Line
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.coef_nonneg _root_.OAI.Computability.IntegerMultiplication.Fourier.iter_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.win_bound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open scoped BigOperators
open Finset

/- We use *unnormalized*, negative-sign transforms, but allow an integer frequency factor
q, so the opposite transform is available too. -/
noncomputable def dft (n : ℕ) (q : ℤ) (f : Arr n ℂ) (x : Spot n) : ℂ :=
  ∑ j : Spot n, phase n (-q*rep x*rep j) * f j

/-- expansion, with a full finite window. -/
noncomputable def grow (s t : ℕ) (D : ℕ) (f : Arr s ℂ) (k : Spot t) : ℂ :=
  ∑ j : Spot s, (window D (s*t) ((t : ℤ)*rep j-(s:ℤ)*rep k) : ℂ)*f j

variable {s t : ℕ} [NeZero s] [NeZero t]

theorem phase_pull (b : ℤ) (j : Spot s) (k : Spot t) :
    phase (s*t) (b*((t:ℤ)*rep j-(s:ℤ)*rep k)) =
      phase s (b*rep j)*phase t (-(b*rep k)) := by
  have hs : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  have ht : (t:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne t)
  unfold phase
  rw [← cis_add]
  congr 1
  push_cast
  field_simp <;> ring

-- Compute the inner sum over target k when extracting one frequency.
theorem k_sum (b : ℤ) (x : Spot t) (j : Spot s) :
    ∑ k : Spot t, (phase t ((s:ℤ)*rep x*rep k) * phase (s*t) (b*((t:ℤ)*rep j-(s:ℤ)*rep k))) =
      if (t:ℤ) ∣ (s:ℤ)*rep x-b
      then (t:ℂ)*phase s (b*rep j) else 0 := by
  have e (k : Spot t) : phase t ((s:ℤ)*rep x*rep k) *
      phase (s*t) (b*((t:ℤ)*rep j-(s:ℤ)*rep k)) =
        phase s (b*rep j) * phase t (((s:ℤ)*rep x-b)*rep k) := by
    rw [phase_pull b j k,sub_mul,sub_eq_add_neg,phase_add]
    ring
  simp_rw [e, ← mul_sum]
  change _ * (∑ k : Fin t, phase t (_ * (k.val : ℕ))) = _
  rw [sum_phase]
  split <;> ring

omit [NeZero t] in
/-- Coefficient switches at wrap. Uses no coprimality yet. -/
theorem j_sum {b z : ℤ} {x : Spot t} (e : b=(s:ℤ)*rep x-(t:ℤ)*z)
    (f : Arr s ℂ) :
    (∑ j : Spot s, phase s (b*rep j) * f j) = dft s t f (wrap s z) := by
  unfold dft
  apply sum_congr rfl
  intro j _
  rw [e, sub_mul, sub_eq_add_neg, phase_add]
  have eh : phase s ((s:ℤ) * rep x * rep j)=1 := by
    rw [phase_eq_one,mul_assoc]
    exact dvd_mul_right _ _
  rw [eh,one_mul]
  congr 1
  apply phase_congr
  have hh := wrap_mul s z (-((t:ℤ)*rep j))
  rw [show -(↑t * z * rep j) = z * -(↑t * rep j) by ring,
      show -(t:ℤ) * rep (wrap s z) * rep j = rep (wrap s z) * -(↑t * rep j) by ring,
      hh]

/-- Direct identity indexed by binomial offsets b. No sign-chirps or synthetic-ring
normalizations are hidden in it. -/
theorem grow_dft (D : ℕ) (f : Arr s ℂ) (x : Spot t) :
    dft t (-(s:ℤ)) (grow s t D f) x =
      ∑ b ∈ (rad D).filter (fun b => (t:ℤ)∣(s:ℤ)*rep x-b),
        (t:ℂ) * (coef D b : ℂ) * dft s t f (wrap s (((s:ℤ)*rep x-b)/t)) := by
  unfold dft grow
  simp_rw [neg_neg, mul_sum, window_phase, sum_mul, mul_sum]
  -- shape of circulations
  rw [sum_comm]
  -- lhs order j,k,r; want r,j,k
  simp_rw [sum_comm (s := (@univ (Spot t) _)) (t := rad D)]
  rw [sum_comm (s := (@univ (Spot s) _)) (t := rad D)]
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  conv_lhs =>
    arg 2; ext j; arg 2; ext k
    rw [show phase t ((s:ℤ)*rep x*rep k)
      * ((coef D b : ℂ)*phase (s*t) (b*((t:ℤ)*rep j-(s:ℤ)*rep k))*f j) =
      ((phase t ((s:ℤ)*rep x*rep k)*phase (s*t) (b*((t:ℤ)*rep j-(s:ℤ)*rep k)))
         * ((coef D b : ℂ)*f j)) by ring]
  simp_rw [← sum_mul, k_sum]
  split
  · next h =>
--    simp only [h, ↓reduceIte]
    let z := ((s:ℤ)*rep x-b)/t
    have he := Int.ediv_mul_cancel h
    have e : b=(s:ℤ)*rep x - (t:ℤ)*z := by unfold z; rw [mul_comm (t:ℤ), he]; ring
    rw [← mul_sum]
    change (∑ j : Spot s, _) =
      (t:ℂ)*_ * dft s t f (wrap s z)
    rw [← j_sum e, mul_sum]
    apply sum_congr rfl
    intros
    ring
  · next h => simp

/-- The selected-line form: when a row y is supplied with any k near t*y/s
(within D/s, here), its mixing is a short finite matrix indexed by shifts off y.
D/s is generally large; quantitative estimates will ask for the nearer threshold. -/
theorem selected_grow_dft (D : ℕ) (f : Arr s ℂ) (x : Spot t) (y : Spot s) (δ : ℤ)
    (hx : (s:ℤ)*rep x=(t:ℤ)*rep y+δ)
    (hb : δ∈rad D) :
    dft t (-(s:ℤ)) (grow s t D f) x =
      ∑ l ∈ rad (2*D),
        (t:ℂ) * (coef D (δ - (t:ℤ)*l) : ℂ) * dft s t f (wrap s (rep y+l)) := by
  let U := (rad (2*D)).filter (fun l => δ-(t:ℤ)*l ∈ rad D)
  let V := (rad D).filter (fun b => (t:ℤ) ∣ (s:ℤ)*rep x-b)
  let wp (b : ℤ) (z : Spot s) := (t:ℂ) * (coef D b : ℂ) * dft s t f z
  rw [grow_dft]
  have he : (∑ l ∈ U, wp (δ-(t:ℤ)*l) (wrap s (rep y+l))) =
      ∑ l ∈ rad (2*D), wp (δ-(t:ℤ)*l) (wrap s (rep y+l)) := by
    simp only [U,sum_filter]
    apply sum_congr rfl
    intro l _
    split
    · rfl
    · next h => simp only [wp,coef,ite_eq_right h,Complex.ofReal_zero,mul_zero,zero_mul]
  change (∑ b ∈ V, wp b _) = (∑ l ∈ rad (2*D), wp _ _)
  rw [← he]
  symm
  have ht : (0:ℤ)<t := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  apply sum_bij (fun l _ => δ-(t:ℤ)*l)
  · intro l hl
    simp only [U, mem_filter] at hl
    have eq : (s:ℤ)*rep x-(δ-(t:ℤ)*l)=(t:ℤ)*(rep y+l) := by rw [hx]; ring
    simp [V, -mem_rad, hl.2,eq]
  · intro l _ j _ h
    apply mul_left_cancel₀ ht.ne'
    linarith
  · intro b hb'
    simp only [V, mem_filter] at hb'
    have h : (t:ℤ) ∣ δ-b := by
      obtain ⟨z,hz⟩ := hb'.2
      use z-rep y
      rw [mul_sub,← hz,hx]
      ring
    obtain ⟨l,hl⟩ := h
    have bq : δ-(t:ℤ)*l=b := by linarith
    have hm : l ∈ rad (2*D) := by
      have e := mem_rad.mp hb'.1
      have g := mem_rad.mp hb
      rw [mem_rad]
      push_cast
      constructor <;> nlinarith
    exact ⟨l,mem_filter.mpr ⟨hm,bq.symm ▸ hb'.1⟩,bq⟩
  · intro l _
    dsimp only [wp]
    rw [hx, show (t:ℤ)*rep y+δ-(δ- (t:ℤ)*l) = (t:ℤ)*(rep y+l) by ring,
      Int.mul_ediv_cancel_left _ ht.ne']

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Bounds
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.iter_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.win_bound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Pointwise ("max") norms, often without the need to pack together maxima. -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset

variable {n : ℕ} {B : ℝ} {f g : Arr n ℂ}

theorem dft_bound (q : ℤ) (h : Bound f B) :
    Bound (dft n q f) (n*B) := by
  intro i
  unfold dft
  calc
    _ ≤ ∑ _j : Spot n, B := norm_sum_le_of_le _ (fun j _ => by simp [h j])
    _ = _ := by simp

theorem dft_gap (q : ℤ) (h : Gap f g B) :
    Gap (dft n q f) (dft n q g) (n*B) := by
  have e := dft_bound q (f := fun x => f x-g x) h
  intro i
  unfold dft
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact e i

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_CosTail
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.win_bound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real

theorem window_period (n : ℕ) [NeZero n] (i k : ℤ) (D : ℕ) :
    window D n (i+k*n) = window D n i := by
  apply Complex.ofReal_injective
  simp only [window_phase]
  refine sum_congr rfl ?_
  intro r _
  rw [mul_add,← mul_assoc r k,phase_add,phase_divides,mul_one]

theorem window_decay {n : ℕ} [NeZero n] {i : ℤ} (h : 2*|i|≤(n:ℤ)) (D : ℕ) :
    |window D n i| ≤ Real.exp (-4*(D:ℝ)*(((i:ℤ):ℝ)/n)^2) := by
  have hn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let x : ℝ := i/(n:ℝ)
  have hh : |x|≤ 1/2 := by
    dsimp [x]
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    have e : 2*|(i:ℝ)|≤(n:ℝ) := by exact_mod_cast h
    linarith
  have he := cos_sq_le hh
  change |Real.cos (π*x)^(2*D)| ≤ Real.exp (-4*↑D*x^2)
  rw [pow_mul, abs_of_nonneg (pow_nonneg (sq_nonneg _) _),
    show (-4 : ℝ)*D*x^2=(D:ℝ)*(-(4*x^2)) by ring,
    Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) he _

variable {s t : ℕ} [NeZero s] [NeZero t]

/-- At row k choose y as center. -/
noncomputable def around (s L : ℕ) [NeZero s] (y : ℤ) : Finset (Spot s) :=
  (rad L).image fun i => wrap s (y+i)

theorem extreme (D L : ℕ) (j : Spot s) (k : Spot t) (y δ : ℤ)
    (hy : (s:ℤ)*rep k = t*y+δ) (hδ : |δ|≤(t:ℤ)) (hj : j∉around s L y) :
    |window D (s*t) ((t:ℤ)*rep j - s*rep k)| ≤
    Real.exp (-(4:ℝ)*D*(L:ℕ)^2/(s:ℕ)^2) := by
  have hn : 0<t := Nat.pos_of_ne_zero (NeZero.ne t)
  have hp : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  obtain ⟨z,u,he,hm⟩ := represent_near (s*t) ((t:ℤ)*rep j - s*rep k)
  -- its small representative is still a non-covered j shift.
  let v : ℤ := rep j - y - u*s
  have h : z=t*v-δ := by
    dsimp [v]
    simp only [Nat.cast_mul] at he
    rw [hy] at he
    linarith
  have hmem : v∉rad L := by
    intro e
    have hrot : wrap s (y+v)=j := by
      dsimp [v]
      refine Eq.trans ?_ (wrap_rep s j)
      rw [wrap_eq, Int.modEq_iff_dvd]
      exact ⟨u,by ring⟩
    exact hj (mem_image.mpr ⟨v,e,hrot⟩)
  have ht : (L:ℤ) < |v| := by
    by_contra! eq
    exact hmem (mem_rad.mpr (abs_le.mp eq))
  have hw : (↑t:ℤ) * ↑L ≤ |z| := by
    have e := abs_add_le (z:ℤ) δ
    rw [show z+δ=t*v by omega, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)] at e
    have ha : |v| ≥ (L:ℤ)+1 := by omega
    have hb : 0<(t:ℤ) := by exact_mod_cast hn
    nlinarith
  rw [he,window_period]
  have hh := (window_decay (n := s*t) hm D)
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  -- cast
  have hs : 0<(s:ℝ) := by exact_mod_cast hp
  have hu : 0<(t:ℝ) := by exact_mod_cast hn
  have hz : (t:ℝ)*L≤|(z:ℝ)| := by exact_mod_cast hw
  rw [Nat.cast_mul]
  have hq : ((L:ℝ)/s)^2≤((z:ℝ)/((s:ℝ)*t))^2 := by
    rw [← sq_abs ((z:ℝ)/((s:ℝ)*t)), abs_div,abs_of_pos (by positivity : 0<(s:ℝ)*t)]
    apply pow_le_pow_left₀ (by positivity)
    field_simp
    simpa [mul_comm] using hz
  have hh : (0:ℝ)≤4*D := by positivity
  have hmu := mul_le_mul_of_nonneg_left hq hh
  rw [div_pow] at hmu
  rw [show -(4:ℝ)*D*↑L^2/↑s^2= -(4*D*(↑L^2/↑s^2)) by ring,
    show -(4:ℝ)*D*(↑z/(↑s*↑t))^2 = -(4*D*(↑z/(↑s*↑t))^2) by ring]
  exact neg_le_neg hmu

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Nearest
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
variable (s t : ℕ) [NeZero s] [NeZero t]

theorem pick_lt {s t : ℕ} [NeZero s] (h : s≤t) (y : Spot s) :
    pickRaw s t y < t := by
  rw [pickRaw, Nat.div_lt_iff_lt_mul]
  have e : 2*t*y.val+2*t≤2*t*s := by
    have ht : y.val+1 ≤ s := y.isLt
    nlinarith only [Nat.mul_le_mul_left (2*t) ht]
  nlinarith [show s>0 from Nat.pos_of_ne_zero (NeZero.ne s)]
  have := Nat.pos_of_ne_zero (NeZero.ne s); omega

noncomputable def pick (h : s≤t) (y : Spot s) : Spot t := ⟨pickRaw s t y,pick_lt h y⟩

omit [NeZero t] in
theorem delta_small (y : Spot s) : 2*|delta s t y| ≤ (s:ℤ) := by
  unfold delta pickRaw rep
  zify
  have hs : s>0 := Nat.pos_of_ne_zero (NeZero.ne s)
  have hn : 2*s>0 := by omega
  let m := 2*t*y.val+s
  have hh : m/(2*s)*(2*s) ≤ m := Nat.div_mul_le_self _ _
  have hm : m < (m/(2*s)+1)*(2*s) := by
    have e := Nat.mod_add_div m (2*s)
    have u := Nat.mod_lt m hn
    rw [Nat.add_mul,Nat.mul_comm (m/(2*s))] -- inspect
    omega
  zify at hh hm
  dsimp only [m] at *
  -- cast quotient left in goal not push
  have eq (z : ℤ) : 2*|z| = |2*z| := by rw [abs_mul]; rfl
  rw [eq]
  push_cast at hh hm
  apply abs_le.mpr
  constructor <;> nlinarith

/-- For expansion we take the floor location (ties are immaterial). -/
noncomputable def floorSample (k : Spot t) : ℕ := s*k.val/t

theorem floor_lt (k : Spot t) : floorSample s t k < s :=
  (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne t))).mpr
    (Nat.mul_lt_mul_of_pos_left k.isLt (Nat.pos_of_ne_zero (NeZero.ne s)))

omit [NeZero s] in
theorem floor_spec (k : Spot t) :
    ∃ δ : ℤ, (s:ℤ)*rep k = t*(floorSample s t k)+δ ∧ |δ|≤(t:ℤ) := by
  refine ⟨((s*k.val%t:ℕ):ℤ),?_,?_⟩
  · unfold floorSample rep
    exact_mod_cast ((by have := Nat.mod_add_div (s*k.val) t; omega) :
      s*k.val=t*(s*k.val/t)+(s*k.val%t))
  · rw [abs_of_nonneg (by exact_mod_cast Nat.zero_le _)]
    exact_mod_cast (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne t))).le

theorem inj_near (y : ℤ) {L : ℕ} (h : 2*L < s) :
    Set.InjOn (fun i : ℤ => wrap s (y+i)) (IntegerMultiplication.Fourier.rad L : Set ℤ) := by
  intro a ha b hb e
  have hz := Int.modEq_iff_dvd.mp ((wrap_eq s _ _).mp e)
  rcases lt_trichotomy a b with hq|hq|hq
  · exfalso
    have he := Int.le_of_dvd (show 0 < _ from by omega) hz
    rw [Finset.mem_coe,mem_rad] at ha hb
    omega
  · exact hq
  · exfalso
    have he' := Int.modEq_iff_dvd.mp ((wrap_eq s _ _).mp e.symm)
    have he := Int.le_of_dvd (show 0 < _ from by omega) he'
    rw [Finset.mem_coe,mem_rad] at ha hb
    omega

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Coefficient
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real

theorem coef_pos {D i} (hi : i∈rad D) : 0 < coef D i := by
  rw [coef, ite_eq_left hi]
  apply div_pos _ (by positivity)
  exact_mod_cast Nat.choose_pos (k := unoff D i) (n := 2*D)
    (by rw [unoff]; have e := mem_rad.mp hi; omega)

theorem coef_neg (D i) : coef D (-i)=coef D i := by
  unfold coef
  split
  · next e =>
    have h : i∈rad D := by simp at e ⊢; omega
    rw [ite_eq_left h]
    congr 2
    have hh := mem_rad.mp h
    rw [show unoff D (-i)=2*D-unoff D i by unfold unoff; omega,
      Nat.choose_symm (by unfold unoff; omega)]
  · next e =>
    rw [ite_eq_right (by simp at e ⊢; omega)]

theorem coef_abs (D i) : coef D (i.natAbs : ℤ) = coef D i := by
  rw [Int.natCast_natAbs]
  rcases le_or_gt 0 i with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, coef_neg]

theorem coef_zero' (D : ℕ) :
    coef D 0 = (((2*D).choose D:ℕ):ℝ)/4^D := by simp [coef,unoff]

theorem coef_le_center (D i) : coef D i ≤ coef D 0 := by
  rw [coef_zero']
  unfold coef
  split
  · gcongr
    simpa using Nat.choose_le_middle (unoff D i) (2*D)
  · positivity

theorem coef_sum (D : ℕ) : ∑ i ∈ rad D, coef D i = 1 := by
  have h := (window_phase D 1 0).symm
  have e : ∑ i ∈ rad D, ((coef D i : ℝ):ℂ)=1 := by simpa [phase,window] using h
  apply Complex.ofReal_injective
  push_cast
  exact e

@[simp]
theorem rad_card (D : ℕ) : (rad D).card = 2*D+1 := by rw [rad,Int.card_Icc]; omega

theorem center_lower (D : ℕ) : 1 / (2 * (D:ℝ)+1) ≤ coef D 0 := by
  have h : ∑ i ∈ rad D, coef D i ≤ ∑ _i ∈ rad D, coef D 0 :=
    sum_le_sum fun i _ => coef_le_center D i
  simp only [coef_sum, sum_const,rad_card,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The ratio between consecutive coefficients on the right side, with scale
cancellation already done. -/
theorem coef_step {D i : ℕ} (h : i < D) :
    coef D (↑(i+1:ℕ)) =
    coef D (↑(i:ℕ)) * (1-(2*i+1:ℝ)/(D+i+1)) := by
  have he := Nat.choose_succ_right_eq (2*D) (D+i)
  have e : ((((2*D).choose (D+i+1)):ℕ):ℝ)*(D+i+1) =
    ((((2*D).choose (D+i)):ℕ):ℝ)*(D-i) := by
    have h' : (((2*D).choose (D+i+1)*(D+i+1):ℕ):ℝ)=(((2*D).choose (D+i)*(2*D-(D+i)):ℕ):ℝ) := congrArg Nat.cast he
    rw [show 2*D-(D+i)=D-i by omega] at h'
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one,Nat.cast_sub (by omega : i≤D)] at h'
    exact h'
  have u : (↑i : ℤ)∈rad D := by simp; omega
  have v : (↑(i+1:ℕ) : ℤ)∈rad D := by simp; omega
  have hb (j : ℕ) : unoff D (j:ℤ)=D+j := by unfold unoff; omega
  rw [coef,coef,ite_eq_left u,ite_eq_left v,hb,hb,← Nat.add_assoc] -- grouping?
  field_simp
  linarith

/-- The upper ratio bound. -/
theorem step_up (D i : ℕ) (h : i < D) :
    coef D (↑(i+1:ℕ)) ≤
    coef D (i:ℤ)* Real.exp (-(2*i+1:ℝ)/(2*D)) := by
  rw [coef_step h]
  refine mul_le_mul_of_nonneg_left ?_ (coef_nonneg ..)
  have h₁ : (2*i+1:ℝ)/(2*D) ≤ (2*i+1:ℝ)/(D+i+1) := by
    gcongr; first | positivity |
      (have e : (i:ℝ)+1≤D := by exact_mod_cast Nat.succ_le_of_lt h
       linarith)
  have h₂ := Real.add_one_le_exp (-(2*i+1:ℝ)/(2*D))
  simp only [neg_div] at h₂ ⊢
  linarith

theorem coef_right_bound (D a b : ℕ) (ha : a ≤ b) :
    coef D (b:ℤ) ≤
    coef D (a:ℤ)*Real.exp (-((b:ℝ)^2-(a:ℝ)^2)/(2*D)) := by
  by_cases hb : D < b
  · conv_lhs => unfold coef; rw [ite_eq_right (by simp; omega)]
    exact mul_nonneg (coef_nonneg ..) (Real.exp_pos _).le
  push Not at hb
  induction b with
  | zero =>
    have e : a=0 := by omega
    subst a; simp
  | succ b ih =>
    by_cases e : a=b+1
    · subst a
      simp
    have hk := (step_up D b (by omega : b<D)).trans <|
      mul_le_mul_of_nonneg_right (ih (by omega) (by omega)) (Real.exp_pos _).le
    rw [mul_assoc, ← Real.exp_add] at hk
    have ep : -(↑b^2-(a:ℝ)^2)/(2*D) + -(2*b+1:ℝ)/(2*D)
      = -(((↑(b+1:ℕ):ℝ))^2-(a:ℝ)^2)/(2*D) := by push_cast <;> ring
    rwa [ep] at hk

theorem coef_ratio_bound {D : ℕ} {b i : ℤ} (h : |i| ≤ |b|) (hi : i∈rad D) :
    coef D b / coef D i ≤ Real.exp (-((b:ℝ)^2-(i:ℝ)^2)/(2*D)) := by
  have hn (j : ℤ) : (j.natAbs:ℝ)=|(j:ℝ)| := by
    have e : (j.natAbs:ℝ)=((↑j.natAbs:ℤ):ℝ) := (Int.cast_natCast j.natAbs).symm
    rw [e,Int.natCast_natAbs, Int.cast_abs]
  have hk := coef_right_bound D i.natAbs b.natAbs (by exact_mod_cast
    (show (i.natAbs:ℤ) ≤ b.natAbs from by simpa only [Int.natCast_natAbs] using h))
  rw [coef_abs,coef_abs,hn,hn,sq_abs,sq_abs] at hk
  rw [div_le_iff₀ (coef_pos hi)]
  simpa [mul_comm] using hk


theorem step_dn (D i : ℕ) (h : 4*(i+1) ≤ D) :
    coef D (i:ℤ)* Real.exp (-(2*(2*i+1:ℝ)/D)) ≤ coef D (↑(i+1:ℕ)) := by
  have he : i<D := by omega
  rw [coef_step he]
  apply mul_le_mul_of_nonneg_left _ (coef_nonneg _ _)
  have hp : (0:ℝ)<D := by exact_mod_cast (by omega : 0<D)
  have e : 4*((i:ℝ)+1) ≤ D := by exact_mod_cast h
  have hh : (2*(i:ℝ)+1)/D ≤ 2⁻¹ := by rw [div_le_iff₀ hp]; norm_num <;> linarith
  have hz := exp_trick (by positivity) hh
  have hh' : (2*(i:ℝ)+1)/(D+i+1) ≤ (2*(i:ℝ)+1)/D :=
    div_le_div_of_nonneg_left (by positivity) hp (by linarith [show 0 ≤ (i:ℝ) by positivity])
  rw [show 2*(2*i+1:ℝ)/↑D = 2*((2*i+1:ℝ)/D) by ring]
  linarith

theorem near_coef_lower {b D : ℕ} (h : 4*b ≤ D) :
    (coef D 0)*Real.exp (-(2*(b:ℝ)^2)/D) ≤ coef D (b:ℤ) := by
  induction b with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ, show -(2*((i:ℝ)+1)^2)/(D:ℝ) =
      -(2*(i:ℝ)^2)/D+ -(2*(2*i+1:ℝ)/D) by ring, Real.exp_add, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.exp_pos _).le).trans (step_dn D i h)

/-- Together with the central lower bound, this controls reciprocal table size. -/
theorem coef_lower {i : ℤ} {D : ℕ} (h : 4*|i|≤ (D:ℤ)) :
    Real.exp (-(2*(i:ℝ)^2)/D)/(2*D+1) ≤ coef D i := by
  have hm := near_coef_lower (b := i.natAbs) (D := D)
    (by exact_mod_cast (show (4:ℤ)*(i.natAbs:ℤ) ≤ (D:ℤ) from by rwa [Int.natCast_natAbs]))
  have e : (i.natAbs:ℝ)=((↑i.natAbs:ℤ):ℝ) := (Int.cast_natCast i.natAbs).symm
  rw [coef_abs,e,Int.natCast_natAbs,Int.cast_abs,sq_abs] at hm
  refine le_trans (b := 1/(2*D+1)*(Real.exp (-(2*(i:ℝ)^2)/↑D))) (le_of_eq (by ring)) ?_
  exact (mul_le_mul_of_nonneg_right (center_lower D) (Real.exp_pos _).le).trans hm

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Residual
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real

theorem ratio_shift {s t D : ℕ} {delta j : ℤ} {q R : ℝ}
    (hδ : delta∈rad D) (_hR : 0≤R) (hD : R*(D:ℝ)≤(s:ℝ)^2)
    (hn : 0<D) (hq : 0≤q)
    (hs : q*(s:ℝ)^2 ≤ ((delta:ℝ)-(t:ℝ)*j)^2-(delta:ℝ)^2) :
    ratio t D delta j ≤ Real.exp (-(q*R)/2) := by
  have he : ((delta:ℝ))^2 ≤ (((delta-(t:ℤ)*j:ℤ):ℝ))^2 := by
    push_cast
    have hx : 0 ≤ q*(s:ℝ)^2 := mul_nonneg hq (sq_nonneg _)
    linarith
  have ha : ((delta:ℤ))^2 ≤ (delta-t*j)^2 := by exact_mod_cast he
  have hab : |delta| ≤ |delta- (t:ℤ)*j| := by
    by_contra! hz
    have h := (sq_lt_sq).mpr hz
    omega
  have h := coef_ratio_bound hab hδ
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hd : (0:ℝ)<D := by exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hD hq]

/-- Uniform bound from the gap. m=|j|. -/
theorem gap_ratio {s t D : ℕ} {delta j : ℤ} {g R : ℝ}
    (hg : 1≤g) (hδ : delta ∈ rad D)
    (ht : (1+1/g)*(s:ℝ)≤(t:ℝ))
    (hb : |(delta:ℝ)|≤(s:ℝ)/2)
    (hR : 0≤R) (hD : R*(D:ℝ)≤(s:ℝ)^2)
    (hn : 0<D) (hj : j≠0) :
    ratio t D delta j ≤ Real.exp (-((|(j:ℝ)|^2/g)*R)/2) := by
  apply ratio_shift hδ hR hD hn (div_nonneg (sq_nonneg _) (by linarith))
  rw [show |(j:ℝ)|^2/g*(s:ℝ)^2=(s:ℝ)^2*|(j:ℝ)|^2/g by ring]
  apply all_separation (by positivity) hg ht rfl _ hb
  exact_mod_cast (show (1:ℤ) ≤ |j| from (abs_pos.mpr hj))

/-- Quadratic suppression for residuals off the nearest neighbors. -/
theorem far_ratio {s t D : ℕ} {delta j : ℤ} {R : ℝ}
    (hδ : delta ∈ rad D) (ht : s≤t)
    (hb : |(delta:ℝ)|≤(s:ℝ)/2)
    (hR : 0≤R) (hD : R*(D:ℝ)≤(s:ℝ)^2)
    (hn : 0<D) (hj : 2≤|j|) :
    ratio t D delta j ≤ Real.exp (-(|(j:ℝ)|^2*R)/4) := by
  rw [show -(|(j:ℝ)|^2*R)/4= -((|(j:ℝ)|^2/2)*R)/2 by ring]
  apply ratio_shift hδ hR hD hn (by positivity)
  rw [show |(j:ℝ)|^2/2*(s:ℝ)^2=(s:ℝ)^2*|(j:ℝ)|^2/2 by ring]
  exact far_separation (by positivity) (by exact_mod_cast ht) hb rfl (by exact_mod_cast hj)

theorem int_gt_rad {x : ℤ} {i J : ℕ} (he : i ≤ J) (h : x ∉ rad J) :
    (i:ℤ) < |x| := by
  simp only [mem_rad,not_and_or] at h
  have := abs_le (a:=x) (b:=(i:ℤ))
  omega

/-- Weight bound for any tail index. Use this simply with the term count to suppress
the whole far tail, choosing J large enough (but still a small power of precision).
-/
theorem tail_ratio {s t D J : ℕ} {delta j : ℤ} {R : ℝ}
    (hδ : delta ∈ rad D) (ht : s≤t)
    (hb : |(delta:ℝ)|≤(s:ℝ)/2)
    (hR : 0≤R) (hD : R*(D:ℝ)≤(s:ℝ)^2)
    (hn : 0<D) (hJ : 1≤ J) (hj : j∉rad J) :
    ratio t D delta j ≤ Real.exp (-((J:ℝ)^2*R)/4) := by
  have e : (2:ℤ)≤|j| := int_gt_rad hJ hj -- 1< abs
  have hm := far_ratio hδ ht hb hR hD hn e
  refine hm.trans (Real.exp_le_exp.mpr ?_)
  have he := int_gt_rad (le_refl J) hj
  have hh : (J:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast he.le
  have : (J:ℝ)^2*R ≤ |(j:ℝ)|^2*R := by gcongr
  linarith

/-- Weight sum at the near neighbors (excluding the central), in a form allowing complex
or kernel truncation via domain subsets. -/
theorem near_ratio {s t D J : ℕ} {delta : ℤ} {g R : ℝ} (l : Finset ℤ)
    (hg : 1≤g) (hδ : delta ∈ rad D) (ht : (1+1/g)*(s:ℝ)≤(t:ℝ))
    (hb : |(delta:ℝ)|≤(s:ℝ)/2)
    (hR : 0≤R) (hD : R*(D:ℝ)≤(s:ℝ)^2)
    (hn : 0<D) (hj : l ⊆ rad J) (hz : (0:ℤ)∉l) :
    ∑ j ∈ l, ratio t D delta j ≤ (2*(J:ℝ)+1)*Real.exp (-((1/g)*R)/2) := by
  let b := Real.exp (-((1/g)*R)/2)
  have he : ∑ j ∈ l, ratio t D delta j ≤ ∑ _j ∈ l, b := by
    refine sum_le_sum fun j e => ?_
    have hh : j ≠ 0 := fun h => hz (h ▸ e)
    refine (gap_ratio hg hδ ht hb hR hD hn hh).trans (Real.exp_le_exp.mpr ?_)
    have hw : 1≤|(j:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |j| from (abs_pos.mpr hh))
    have hq : 1 / g * R ≤ |(j:ℝ)|^2/g * R := by
      rw [show (1:ℝ)/g=1^2/g by simp]
      gcongr
    linarith
  simp only [sum_const,nsmul_eq_mul] at he
  refine he.trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hq := card_le_card hj
  rw [rad_card] at hq
  exact_mod_cast hq

/-- Reciprocal table bound. Require d-band width exponent R not too big and choose D within
a factor 2 of division by it. -/
theorem center_ratio_bound {s D : ℕ} {delta : ℤ} {R : ℝ}
    (ha : 4*|delta|≤(D:ℤ)) (hb : |(delta:ℝ)|≤(s:ℝ)/2)
    (_hR : 0≤R) (hD : (s:ℝ)^2≤2*R*D) (h : 0<D) :
    1/coef D delta ≤ (2*D+1)*Real.exp R := by
  have hδ : delta∈rad D := mem_rad.mpr (abs_le.mp (by linarith [abs_nonneg delta]))
  have hh := coef_lower ha
  have hd : 0 < (D:ℝ) := by exact_mod_cast h
  have he : Real.exp (-R)≤Real.exp (-(2*(delta:ℝ)^2)/D) := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hd]
    have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hb'
    nlinarith
  have hq : (0:ℝ)<2*D+1 := by positivity
  rw [div_le_iff₀ hq] at hh
  rw [div_le_iff₀ (coef_pos hδ)]
  rw [Real.exp_neg] at he
  have hmul : Real.exp R * (Real.exp R)⁻¹ = 1 := by exact mul_inv_cancel₀ (Real.exp_pos _).ne'
  nlinarith [mul_le_mul_of_nonneg_left (he.trans hh) (Real.exp_pos R).le]

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Truncate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.iter_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real

variable {s t : ℕ} [NeZero s] [NeZero t]

noncomputable def nextSample (k : Spot t) (l : ℤ) : Spot s :=
  wrap s ((floorSample s t k : ℤ)+l)

noncomputable def sample (s t : ℕ) [NeZero s] (D L : ℕ) (f : Arr s ℂ) (k : Spot t) : ℂ :=
  ∑ l ∈ rad L, win D k (nextSample k l : Spot s)*f (nextSample k l)
-- fix typo

omit [NeZero t] in
theorem gather {D L : ℕ} (h : 2*L < s) (f : Arr s ℂ) (k : Spot t) :
    sample s t D L f k =
    ∑ j ∈ around s L (floorSample s t k), win D k j * f j := by
  rw [around, sum_image (inj_near s _ h)]
  rfl

theorem sample_gap_grow (D L : ℕ) (hsize : 2*L < s) {f : Arr s ℂ}
    {B : ℝ} (h : Bound f B) (e : 0≤B) :
    Gap (sample s t D L f) (grow s t D f) ((s:ℝ)*Real.exp (-(4:ℝ)*D*(L:ℕ)^2/(s:ℕ)^2)*B) := by
  apply Gap.symm
  intro k
  let y : ℤ := floorSample s t k
  let R₀ := around s L y
  let S := (@univ (Spot s) _) \ R₀
  have hh := sum_sdiff (subset_univ R₀) (f := fun j : Spot s => win D k j * f j)
  rw [gather hsize]
  change ‖(∑ j : Spot s, win D k j*f j)-(∑ j ∈ R₀, win D k j * f j)‖ ≤ _
  rw [← hh,add_sub_cancel_right]
  apply Bound.weight (s := S) (w := win D k) (j := id) h e
  -- tails small: center floor
  obtain ⟨δ,hy,hδ⟩ := floor_spec s t k
  let X := Real.exp (-(4:ℝ)*D*(L:ℕ)^2/(s:ℕ)^2)
  have h := sum_le_sum (g := fun _ => X) fun j (hj : j∈S) =>
    show ‖win D k (j:Spot s)‖≤X from by
      simpa [win,X] using extreme D L j k y δ hy hδ (Finset.mem_sdiff.mp hj).2
  simp only [sum_const, nsmul_eq_mul] at h
  have b : S.card ≤ s := by
    calc
      _ ≤ Fintype.card (Spot s) := card_le_univ _
      _ = _ := Fintype.card_fin s
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast b) (Real.exp_pos _).le)

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Mixer
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real
variable {s t : ℕ} [NeZero s] [NeZero t]

noncomputable def pickDiv (e : s ≤ t) (D : ℕ) (w : Arr t ℂ) (x : Spot s) : ℂ :=
  w (pick s t e x) / ((t:ℂ)*(coef D (delta s t x) : ℂ))

noncomputable def nhood (L : ℕ) := (rad L).erase 0

theorem diag {D : ℕ} (h : s≤t) (hd : s≤D) (f : Arr s ℂ) :
    pickDiv h D (dft t (-(s:ℤ)) (grow s t D f)) =
      dft s t f + off t D (nhood (2*D)) (dft s t f) := by
  funext y
  let δ := delta s t y
  let x := pick s t h y
  have he : (s:ℤ)*rep x=(t:ℤ)*rep y+δ := by
    dsimp [x, δ, delta, pick, rep]
    omega
  have hh : δ∈rad D := by
    have hm := delta_small s t y
    change 2*|δ|≤(s:ℤ) at hm
    simp
    exact abs_le.mp (show |δ|≤ (D:ℤ) by linarith [show (s:ℤ)≤(D:ℤ) from by exact_mod_cast hd, abs_nonneg δ])
  let ep := dft s t f
  change dft t _ _ x / _ = ep y + off t D _ ep y
  rw [selected_grow_dft D f _ _ _ he hh,← Finset.add_sum_erase _ _ (show (0:ℤ) ∈ rad (2*D) by simp)]
  change (_+_) / ((t:ℂ)*↑(coef D δ)) = _
  simp only [mul_zero,sub_zero,add_zero,wrap_rep,add_div,Finset.sum_div,nhood,off]
  congr 1
  · dsimp only [ep]
    field [show (t:ℂ)≠0 from Nat.cast_ne_zero.mpr (NeZero.ne t),
      show (coef D δ:ℂ)≠0 from by exact_mod_cast (coef_pos hh).ne']
  · refine sum_congr rfl ?_
    intro i _
    dsimp only [ratio,ep]
    norm_cast -- inspect
    change _ = (((coef D (δ - (t:ℤ)*i) / coef D δ : ℝ):ℂ) * _)
    push_cast
    field [show (t:ℂ)≠0 from Nat.cast_ne_zero.mpr (NeZero.ne t),
      show (coef D δ:ℂ)≠0 from by exact_mod_cast (coef_pos hh).ne']

omit [NeZero t] in
theorem off_gap {q B : ℝ} {f g : Arr s ℂ} {D : ℕ} {d : Finset ℤ} (hb : ∀ x : Spot s,
    ∑ j ∈ d, ratio t D (IntegerMultiplication.Fourier.delta s t x) j ≤ q) (h : Gap f g B) (e : 0≤B) :
    Gap (off t D d f) (off t D d g) (q*B) := by
  intro i
  exact Gap.of_weight (w:=fun j => (ratio t D (IntegerMultiplication.Fourier.delta s t i) j : ℂ)) h e
    (by simpa [abs_of_nonneg (ratio_nonneg ..)] using hb i) _

omit [NeZero t] in
theorem off_bound {q B : ℝ} {f : Arr s ℂ} {D : ℕ} {d : Finset ℤ} (hb : ∀ x : Spot s,
    ∑ j ∈ d, ratio t D (delta s t x) j ≤ q) (h : Bound f B) (e : 0≤B) :
    Bound (off t D d f) (q*B) := by
  intro i
  exact Bound.weight (w:=fun j => (ratio t D (delta s t i) j : ℂ)) h e
    (by simpa [abs_of_nonneg (ratio_nonneg ..)] using hb i) _

omit [NeZero t] in
/-- For a sufficiently contractive mixer, unrolling the inverse gives a bounded
operator even as k grows. -/
theorem iter_gap {B : ℝ} {f g : Arr s ℂ} {D : ℕ} {d : Finset ℤ} (hb : ∀ x : Spot s,
    ∑ j ∈ d, ratio t D (delta s t x) j ≤ 1/2) (h : Gap f g B) (e : 0≤B) (k : ℕ) :
    Gap (iter t D d f k) (iter t D d g k) (2*B) := by
  induction k with
  | zero => exact h.mono (by linarith)
  | succ k ih =>
    have he := off_gap hb ih (by linarith)
    intro x
    rw [iter,iter,Pi.sub_apply,Pi.sub_apply, show f x-_-(g x-_) =
        (f x-g x) - ((off t D d (iter t D d f k) x)-(off t D d (iter t D d g k) x)) by ring]
    refine (norm_sub_le ..).trans ?_
    have := he x
    have := h x
    linarith

-- last file block uses B for recover input, and condition q,B nonneg
omit [NeZero t] in
/-- Suppose the available data already differs by at most E from the near-neighbor
corruption of v. Iterate k more corrections, starting from error at most B.
Then the inverse loses only a constant factor on E.
-/
theorem solve {D : ℕ} {d : Finset ℤ} {q E B : ℝ} {w v : Arr s ℂ}
    (hq₀ : 0≤q) (hq : q≤1/2)
    (hb : ∀ x : Spot s, ∑ j ∈ d, ratio t D (delta s t x) j≤q)
    (hin : Gap w (v+off t D d v) E) (he : 0≤E)
    (h0 : Gap w v B) (he' : 0≤B) (k : ℕ) :
    Gap (iter t D d w k) v (q^k * B + 2*E) := by
  induction k with
  | zero =>
    exact h0.mono (by simp <;> linarith) -- simp?
  | succ k ih =>
    have hm : 0≤q^k*B := by positivity
    have h := off_gap hb ih (by linarith)
    intro x
    calc
      _ = ‖(w x-(v+off t D d v) x) -
          (off t D d (iter t D d w k) x - off t D d v x)‖ := by
            rw [iter,Pi.sub_apply,Pi.add_apply]; congr 1; ring
      _ ≤ ‖w x-(v+off t D d v) x‖+
          ‖off t D d (iter t D d w k) x - off t D d v x‖ := norm_sub_le ..
      _ ≤ q^(k+1)*B+2*E := by
        have hz := hin x
        have hh := h x
        rw [pow_succ]
        nlinarith

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Recover
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real
variable {s t : ℕ} [NeZero s] [NeZero t]

-- Lipschitz estimate given a uniform lower bound on weight.
theorem pick_gap {B C : ℝ} {D : ℕ} {f g : Arr t ℂ} (e : s≤t) (h : Gap f g B)
    (hc : ∀ i : Spot s, 1/(coef D (delta s t i))≤C) (_hb : 0≤B) (hC : 0≤C) :
    Gap (pickDiv e D f) (pickDiv e D g) (C * B) := by
  intro i
  dsimp only [pickDiv]
  rw [← sub_div,norm_div,norm_mul]
  have hd := coef_nonneg D (delta s t i)
  simp only [Complex.norm_natCast, Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd]
  have ht : 1≤(t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  let X := ‖f (pick s t e i) - g (pick s t e i)‖
  let u := coef D (delta s t i)
  have hX : X≤B := h _
  change X/(t*u:ℝ) ≤ _
  rw [show X/(t*u:ℝ) = (1/(t:ℝ))*(1/u)*X by
    simp [div_eq_mul_inv, mul_comm]]
  apply mul_le_mul _ hX (norm_nonneg _) hC
  calc
    _ ≤ 1*(1/u) := by
      gcongr
      exact div_le_self (by simp) ht
    _ ≤ C := by rw [one_mul]; exact hc i

noncomputable def restore (e : s≤t) (D J k : ℕ) (v : Arr t ℂ) : Arr s ℂ :=
  iter t D (nhood J) (pickDiv e D v) k

theorem restore_gap {X C : ℝ} (e : s≤t) {D J k} {v u : Arr t ℂ} (h : Gap v u X)
    (hb : ∀ i : Spot s, ∑ j ∈ nhood J, ratio t D (delta s t i) j≤1/2)
    (hc : ∀ i : Spot s, 1/(coef D (delta s t i))≤C) (hX : 0≤X) (hC : 0≤C) :
    Gap (restore e D J k v) (restore e D J k u) (2*(C*X)) :=
  iter_gap hb (pick_gap e h hc hX hC) (mul_nonneg hC hX) k

/-- Quantitative identity with parameters describing the off-diagonal decay.
C is the bound on diagonal amplification, q on the J-window mixing, and
r on the remaining tail (one bound for each row in both cases).
No numerical precision yet; all the error here is finite resampling.
-/
theorem line_est (e : s≤t) {k D J L : ℕ} {q r C B : ℝ}
    (hLs : 2*L < s) (hs : s≤D) (hJ : J≤2*D)
    (hq₀ : 0≤q) (hq : q≤1/2) (hC : 0 ≤ C)
    (hr : 0 ≤ r)
    (hc : ∀ i : Spot s, 1/(coef D (delta s t i))≤C)
    (hq' : ∀ i : Spot s, ∑ j ∈ nhood J, ratio t D (delta s t i) j≤q)
    (hr' : ∀ i : Spot s, ∑ j ∈ nhood (2*D) \ nhood J, ratio t D (delta s t i) j ≤ r)
    {f : Arr s ℂ} (h : Bound f B) (he : 0≤B) :
    Gap (restore e D J k (dft t (-(s:ℤ)) (sample s t D L f)))
      (dft s t f)
      (2*(C*(t*((s:ℝ)*Real.exp (-(4:ℝ)*D*(L:ℕ)^2/(s:ℕ)^2)*B)))+
       q^k*((q+r)*((s:ℝ)*B))+2*(r*((s:ℝ)*B))) := by
  let w₁ := dft t (-(s:ℤ)) (sample s t D L f)
  let w := dft t (-(s:ℤ)) (grow s t D f)
  let v := dft s t f
  let d := nhood J
  let u := nhood (2*D)
  have hwd := dft_gap (-(s:ℤ)) (sample_gap_grow (t:=t) D L hLs h he)
  have hqest i := (hq' i).trans hq
  have hE : 0≤ (t:ℝ)*(s*Real.exp (-(4:ℝ)*D*(L:ℕ)^2/(s:ℕ)^2)*B) := by positivity
  have hh := restore_gap (k:=k) e hwd hqest hc hE hC
  have hb := dft_bound (↑t:ℤ) h
  have hpos : 0≤ (s:ℝ)*B := by positivity
  have hrb := off_bound (d := u \ d) hr' hb hpos
  have hds := off_bound hq' hb hpos
  have hpick : pickDiv e D w = v + off t D d v + off t D (u \ d) v := by
    rw [show pickDiv e D w=v+off t D u v from diag e hs _]
    funext x
    simp only [Pi.add_apply,off]
    have hsub : d ⊆ u := by
      intro i hi
      simp only [d,nhood,mem_erase, ne_eq,mem_rad] at hi
      simp only [u,nhood,mem_erase,ne_eq,mem_rad]
      omega
    rw [add_assoc, add_comm (∑ i ∈ d, _), sum_sdiff hsub]
  have hsolve := solve hq₀ hq hq' (v:=v) (w := pickDiv e D w) (E:=r*(s*B))
    (by
      intro i
      rw [hpick, Pi.add_apply, add_sub_cancel_left]
      exact hrb i)
    (by positivity)
    (B := (q+r)*(s*B))
    (by
      intro i
      rw [hpick, Pi.add_apply, Pi.add_apply, add_assoc,add_sub_cancel_left,add_mul]
      exact (norm_add_le ..).trans (add_le_add (hds i) (hrb i)))
    (by positivity)
    k
  rw [add_assoc]
  exact hh.trans hsolve

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_RestoreTable
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier
open Finset Real
variable {s t : ℕ} [NeZero s] [NeZero t]

noncomputable def factor (D : ℕ) (s t : ℕ) (i : Spot s) : ℝ :=
  1 / ((t:ℝ)*coef D (delta s t i))

noncomputable def start (s t D : ℕ) (i j : Spot s) : ℝ :=
  if i=j then factor D s t i else 0

noncomputable def mixTable (t D : ℕ) (l : Finset ℤ) : ℕ → Spot s → Spot s → ℝ
  | 0 => start s t D
  | k+1 => fun i j => start s t D i j -
      ∑ u ∈ l, ratio t D (delta s t i) u * mixTable t D l k (wrap s (rep i+u)) j

omit [NeZero t] in
theorem mixTable_apply (e : s ≤ t) (D : ℕ) (l : Finset ℤ) (w : Arr t ℂ) (k i) :
    iter t D l (pickDiv e D w) k i =
    ∑ j : Spot s, (mixTable t D l k i j : ℂ)*w (pick s t e j) := by
  have eq (i : Spot s) : pickDiv e D w i = ∑ j : Spot s, ((start s t D i j : ℝ):ℂ)*w (pick s t e j) := by
    unfold start pickDiv
    simp only [apply_ite (fun x : ℝ => (x:ℂ)), ite_mul, Complex.ofReal_zero,zero_mul,
      sum_ite_eq, mem_univ,ite_true, if_true,factor,
      div_eq_mul_inv,one_mul]
    push_cast
    apply mul_comm
  induction k generalizing i with
  | zero => exact eq _
  | succ k ih =>
    rw [iter, mixTable,Pi.sub_apply,eq i]
    unfold off
    conv_lhs =>
      arg 2; arg 2; ext j
      rw [ih]
    simp only [mul_sum,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
    push_cast
    rw [sum_comm (s := l)]
    simp only [← mul_assoc,sum_mul]

omit [NeZero t] in
theorem table_near {i j : Spot s} {D} {L} (k) (e :
    mixTable t D (nhood L) k i j ≠ 0) :
    j ∈ around s (k*L) (rep i) := by
  -- induction on band growth; find at least one nonzero summand
  have hz (i : Spot s) (n) : i ∈ around s n (rep i) := by
    unfold around
    exact mem_image.mpr ⟨0,by simp,by simp⟩
  induction k generalizing i with
  | zero =>
    by_cases hi : i=j
    · subst j; exact hz _ _
    · simp [mixTable,start,hi] at e
  | succ k ih =>
    by_cases hi : i=j
    · subst j; exact hz _ _
    · simp only [mixTable,start,ite_eq_right hi,zero_sub, neg_ne_zero] at e
      obtain ⟨u,hu,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
      have hk := ih (i := wrap s (rep i+u)) (right_ne_zero_of_mul he)
      obtain ⟨v,hv,hh⟩ := mem_image.mp hk
      have hh' := wrap_add s i u v
      unfold nhood at hu
      have ha := mem_rad.mp (mem_erase.mp hu).2
      have hb := mem_rad.mp hv
      apply mem_image.mpr
      refine ⟨u+v,?_,?_⟩
      · simp only [mem_rad, add_mul, one_mul,Nat.cast_add]
        constructor <;> omega
      · exact hh'.symm.trans hh

omit [NeZero t] in
theorem restore_short (e : s≤t) (D J k : ℕ) (hk : 2*(k*J) < s) (w : Arr t ℂ) (i) :
    restore e D J k w i = ∑ u ∈ rad (k*J),
      (mixTable t D (nhood J) k i (wrap s (rep i+u)) : ℂ) * w (pick s t e (wrap s (rep i+u))) := by
  rw [restore, mixTable_apply, ← sum_image (f := fun j => (mixTable t D (nhood J) k i j : ℂ)*w (pick s t e j))
    (s := rad (k*J)) (g := fun u => wrap s (rep i+u))]
  · refine (sum_subset (subset_univ (around s _ _)) (fun x _ hx => ?_)).symm
    rw [show mixTable t D (nhood J) k i x = 0 from by_contra fun h => hx (table_near k h)]
    simp
  · exact inj_near s _ hk

omit [NeZero s] in
theorem fac_le {D} {C : ℝ} {i : Spot s} (hc : 1 / coef D (delta s t i) ≤ C) :
    |factor D s t i| ≤ C := by
  let z := coef D (delta s t i)
  have hu : 1 ≤ (t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne t)
  unfold factor
  rw [abs_of_nonneg (show (0:ℝ)≤1 / ((t:ℝ)*coef D (delta s t i)) by
    exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (coef_nonneg ..)))]
  change 1 / ((t:ℝ)*z) ≤ C
  rw [one_div,mul_inv_rev]
  change 1/z ≤ _ at hc
  rw [one_div] at hc
  have he := mul_le_mul_of_nonneg_left (show (t:ℝ)⁻¹ ≤ 1 by simpa using inv_le_one_of_one_le₀ hu) (show 0 ≤ z⁻¹ from by apply inv_nonneg.mpr; exact coef_nonneg ..)
  simpa using he.trans (show z⁻¹*1≤C by simpa using hc)

-- Uniform scalar bound on entries of mixTable.
theorem table_bound {D} {l : Finset ℤ} {C : ℝ} (k) (i j : Spot s)
    (hc : ∀ i : Spot s, 1 / coef D (delta s t i) ≤ C) (he : 0≤C)
    (hd : ∀ i : Spot s, ∑ u ∈ l, ratio t D (delta s t i) u ≤ 1/2) :
    |mixTable t D l k i j| ≤ 2*C := by
  have hs (i : Spot s) : |start s t D i j| ≤ C := by
    unfold start
    split
    · exact fac_le (hc i)
    · simpa
  induction k generalizing i with
  | zero => exact (hs i).trans (by linarith)
  | succ k ih =>
    rw [mixTable]
    apply (abs_sub _ _).trans -- check
    have hsum :
        |∑ u ∈ l, ratio t D (delta s t i) u * mixTable t D l k (wrap s (rep i+u)) j|
        ≤ C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hq : ∀ u ∈ l, |ratio t D (delta s t i) u * mixTable t D l k (wrap s (rep i+u)) j| ≤
          ratio t D (delta s t i) u * (2*C) :=
        fun u _ => by
          rw [abs_mul, abs_of_nonneg (ratio_nonneg _ _ _ _)]
          exact mul_le_mul_of_nonneg_left (ih _) (ratio_nonneg ..)
      apply (sum_le_sum hq).trans
      rw [← sum_mul]
      have hh := mul_le_mul_of_nonneg_right (hd i) (show 0≤2*C by linarith)
      linarith
    linarith [hs i]

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_NetworkBasic
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Linear network semantics. A step transitions all the labels (an edge on each role),
then executes one inclusive update y_w += sum_v coeff w v y_v. Wires absent from the
update have all coefficients zero. Gates and labels are fixed independent of R
(cf. the complex motif executes over a varying finite modulus). -/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net
open Finset

namespace Hop
variable {W L R : Type}

-- inclusive add
variable [Fintype W] [Ring R]

variable {O : Type}

namespace Frames
theorem zero (D : Frames L O R) (l : L) : D.act l 0 = 0 := by
  have q := D.scale l 0 (fun _ => 0)
  simpa [← Pi.zero_def] using q

theorem sum (D : Frames L O R) (l : L) {J : Type} (x : J → O → R) (s : Finset J) :
    D.act l (∑ j ∈ s, x j) = ∑ j ∈ s, D.act l (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.zero l
  | insert e s he ih => rw [Finset.sum_insert he, Finset.sum_insert he, D.add, ih]
end Frames

end Hop

end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Schedule
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.copy_inr _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.copy_pos _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.inj_inr _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Loom.inj_pos _root_.OAI.Computability.IntegerMultiplication.Net.Triple.read_spot
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif
open Finset

namespace Touch
variable {T C R : Type}

variable [Fintype T] [Fintype C] [Ring R]

theorem readAux_add (h : R) (q : T → Aux T C → Amount) (x y : Aux T C → R) :
    readAux h q (x+y)= readAux h q x + readAux h q y := by
  funext t
  simp [readAux, mul_add, Finset.sum_add_distrib]

theorem readAux_negative (h : R) (q : T → Aux T C → Amount) (x : Aux T C → R) :
    readAux h q (-x)= -readAux h q x := by
  funext t
  simp [readAux, Finset.sum_neg_distrib]

end Touch

end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Bank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Motif
variable {T : Type}
variable {C : Type}

namespace Pad
variable {L : Type}

variable [DecidableEq T] [Fintype T] [Fintype C] {R : Type} [Ring R]

/-- Unassemble arbitrary bank array as family of plane inputs and idlers -/
noncomputable def actSeq (j : S) (w : Bank T C → R) (p : Sub T) : View T C R :=
  View.load fun r => w (mixBank j (.inl (p,r)))
noncomputable def sleepSeq (j : S) (w : Bank T C → R) (g : Idler T C j) :=
  w (mixBank j (.inr g))

end Pad
end Net.Motif

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Triple
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.march_len _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Beat.rhythm_len
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net
open Finset Motif
namespace Triple
variable {J : Type} [Fintype J] [DecidableEq J]
omit [Fintype J] in
theorem common_le (a b : Triple J) : common a b ≤ 3 :=
  a.property ▸ card_le_card inter_subset_left

omit [Fintype J] in
theorem bit_near_symm (a b : Triple J) : bit.near a b = bit.near b a := by
  simp [bit, common_symm a b]

end Triple
end Net

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Weight
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
theorem polar (a b : B) :
    digit (a+b) = digit a + digit b + exp2 (a*b) := by revert a b; decide

open Finset Matrix Tensor
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Scalar
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.common _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.kernel_at _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.osc_zero _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Finset
namespace Quarter
variable {R : Type} [CommRing R] (c : Quarter R)
theorem twice (x : R) : c.half*x + c.half*x = x := by rw [← add_mul,c.two,one_mul]
theorem moon : c.ph 2 = -1 := rfl

theorem of_sum {J} (s : Finset J) (k : J → Clock) :
    c.ph (∑ j∈s, k j) = ∏ j∈s, c.ph (k j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx,Finset.prod_insert hx,c.of_add,ih]

theorem shift (x : B) : c.ph (exp2 x) = raySign x := by
  rcases bit_value x with e|e <;> subst x <;> rfl

end Quarter
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Butter
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.common _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.kernel_at _root_.OAI.Computability.IntegerMultiplication.Net.Walsh.osc_zero _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Finset Matrix Tensor Quarter
variable {R : Type} [CommRing R] (c : Quarter R)

noncomputable def Z : Mat B R := Matrix.diagonal Quarter.raySign
noncomputable def X : Mat B R := Matrix.of fun x y => if x = y then 0 else 1
noncomputable def SwapBy (v : B) : Mat B R := Matrix.of fun x y => if y=x+v then 1 else 0
noncomputable def Violet (inv : Bool) := Matrix.diagonal fun x : B =>
  c.ph ((if inv then (-1:Clock) else 1)*digit x)

theorem found : F * (Z : Mat B R) * Fb c = X := by
  ext i j; rcases bit_value i with e|e <;> rcases bit_value j with h|h <;> subst i <;> subst j
  all_goals
    simp (config := {decide:=true}) [F,Fb,Z,X,Matrix.diagonal_apply, Matrix.mul_apply, duo, raySign,c.two]

theorem runBy (v : B) : (SwapBy v : Mat B R) = if v=0 then 1 else X := by
  ext i j
  rcases bit_value v with a|a <;> rcases bit_value i with e|e <;> rcases bit_value j with h|h
  all_goals subst_vars; simp (config := {decide:=true}) [SwapBy,X]

end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Spectrum
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Finset Matrix Tensor Quarter
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R] (c : Quarter R)

theorem through_sep (d : J → B → R) : through c (vec d) =
    mat (fun j => F * Matrix.diagonal (d j) * Fb c) := by
  rw [through,← Tensor.diag,WalshM,WalshI,multiply,multiply]
theorem through_add (d e : Addr J → R) : through c (d+e) = through c d + through c e := by
  unfold through
  rw [show diagonal (d+e) = diagonal d + diagonal e from (Matrix.diagonal_add d e).symm]
  simp only [Matrix.mul_add, Matrix.add_mul]
theorem through_scale (r : R) (d : Addr J → R) : through c (r • d) = r • through c d := by
  simp [through]
-- directly the tensor of swaps on v
omit [DecidableEq J] in
theorem shade_split (v : Addr J) : shade (R:=R) v = mat (fun j => SwapBy (v j)) := by
  ext x y
  unfold shade SwapBy
  simp_rw [app, of_apply, Tensor.prod_indicator (R:=R)]
  simp [funext_iff]

noncomputable def modulate (v : Addr J) : Addr J → R :=
  fun x => raySign (v ⬝ᵥ x)
theorem through_cover (v : Addr J) : through c (modulate v) = shade v := by
  have d : modulate (R:=R) v = Tensor.vec (fun j x => raySign (v j*x)) := by
    funext x
    simp only [modulate, ← c.shift, dotProduct, map_sum, c.of_sum, Tensor.vec]
  rw [d, through_sep, shade_split]
  congr 1
  funext j
  rcases bit_value (v j) with h|h <;> rw [h,runBy]
  · simp [collapse]
  simp
  exact found c

end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Net_Special
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm' _root_.OAI.Computability.IntegerMultiplication.Net.Motif.Halo.finalForm'' _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.orthog _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Kick.pins _root_.OAI.Computability.IntegerMultiplication.Net.Tensor.Notch.pins _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Net.Walsh
open Matrix Tensor Finset Quarter
variable {J R : Type} [Fintype J] [DecidableEq J] [CommRing R] (c : Quarter R)

theorem combine_scale {I A : Type} [Fintype I]
    (c : I → R) (M : I → Mat A R) :
    mat (fun j => c j • M j) = (∏ i, c i) • mat M := by
  ext x y
  simp [mat, Finset.prod_mul_distrib]

noncomputable def swapSignVec (hit : J → Bool) (x : Addr J) : R :=
  ∏ j, if hit j then raySign (x j) else 1
noncomputable def pack (hit : J → Bool) := ∏ j, if hit j then c.i else 1

noncomputable def bow (x : Addr J) : R := c.ph (weight x)

omit [DecidableEq J] in
theorem unnormalize :
    (2 : R)^Fintype.card J • (WalshI (J:=J) c) = WalshM := by
  rw [show (2 : R)^Fintype.card J = ∏ _ : J, (2:R) by simp, WalshI,← combine_scale,WalshM]
  congr 1
  funext
  rw [Fb,smul_smul,c.twice'',one_smul]
end Net.Walsh

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Cars
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I : Type}

theorem unpair {A : I→Type} (s : (i:I)→Series (A i)) (v u : (i:I)→A i→Tree)
    {input : I→Tree} {w : I→ℝ}
    (p : Carries w input (stackRun s fun i => together (v i) (u i))) :
    Carries w input (together (stackRun s v) (stackRun s u)) := by
  apply p.chain
  apply Carries.cheap p.budget p.out
  let f : Sigma A → Tree := fun x => v x.1 x.2
  let g : Sigma A → Tree := fun x => u x.1 x.2
  unfold together stackRun
  simpa only [stackRun,stripe_simple,together,forest_map,f,g] using
    (unzipTrees f g).on (fun x : I => (s x).explore.map (Sigma.mk x))

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Lens
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
/-! Math interface. Lens orders a selected address relative to the
contiguous tape address Ω. Does not by itself encode any complexity assumptions. -/
open Matrix Finset

namespace Optic
variable {A B O I K J L M R : Type}
theorem inside (o : Lens O I K) (e : I ≃ I) (x : O→A) :
    travel (field o e) x = everywhere o (travel e) x := by
  funext w
  obtain ⟨⟨i,k⟩, rfl⟩ := o.symm.surjective w
  simp [travel,everywhere, beamAll,attach,fiber]

variable [Fintype I] [CommRing R]
theorem diag [DecidableEq I] (o : Lens O I K) (p : I→R) (x : O→R) (u) :
    operate o (Matrix.diagonal p) x u = p (o u).1 * x u := by
  have d (i : I) : ∀ (w : I→R), (Matrix.diagonal p *ᵥ w) i = p i*w i :=
    fun _ => diagonal_dotProduct ..
  simp [operate,everywhere,beamAll,attach,d,fiber]
theorem scale (o : Lens O I K) (r : R) (T : Matrix I I R) (x : O→R) :
    operate o (r • T) x = r • operate o T x := by
  funext u
  exact congrFun (Matrix.smul_mulVec _ _ _) _
end Optic
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Dims
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.both_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.enter_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_bridge _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.exit_pair _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.later _root_.OAI.Computability.IntegerMultiplication.Loom.Axis.recover _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.changed _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.endorse _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.enter_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_alter _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.exit_read _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.fetch _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.later _root_.OAI.Computability.IntegerMultiplication.Loom.Slot.recover _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.pieces _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
namespace Dims

theorem room_cat (s t : Tape) : room (s++t)=room s*room t := by simp [room]

end Dims
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Header
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task

namespace Regime
variable {X Y Z : Type*} (r : Regime X)

variable {r}
theorem Small.cooked {w : X→ℝ} (e : ripe (r:=r) w) {a} (h : r.Small a) :
    Carries w r.header a := by
  obtain ⟨b,⟨k,C,u⟩,ht⟩ := h
  obtain ⟨m,N,g⟩ := r.gauge
  obtain ⟨D,d⟩ := e.2 k
  obtain ⟨V,v⟩ := e.2 m
  refine ⟨⟨e.1,b,ht,C*D+1,fun i => ?_⟩, N*V,fun i => ?_⟩
  · calc
     _ ≤ ((C*(r.scale i+1)^k:ℕ):ℝ)+1 := by exact_mod_cast Nat.add_le_add_right (u i) _
     _ ≤ _ := by specialize d i; push_cast at d ⊢; have hh := mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α:=ℝ) C); linarith [e.1 i]
  calc
   _ ≤ ((N*(r.scale i+1)^m:ℕ):ℝ) := by exact_mod_cast g i
   _ ≤ _ := by specialize v i; push_cast at v ⊢; rw [mul_assoc]; gcongr

end Regime
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Fat
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {X : Type*}

variable {r : Regime X} {n l : X→ℕ}
namespace Rip
variable {q f g m x : X→Tree}

theorem right (h : Rip r n l q f) (z : Rip r n l m g) :
    Rip r n l (together g q) (together g f) := by
  obtain ⟨a,i⟩ := h; obtain ⟨b,j⟩ := z
  exact ⟨a+b,(i.larger (mass_le (by omega : a≤a+b))).second
    (j.larger (mass_le (by omega : b≤a+b))).out⟩
end Rip
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Relay
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I J : Type} {r : Regime I} {n l : I→ℕ}

namespace Drive
variable {p q m v : I→Tree}
theorem small (h : ∀ i, 1 ≤ n i) (pv : Alive r n l p) (hc : r.Small q) : Drive r n l p q :=
  (fetch h pv).chain (Rip.header h hc)

end Drive
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Fleet
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code
variable {I A : Type}

namespace Manifest
variable {r : Regime I} {l : I→ℕ} {S G : I→Type} {s : (i:I)→Series (S i)}
variable {v : (i:I)→S i→Tree}
theorem shift {G} (h : Manifest S l v) (e : (x : I) → G x → S x) :
    Manifest G l fun x a => v x (e x a) :=
  let ⟨C,g⟩ := h.size
  ⟨C,fun x _a => g x _⟩ -- let elimination Exists ok Prop

end Manifest
namespace Fleet
variable {S B C : I→Type} {r : Regime I} {l : I→ℕ}
variable {s : (i:I)→Series (S i)} {b : (i:I)→Series (B i)} {c : (i:I)→Series (C i)}
theorem chain {v u w} (h : Fleet r l s b v u)
    (e : Fleet r l b c u w) (q : ∀ i,(b i).count=(s i).count) :
    Fleet r l s c v w :=
  Drive.pipe h (Rip.monoSize e (fun i => (q i).le) (fun _ => le_rfl))

end Fleet
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Slot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.pieces _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims
variable {A F T U C : Type} {D P R S B : Tape}
variable {a : Series A} {f : Series F} {t : Series T} {u : Series U} {c : Series C}

/-! Change of flat physical key to a run of variable-width fields,
with Dims segments on both sides. Adopt ensures tabulation byte-compatible.
Explicit Lens accessors make logic independent of any layout compatibility
assumptions. Insert/remove/tune one and two identical fields. -/

namespace Slot

noncomputable def tune (e : Slot a P t S) (d : T≃T) : A≃A where
  toFun x := e.alter x (d (e.read x))
  invFun x := e.alter x (d.symm (e.read x))
  left_inv _ := by simp
  right_inv _ := by simp

theorem pull (e : Slot a P t S) (h : Adopt f a) (x) :
    (e.arrive h).read x = e.read (h.cast x) := rfl
end Slot

namespace Axis
variable {E : Axis a P t R u S}
theorem pull (e : Axis a P t R u S) (h : Adopt f a) (x) :
    (e.arrive h).pair x = e.pair (h.cast x) := rfl
end Axis
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Tracks
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_false _root_.OAI.Computability.IntegerMultiplication.Loom.appendix_true _root_.OAI.Computability.IntegerMultiplication.Loom.got _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_false _root_.OAI.Computability.IntegerMultiplication.Loom.preamble_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_false _root_.OAI.Computability.IntegerMultiplication.Loom.silence_false_true _root_.OAI.Computability.IntegerMultiplication.Loom.silence_true_true _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Strip.home
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims
variable {X : Type} (x : Series X) {i j n : ℕ}

structure Single (d : Tape) (n : ℕ) (i : Fin n) where
  before : ℕ
  after : ℕ
  shape : Slot (Track x n) (Rack d before) x (Rack d after)
  size : before+after+1=n
  pos : before=i.val
  who w : shape.read w=w i
  put w v : shape.alter w v=Function.update w i v
structure Double (d : Tape) (n : ℕ) (i j : Fin n) where
  before : ℕ
  middle : ℕ
  after : ℕ
  shape : Axis (Track x n) (Rack d before) x (Rack d middle) x (Rack d after)
  size : before+middle+after+2=n
  pos : before=i.val
  through : before+middle+1=j.val
  who w : shape.pair w=(w i,w j)
  put w v : shape.bridge w v=Function.update (Function.update w i v.1) j v.2

theorem edit0 (f : X) (g : Fin n → X) (w : X) :
    join (w,g) = Function.update (join (f,g)) 0 w := by
  ext i; refine Fin.cases ?_ (fun i => ?_) i
  · simp
  simp
theorem editT (f : X) (g : Fin n → X) (w : X) (i : Fin n) :
    join (f,Function.update g i w) = Function.update (join (f,g)) i.succ w := by
  ext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [Function.update_of_ne (Ne.symm i.succ_ne_zero)]
  by_cases h : j=i
  · simp [h]
  have e : j.succ≠i.succ := fun g => h (Fin.succ_inj.mp g)
  simp [h,e]
noncomputable def first (d : Tape) (e : Seal x d) (n : ℕ) : Single x d (n+1) 0 :=
  let h := ((Slot.sole x).exit (park x d e n)).arrive (step x n)
  { before := 0
    after := n
    shape := h
    size := by simp
    pos := rfl
    who w := by change (((Slot.sole x).exit (park x d e n)).arrive (step x n)).read w = _; exact Slot.pull _ _ _
    put w v := by
      obtain ⟨⟨m,u⟩,rfl⟩ := join.surjective w
      rw [← edit0]
      apply (step x n).cast.injective
      change (step x n).cast ((((Slot.sole x).exit (park x d e n)).arrive (step x n)).alter (join (m,u)) v) = _
      rw [Slot.endorse]
      change ((Slot.sole x).exit _).alter (join.symm (join (m,u))) v = join.symm (join (v,u))
      simp only [Equiv.symm_apply_apply,Slot.exit_alter,Slot.sole_exchange] }
noncomputable def later (d : Tape) (e : Seal x d) (i : Fin n) (l : Single x d n i) :
    Single x d (n+1) i.succ :=
  let h := (l.shape.enter e).arrive (step x n)
  { before := l.before+1
    after := l.after
    shape := h
    size := by have := l.size; omega
    pos := by rw [l.pos]; rfl
    who w := by
      change ((l.shape.enter e).arrive (step x n)).read w = _; rw [Slot.pull]; change (l.shape.enter e).read (w 0,fun i : Fin n => w i.succ) = _
      rw [Slot.enter_read,l.who]
    put w v := by
      obtain ⟨⟨m,u⟩,rfl⟩ := join.surjective w
      rw [← editT]
      apply (step x n).cast.injective
      change (step x n).cast (((l.shape.enter e).arrive (step x n)).alter (join (m,u)) v) = _
      rw [Slot.endorse]
      change (l.shape.enter e).alter (join.symm (join (m,u))) v = join.symm (join (m,_))
      simp only [Equiv.symm_apply_apply,Slot.enter_alter,l.put] }

noncomputable def pick (d : Tape) (e : Seal x d) : {n : ℕ} → (i : Fin n) → Single x d n i
| 0,i => i.elim0
| n+1,i => Fin.cases (first x d e n) (fun j => later x d e j (pick d e j)) i

noncomputable def firstTwo (d : Tape) (j : Fin n)
    (q : Single x d n j) :
    Double x d (n+1) 0 j.succ :=
  let h := (Axis.both (Slot.sole x) q.shape).arrive (step x n)
  { before := 0
    middle := q.before
    after := q.after
    shape := h
    size := by have := q.size; omega
    pos := rfl
    through := by simp [q.pos]
    who w := by
      change ((Axis.both (Slot.sole x) q.shape).arrive (step x n)).pair w = _; rw [Axis.pull]; change (Axis.both _ _).pair (w 0,fun i:Fin n => w i.succ) = _
      rw [Axis.both_pair,Slot.sole_check,q.who]
    put w v := by
      obtain ⟨⟨m,u⟩,rfl⟩ := join.surjective w
      obtain ⟨a,b⟩ := v
      rw [← edit0,← editT]
      apply (step x n).cast.injective
      change (step x n).cast (((Axis.both (Slot.sole x) q.shape).arrive (step x n)).bridge (join (m,u)) (a,b)) = _
      rw [Axis.endorse]
      change (Axis.both _ _).bridge (join.symm (join (m,u))) (a,b) = join.symm (join (a,_))
      simp only [Equiv.symm_apply_apply,Axis.both_bridge,Slot.sole_exchange,q.put] }

noncomputable def laterTwo (d : Tape) (e : Seal x d) (i j : Fin n)
    (q : Double x d n i j) :
    Double x d (n+1) i.succ j.succ :=
  let h := (q.shape.enter e).arrive (step x n)
  { before := q.before+1
    middle := q.middle
    after := q.after
    shape := h
    size := by have := q.size; omega
    pos := by rw [q.pos]; rfl
    through := by simp only [Fin.val_succ]; have := q.through; omega
    who w := by
      change ((q.shape.enter e).arrive (step x n)).pair w = _; rw [Axis.pull]; change (q.shape.enter e).pair (w 0,fun i:Fin n => w i.succ) = _
      rw [Axis.enter_pair,q.who]
    put w v := by
      obtain ⟨⟨m,u⟩,rfl⟩ := join.surjective w
      obtain ⟨a,b⟩ := v
      rw [← editT,← editT]
      apply (step x n).cast.injective
      change (step x n).cast (((q.shape.enter e).arrive (step x n)).bridge (join (m,u)) (a,b)) = _
      rw [Axis.endorse]
      change (q.shape.enter e).bridge (join.symm (join (m,u))) (a,b) = join.symm (join (m,_))
      simp only [Equiv.symm_apply_apply,Axis.enter_bridge,q.put] }
noncomputable def pickTwo (d : Tape) (e : Seal x d) :
    {n : ℕ} → (i j : Fin n) → i<j → Double x d n i j
| 0,i,_,_ => i.elim0
| n+1,i,j,h => Fin.cases (motive:=fun j => i<j → Double x d (n+1) i j)
   (fun h => False.elim (Nat.not_lt_zero _ h)) (fun l => Fin.cases (motive:=fun i => i<l.succ → Double x d (n+1) i l.succ)
    (fun _ => firstTwo x d l (pick x d e l)) (fun k t =>
      laterTwo x d e k l (pickTwo d e k l ((Fin.succ_lt_succ_iff).mp t))) i) j h
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Padding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Adic.shoots_length _root_.OAI.Computability.IntegerMultiplication.Bits.shift_value _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_cons _root_.OAI.Computability.IntegerMultiplication.Strip.Dims.shape_nil _root_.OAI.Computability.IntegerMultiplication.Strip.stripe_eq _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open _root_.OAI.Computability.IntegerMultiplication.Code.Task

theorem cup :
    Task (X:=Tally × Tally) (fun i => if i.1=[] then i.2.length else 0) send
      (fun i => if i.1=[] then send (i.2,i.2) else send (i.1.tail,i.2)) := by
  obtain ⟨c,C,h⟩ := Task.copy (send (X:=Tally))
  refine ⟨splitRoot 0 (fun _ => .pass) (splitRoot 0 (fun _ => c)
    (splitRoot 0 (fun _ => pack 0) .pass)), 3*C+16, ?_⟩
  rintro ⟨_|⟨u,l⟩,s⟩ E r
  · simp only [ite_true, if_true]
    refine (fits_pair (fits_bit (b:=false) (c:=fun _ => c) (h s E r))).mono ?_
    have e : (send s).count=size s := rfl
    dsimp only; simp only [e,size_tally,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc, Nat.mul_comm C 2]
    simp only [Nat.mul_assoc,Nat.add_mul]
    omega
  change Fits _ _ _ (pile 0 (send (l,s)) _) ((3*C+16)*(0+1))
  apply (fits_pair (fits_pair (fits_bit (b:=false) (c:=fun _ => pack 0) (fits_pack (send l) (send s) r _ _)))).mono
  omega

theorem ticker :
    Task (X:=Tally × ℕ) (fun i => i.1.length+i.2)
      (fun i => send (i.1,tally i.2)) (fun i => send (tally (alignment i.2 i.1),tally i.2)) := by
  let f (l:Tally) (n:ℕ) := send (tally (alignment n l),tally n)
  have he : Task (fun i : {s : Unit × Tally × ℕ // True} => charge i.val.2.2 i.val.2.1 + 1)
      (fun i => .fork (send i.val.1) (f i.val.2.1 i.val.2.2))
      (fun i => f (i.val.1::i.val.2.1) i.val.2.2) := by
    let I := {s : Unit × Tally × ℕ // True}
    have h := Task.dropLeft (fun i:I => send i.val.1) (fun i => f i.val.2.1 i.val.2.2)
    let r (i:I) := (tally (alignment i.val.2.2 i.val.2.1), tally i.val.2.2)
    apply (h.compose (cup.on r)).conform _ _ _
    · intro i; simp [r,charge, tally, show ∀ (i:Unit), (send i).count=1 from fun _=>rfl,Nat.add_comm]
    · simp
    rintro ⟨⟨u,l,n⟩,_⟩; dsimp only [r, f]
    rw [next]
    apply (show ∀ i : ℕ,(if tally i=[] then send (tally n,tally n) else send ((tally i).tail,tally n))=send (tally (if i=0 then n else i-1),tally n) from ?_) _
    intro i; cases i <;> simp [tally]
  have hg := Task.foldRight (seed := fun n => send (tally n)) (D:=fun (_ : Tally) (_ : ℕ) => True)
    (p:=fun _ => send) (f:=f) (b:=fun _ => 0) (a:=fun _ l n => charge n l+1)
    (fun _ _ _ _ => trivial) (Task.tag false _) he
  simp_rw [Task.forest_send] at hg
  apply (hg.on (fun i => ⟨i,trivial⟩)).bound 16
  rintro ⟨l,n⟩
  suffices h0 : foldCost (fun _ t => charge n t+2) l ≤ 5*l.length + alignment n l + 1 by
    have := (aligned n l).1
    change 0+foldCost (fun _ t => charge n t+2) l+1 ≤ 16*(l.length+n+1)
    omega
  induction l with
  | nil => simp [foldCost]
  | cons u l ih =>
    simp only [foldCost,List.length_cons,next,charge]
    by_cases o : alignment n l=0 <;> simp [o,charge] at * <;> omega

theorem easy_dial : Easy dial := by
  have f := ticker.on (fun (i:Tally×Tally) => (i.1,i.2.length))
  simp only [recover_tally] at f
  refine (Easy.of_bound (f:=fun i : Tally × Tally => (dial i,i.2)) f 2 ?_).fstCompose
  intro i
  rw [size_prod,size_tally,size_tally]
  omega

/- Find largest of a list of tallies by one-by-one comparison against maximum
so far. Comparing against a longer accumulated maximum is *not* charged to
that maximum; it costs linear in the offered tally. -/
-- maybe calculate if needed
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Shuttling
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Port
variable {J T : Type} [DecidableEq J] {n : ℕ} (f : J ≃ Fin n) (t : Series T)
variable (P G B : Tape)
omit [DecidableEq J] in
theorem edge (i : J) : ranking f i<n := (f i).isLt

variable (d : Tape)
noncomputable def couple {S R : Tape} {A C : Type} {a : Series A} {c : Series C}
    (h : Seal a S) (g : Seal c R) :
    Seal (a.cart c) (S++R) := (h.split g).thenDo (unite S R)

end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Image
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Port Adic
variable {p : ℕ} {J T : Type} [DecidableEq J] {j : ℕ} [NeZero p]
variable {n : ℕ} (f : J ≃ Fin n)
variable {P G B : Tape}

noncomputable section

noncomputable def grab (c : Pinpoint p) (j : ℕ) :=
  slideOver (fun x => glide (c.stamp j * index p j x))

noncomputable def watcher {p j : ℕ} (x : Keys P G B J (Block p j)) :=
  (x.1,x.2.2.1,x.2.2.2.2)
noncomputable def chase (x : Keys P G B J (Block p j)) : Duplex J (Tower p j) :=
  ((index p j) ∘ x.2.1,(index p j) ∘ x.2.2.2.1)
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Horizon
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Optic IntegerMultiplication.Port Adic Net Net.Shuttle
open Matrix
variable {J : Type} [DecidableEq J] [Fintype J] {p j : ℕ} [NeZero p] {P G B : Tape}

noncomputable section
noncomputable abbrev Audience (P G B : Tape) := Pin P × Pin G × Pin B
noncomputable def liftBack (z : Audience P G B) (x : Duplex J (Tower p j)) :
    Keys P G B J (Block p j) :=
  (z.1,(index p j).symm ∘ x.1,z.2.1,(index p j).symm ∘ x.2,z.2.2)
noncomputable def square :
    Lens (Keys P G B J (Block p j)) (Duplex J (Tower p j)) (Audience P G B) where
  toFun x := (chase x,watcher x)
  invFun x := liftBack x.2 x.1
  left_inv := by
    rintro ⟨a,f,c,g,b⟩
    have e (k : J→Block p j) : (index p j).symm ∘ (index p j) ∘ k = k :=
      funext fun i => (index p j).symm_apply_apply _
    change (a,(index p j).symm ∘ (index p j) ∘ f,c,(index p j).symm ∘ (index p j) ∘ g,b)=_
    rw [e f,e g]
  right_inv := by
    rintro ⟨⟨f,g⟩,a,c,b⟩
    have e (k : J→Tower p j) : (index p j) ∘ (index p j).symm ∘ k=k :=
      funext fun i => (index p j).apply_symm_apply _
    change (((index p j) ∘ (index p j).symm ∘ f,(index p j) ∘ (index p j).symm ∘ g),a,c,b)=_
    rw [e f,e g]

-- abelian group of address actions
variable (M N : Matrix J J (Tower p j))
noncomputable def waving (M : Matrix J J (Tower p j)) : (Duplex J (Tower p j)) ≃ (Duplex J (Tower p j)) where
  toFun x := Rank.shear M x
  invFun x := Rank.shear (-M) x
  left_inv x := by dsimp only; rw [Rank.sheen]; simp [Rank.shear]
  right_inv x := by dsimp only; rw [Rank.sheen]; simp [Rank.shear]
noncomputable def tide (P G B : Tape) : Equiv.Perm (Keys P G B J (Block p j)) :=
  Optic.field square (waving M)
omit [DecidableEq J] in
theorem turnAround : (tide M P G B).symm = tide (-M) P G B := by
  ext x : 1
  dsimp only [tide,Optic.field,waving,Equiv.symm_trans_apply,Equiv.trans_apply]
  rfl
omit [DecidableEq J] in
theorem forward (x : Keys P G B J (Block p j)) :
    square (tide M P G B x) = ((Rank.shear M (chase x)), watcher x) := by
  unfold tide Optic.field
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.prodCongr_apply]
  rfl
omit [DecidableEq J] in
theorem windy :
    (tide M P G B).trans (tide N P G B)=tide (M+N) P G B := by
  apply Equiv.ext
  intro x
  apply square.injective
  rw [Equiv.trans_apply,forward, forward]
  -- query chase & watcher
  have h := forward M x
  change (chase _,watcher _)=_ at h
  have d : chase ((tide M P G B) x)=Rank.shear M (chase x) := (Prod.ext_iff.mp h).1
  have e : watcher ((tide M P G B) x)=watcher x := (Prod.ext_iff.mp h).2
  rw [d,e,Rank.sheen]

noncomputable def breath {L : Type} {p} (z : L→Matrix J J (Tower p j)) (P G B : Tape) (R : Type)
    [NeZero p] [Ring R] :
    Hop.Frames L (Keys P G B J (Block p j)) R where
  act l := ship (tide (z l) P G B)
  add _ _ _ := rfl
  scale _ _ _ := rfl

variable {R L : Type} [Ring R]
omit [DecidableEq J] in
theorem undulate (z : L→Matrix J J (Tower p j)) (l k : L)
    (x : Keys P G B J (Block p j)→R) :
    (breath z _ _ _ R).act k (((breath z _ _ _ R).act l).symm x) =
    travel (tide (z k-z l) ..) x := by
  change travel (tide _ ..) (travel (tide _ ..).symm x) = _
  rw [succession,turnAround,windy,add_comm,sub_eq_add_neg]
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Rails
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I K : Type} {w : I→ℝ} {input : I→Tree}

theorem zip_fixed (D : List K) {A : I→Type} (s : (i:I)→Series (A i))
    (v : (i:I)→K→A i→Tree)
    (h : Carries w input (fun i => forest (fun k => stripe (s i) (v i k)) D))
    -- empty streams on output still cost number records! actual nested nil coming for free?
    -- need count of dynamic s; can construct via tally or assume D nonempty and implement recursive zipping base singleton via map wrapping [].
    (z : Carries w input (stackRun s fun _ _ => (.atom false))) :
    Carries w input (stackRun s (fun i p => forest (fun k => v i k p) D)) := by
  induction D with
  | nil => exact z
  | cons a D ih =>
    have i := h.out
    simp only [forest_cons] at h i ⊢
    have u := h.chain (Carries.dropRight h.budget (Volume.left i) (Volume.right i)); have g := h.chain
      (Carries.dropLeft h.budget (Volume.left i) (Volume.right i))
    exact coalesce s _ _ u (ih g)

theorem lay (r : Series K) {A : I→Type} (s : (i:I)→Series (A i)) (v : (i:I)→K→A i→Tree)
    (h : Carries w input (fun i => stripe r fun k => stripe (s i) (v i k)))
    (z : Carries w input (stackRun s fun _ _ => (.atom false))) :
    Carries w input (stackRun s fun i p => stripe r (fun k => v i k p)) := by
  simp_rw [stripe_simple]
  apply zip_fixed _ _ _ _ z
  simpa only [stripe_simple] using h
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Skein
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Code Strip
noncomputable section
variable {I J W : Type} [Fintype W] {A T : I→Type} {r : Regime I} {n l : I→ℕ} {p : I→Tree}
variable (s : (i:I)→Series (A i)) (t : (i:I)→Series (T i))
variable (R : Series W) (v : (i:I)→W→A i→T i→Bead)
noncomputable abbrev swatch := fun i : I => stripe R (fun w => cloth s t (fun i => v i w) i)

open Net

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Priority
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Adic Code
variable {J L W : Type} [DecidableEq J] [Fintype J] [Fintype W]
variable {p : ℕ} {discount : ℝ}
noncomputable section

structure Stair (D p k : ℕ) where
  supplyLimit : ℕ
  north : Tape
  isle : Tape
  south : Tape
  tame : ∀ a∈north++isle++south,2≤a ∧ a≤p
  lock : (north.length + isle.length + south.length + 2 * D ^ k : ℕ) ≤ supplyLimit

variable (p) (P G B : Tape)

variable {p}
namespace Stair
variable {D k : ℕ}
noncomputable def ticket (v : Stair D p k) : Tree :=
  Tree.fork (beacon D k) (send (shape v.north,shape v.isle,shape v.south))
theorem entries (v : Stair D p k) :
    (∀a∈v.north,2≤a ∧ a≤p) ∧ (∀a∈v.isle,2≤a ∧ a≤p) ∧ (∀a∈v.south,2≤a ∧ a≤p) :=
  ⟨fun a ha => v.tame a (by simp [ha]),fun a ha => v.tame a (by simp [ha]),fun a ha => v.tame a (by simp [ha])⟩

end Stair

namespace Where
open Adic
variable {D : ℕ}

-- polymorphic indices having Regime.Has Stair.ticket
variable {I : Type} {r : Regime I}
theorem split_small {v w : I→Tree}
    (h : Regime.Small r (together v w)) :
    r.Small v ∧ r.Small w := by
  have e := h.extent
  exact ⟨h.chain ⟨_,e, (Task.dropRight v w).mono (by simp [Tree.count])⟩,
    h.chain ⟨_,e,(Task.dropLeft v w).mono (by simp [Tree.count]; omega)⟩⟩
theorem ticket_told (k : I→ℕ) (t : (i:I)→Stair D p (k i))
    (h : r.Small fun i => (t i).ticket) :
    Told r (fun i => (t i).north) ∧ Told r (fun i => (t i).isle) ∧ Told r (fun i => (t i).south) := by
  have he : r.Has (fun i => (shape (t i).north,shape (t i).isle,shape (t i).south)) :=
    (split_small (v:=fun i => beacon D (k i)) h).2
  exact ⟨⟨fun i a ha => ((t i).entries.1 _ ha).1,he.ez Easy.fst⟩,
    ⟨fun i a ha => ((t i).entries.2.1 _ ha).1, (he.ez Easy.snd).ez Easy.fst⟩,
    fun i a ha => ((t i).entries.2.2 _ ha).1,(he.ez Easy.snd).ez Easy.snd⟩
theorem signals (k : I→ℕ) (t : (i:I)→Stair D p (k i))
    (h : r.Small fun i => (t i).ticket) :
    r.Has (green ∘ k) ∧ r.Has (fun i => tally (D^k i)) ∧ r.Small (trunk D ∘ k) := by
  have z : r.Small (beacon D ∘ k) := (split_small (w:=fun i =>
    send (shape (t i).north,shape (t i).isle,shape (t i).south)) h).1
  have e := z
  simp only [Function.comp_def] at e
  -- rw nested beacon infinitely: nook doesn't call beacon unless trunk irreducible
  simp_rw [nook] at e
  have a := split_small (v:=send ∘ green ∘ k) (w:=fun i =>
    (Tree.fork (send (tally (D^k i))) (trunk D (k i)))) e
  exact ⟨a.1,split_small a.2⟩

theorem descendants (k : I→ℕ)
    (h : r.Small (beacon D ∘ k)) :
    r.Has (fun i => tally (D^k i)) := by
  have e := h
  simp_rw [Function.comp_def,nook] at e
  exact (split_small ((split_small (v:=send ∘ green ∘ k) (w:=fun i =>
    (Tree.fork (send (tally (D^k i))) (trunk D (k i)))) e).2)).1
end Where
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Rotor
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Dims Code Adic Net Port
variable {I J L W : Type} [DecidableEq J] [Fintype J] [Fintype W]
variable {p : ℕ} {discount : ℝ}

theorem rack_eq (p n j) :
    Rack (field p j) n = field p (n*j) := by
  have eq (a b : ℕ) : field p a ++ field p b = field p (a+b) := by
    induction a with
    | zero => simp [field]
    | succ a ih => rw [field,List.cons_append,ih,Nat.add_right_comm,field]
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih => rw [Rack,ih,eq,Nat.add_mul,Nat.one_mul,Nat.add_comm j]

-- undye permits flat keys. Use existence so we don't compute any casts.
noncomputable section

variable (p k : ℕ) (f : J ≃ Fin (dim J)) (P G B : Tape)

variable {p k P G B}
theorem allRack (t : Tape) (m a : ℕ) {p} (d : ∀ a∈t,2≤a ∧ a≤p) (e : a∈Rack t m) :
    2≤a ∧ a≤p := by
  induction m with
  | zero => simp [Rack] at e
  | succ m ih => exact (List.mem_append.mp e).elim (fun v => d _ v) ih

end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Graduate
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Strip Code Dims Net Adic Port Strip.Optic
variable {I J W : Type} [DecidableEq J] [Fintype J] [Fintype W] {p : ℕ}
variable {k : I→ℕ} {r : Regime I} (P : (i:I)→Stair (dim J) p (k i+1))
variable (f : J≃Fin (dim J)) (R : Series W)
noncomputable section
noncomputable abbrev fieldView (i:I) :=
  Keys (P i).north (P i).isle (P i).south J (Block p (dim J^k i))
include P in
omit [DecidableEq J] in
theorem levels (h : r.Small fun i => (P i).ticket) :
    r.Small (beacon (dim J) ∘ k) ∧ r.Has (fun i => tally (dim J^k i)) :=
  let hs := (Where.signals (fun i => k i+1) P h).2.2
  ⟨hs,Where.descendants k hs⟩
variable (hc : I → ℕ)
noncomputable abbrev shaped (i:I) := skein W R (hc i) (k i)
-- allowance for local cargo width (choose arbitrary upper)
variable (l : I→ℕ) (m : ∀ i,(shaped (k:=k) R hc i).count≤l i)

noncomputable abbrev fuel (i : I) := Frame W (hc i) (k i)
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Concert
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Net Strip Strip.Optic Adic Code Port
variable {I J W L : Type} [DecidableEq J] [Fintype J] [Fintype W]
variable {p : ℕ} [NeZero p] {discount : ℝ}
variable {k : I→ℕ} {r : Regime I} (P : (i:I)→Stair (dim J) p (k i+1))
variable (R : Series W)
  (hc l : I→ℕ)
variable (m : ∀ i,(shaped (k:=k) R hc i).count≤l i)
variable (H : r.Small fun i => (P i).ticket)
variable (v : (i:I)→fieldView P i→fuel (W:=W) (k:=k) hc i→Bead)
noncomputable section
include m H

noncomputable abbrev View (P : (i:I)→Stair (dim J) p (k i+1)) (hc : I→ℕ) (W : Type) :=
  (i:I)→W→fieldView P i→Frame W (hc i) (k i)→Bead
open Circuit
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Cube
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Net Strip Adic Port Strip.Optic Dims Code
variable {I J W L Z : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ} [NeZero p]
variable {k : I→ℕ} {j : ℕ}
variable {P G B : Tape}
noncomputable section
noncomputable abbrev effect (c : Bool) (v : Duplex J (Tower p j)) (i : J) :=
  bif c then v.1 i-v.2 i else v.2 i-v.1 i
end
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Loom_Canal
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Loom
open Net Strip Dims Adic Code Port Optic
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W]
variable {p : ℕ} [NeZero p] {discount : ℝ} {k : I→ℕ}
variable {r : Regime I} (P : (i:I)→Stair (dim J) p (k i+1))
variable (R : Series W)
  (c : I→ℕ)

noncomputable abbrev wideView := fun i:I => Frame W (c i) (k i+1)
end Loom

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Narrow
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Code.Task
variable {I K : Type} {w : I→ℝ} {input : I→Tree} {A : I→Type}

theorem seeds (s : (i:I) → Series (A i)) (n : Carries w input (fun i => send (tally (s i).count))) :
    Carries w input (stackRun s (fun _ _ => (.atom false))) := by
  have h := n.chain (Carries.func n.budget n.out (fun x : Tally => fill () x)
    (by fun_prop))
  suffices e : (fun i => send (fill () (tally (s i).count))) =
      stackRun s (fun _ _ => .atom false) by rwa [e] at h
  funext i
  simp only [stackRun,stripe_simple,Series.count, fill_eq,tally_length,← forest_send]
  induction (s i).explore with
  | nil => rfl
  | cons x l ih => rw [List.length_cons,List.replicate_succ,forest_cons,forest_cons,ih]; rfl

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Code_Altitude
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_len _root_.OAI.Computability.IntegerMultiplication.Packed.empty_rev _root_.OAI.Computability.IntegerMultiplication.Packed.empty_val _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Code
open Strip Adic
variable (q : ℕ) [NeZero q] (h : 2≤q)
noncomputable def more (x : Fin 3) : Raw q := if x.val=0 then [] else [scaleUnit q h]

noncomputable def reload (l : Raw q) :=
  let z := Adic.merge 2 0 (⟨0,by decide⟩) (l,l)
  z.1 ++ more q h z.2
theorem reloaded : Easy (reload q h) := by
  have v := easy_merge (p:=q) 2 0 ⟨0,by decide⟩ (easy_id (X:=Raw q) |>.pair easy_id)
  have t := Easy.finite (more q h)
  exact (Easy.pair v.fstCompose (v.sndCompose.compose t)).compose Easy.append

theorem reload_code (l : Raw q) (g : q^l.length ≤ q*code l) :
    code (reload q h l)=2*code l ∧
      q^(reload q h l).length ≤ q*code (reload q h l) := by
  obtain ⟨x,c,e⟩ : ∃ x c,merge 2 0 (⟨0,by decide⟩) (l,l)=(x,c) := ⟨_,_,rfl⟩
  have ⟨v,t⟩ := merged 2 0 ⟨0,by decide⟩ l l rfl
  simp only [e,Nat.zero_mul,Nat.add_zero] at v t
  have u : c.val ≤ 1 := by
    have hc := limit l
    by_contra z
    have hx := Nat.mul_le_mul_left (q^l.length) (by omega : 2 ≤ c.val)
    omega
  unfold reload
  rw [e]
  dsimp only
  by_cases z : c.val=0
  · simp only [more,z,ite_true, if_true,List.append_nil,v]
    rw [z,Nat.mul_zero,Nat.add_zero] at t
    rw [← t]
    refine ⟨rfl,g.trans ?_⟩
    gcongr; omega
  have hz : c.val=1 := by omega
  simp only [more,hz,show (¬1=0) from Nat.one_ne_zero,ite_false, if_false,List.length_append,
    List.length_cons,List.length_nil,scaleUnit,cat,code,Nat.mul_zero,Nat.add_zero,Nat.mul_one,v,pow_succ]
  rw [hz,Nat.mul_one] at t
  constructor
  · exact t.symm
  rw [Nat.mul_add, Nat.mul_comm (q^l.length)]
  omega

omit [NeZero q] in
theorem widthBound (n : ℕ) (l : Raw q) (c : ℕ) (a : ∀ i:Fin q,size i+1 ≤ c)
    (e : l.length≤n) :
    size l ≤ c*n+1 := le_trans (raw_size q c a l) (by gcongr)

noncomputable def multiply (l : Raw q) (_ : Unit) := reload q h l
noncomputable def altitude (l : Tally) :=
  ruler (l.foldl (multiply q h) [scaleUnit q h])

theorem grows (l : Tally) :
    2^l.length≤q^(altitude q h l).length ∧ q^(altitude q h l).length ≤ q*2^l.length ∧
    (altitude q h l).length ≤ l.length+1 := by
  have a (v:Tally) (l:Raw q) (e : q^l.length≤q*code l) :
      let z := v.foldl (multiply q h) l
      code z=code l*2^v.length ∧ q^z.length≤q*code z ∧ z.length≤v.length+l.length := by
    dsimp only
    induction v generalizing l with
    | nil => simp [e]
    | cons u v ih =>
      simp only [List.length_cons,List.foldl_cons]
      obtain ⟨g,z⟩ := reload_code q h l e
      obtain ⟨x,y,m⟩ := ih (reload q h l) z
      change _=_ ∧ _ ≤ _ ∧ (v.foldl (multiply q h) (reload q h l)).length ≤ _
      rw [show multiply q h l u=reload q h l from rfl,x,g,pow_succ]
      refine ⟨by ring,?_,?_⟩
      · rw [← g,← x]; exact y
      have hx := (merged 2 0 (⟨0,by decide⟩) l l rfl).1
      have he : (reload q h l).length ≤ l.length+1 := by
        simp only [reload,List.length_append,hx]; unfold more; split <;> simp
      omega
  have e : code [scaleUnit q h] = 1 := by simp [code,scaleUnit]
  obtain ⟨y,m,z⟩ := a l [scaleUnit q h] (by simp [e])
  rw [e,Nat.one_mul] at y
  rw [altitude,ruler_length]
  refine ⟨(by rw [← y]; exact (limit _).le),?_,z⟩
  simpa only [y] using m

theorem altitude_poly : Poly (altitude q h) := by
  have := Poly.fold_left (f:=fun x : Raw q × Unit => multiply q h x.1 x.2)
    (Easy.fst.compose (reloaded q h) |>.poly)
  obtain ⟨c,m⟩ : ∃ C : ℕ,∀ i : Fin q,size i+1 ≤ C :=
    ⟨∑ i:Fin q,(size i+1),fun i =>
      Finset.single_le_sum (f:=fun i:Fin q => size i+1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)⟩
  refine (((Easy.pair easy_id (Easy.const [scaleUnit q h])).poly.compose (this (2*c+2) 1 (fun s l e => ?_))).compose (Easy.ruler (easy_id (X:=Raw q)) |>.poly))
  apply (widthBound q (s.2.length+l.length) _ c m ?_).trans ?_
  · suffices ha : ∀ (l : Tally) (z : Raw q), (l.foldl (multiply q h) z).length ≤ z.length+l.length from ha l s.2
    intro b
    induction b with
    | nil => simp
    | cons i b ih =>
      intro a
      simp only [List.length_cons,List.foldl_cons]
      obtain x := ih (multiply q h a i)
      have y := (merged 2 0 (⟨0,by decide⟩) a a rfl).1
      change (reload q h a).length+b.length ≥ _ at x
      simp only [reload,List.length_append,y] at x
      unfold more at x
      split at x <;> simp at x <;> exact x.trans (by omega)
  have a := List.IsPrefix.length_le e
  suffices v : ∀ l:Raw q,l.length ≤ size l by
    specialize v s.2
    rw [pow_one,size_prod,size_tally]
    nlinarith [Nat.mul_le_mul_left c v,Nat.mul_le_mul_left c a]
  intro b; induction b with
  | nil => simp
  | cons u b ih => rw [List.length_cons,size_cons]; omega
end Code

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Power
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip Adic Loom Net
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ} [NeZero p]
variable {discount : ℝ} {r : Regime I} (k : I→ℕ) (s : (i:I)→Stair (dim J) p (k i))
variable (R : Series W)
variable {A : I→Type} (t : (i:I)→Series (A i))
noncomputable section

variable {l : I→ℕ}
variable (c : I→ℕ)
noncomputable abbrev unitCell (i : I) := Frame W (c i) (k i)
end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Silver
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip Adic Dims Loom
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] {p : ℕ} [NeZero p]
variable {τ : ℝ} {r : Regime I} (k : I→ℕ) (s : (i:I)→Stair (dim J) p (k i))
variable (R : Series W)
  {A : I→Type}
  (t : (i:I)→Series (A i))
variable {l : I→ℕ}

noncomputable section
noncomputable def excess (n L : ℕ) := alignment (n-1) (tally L)
noncomputable def layers (n L : ℕ) := (L+excess n L)/n
theorem envelope (n L : ℕ) (h : 1≤n) :
    layers n L*n = L+excess n L ∧ excess n L<n := by
  have e := aligned (n-1) (tally L)
  rw [Nat.sub_add_cancel h,tally_length] at e
  exact ⟨Nat.div_mul_cancel e.2, lt_of_le_of_lt e.1 (by omega)⟩
noncomputable def cover (v : Tally × List Bead) :=
  v.2 ++ fill (0:Bead)
    (dial (ruler v.2,v.1.tail))
theorem easy_cover : Easy cover := by
  have z : Easy (fun y:Tally×List Bead => dial (ruler y.2,(cutLists (tally 1,y.1)).2)) :=
    (Easy.pair (Easy.ruler Easy.snd)
      (easy_cut ((Easy.const _).pair Easy.fst)).sndCompose).compose easy_dial
  have e : (fun x:Tally => (cutLists (tally 1,x)).2) = (fun x => x.tail) := by
    ext x : 1
    cases x <;> rfl
  have j : Easy (fun y:Tally×List Bead => dial (ruler y.2,y.1.tail)) := by
    -- cases eq
    simpa only [show ∀ x:Tally,(cutLists (tally 1,x)).2=x.tail from congrFun e] using z
  exact (Easy.pair Easy.snd (easy_fill _ j)).compose Easy.append

theorem cover_eq (n : ℕ) (_e : 1≤n) (l : List Bead) :
    cover (tally n,l) = l ++ List.replicate (excess n l.length) 0 := by
  rw [cover,fill_eq]
  have hx : ruler l=tally l.length := by simp [ruler,tally]
  rw [dial]
  dsimp only
  rw [hx,tally_length]
  simp [excess]

end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Frame
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Loom Strip Dims Adic Code
variable (p m j : ℕ) (P G B : Tape)
noncomputable section
theorem Fieldplus :
    Nonempty (Adopt ((line p m).cart (line p j)) (line p (m+j))) := by
  suffices t : field p (m+j)=field p m++field p j by
    -- transport
    let u := unite (field p m) (field p j)
    unfold line
    rw [t]; exact ⟨u⟩
  induction m with
  | zero => simp [field]
  | succ m ih => rw [Nat.add_right_comm, field,ih,field,List.cons_append]
noncomputable def fPlus := Classical.choice (Fieldplus p m j)
noncomputable abbrev part := (line p m).cart (line p j)
noncomputable abbrev Bundle := Block p m × Block p j
noncomputable abbrev Lays := Path P (part p m j) G (part p m j) B

end
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Rate
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Finset
variable {τ : ℝ} {D : ℕ}
theorem exactRate (r : ℕ→ℝ) (l : List Tally) (m : ℕ) (h : ∀ x∈l,x.length < m) :
    (l.map (fun x => r x.length)).sum =
      (range m).sum (fun x => (l.count (tally x) : ℝ)*r x) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))]
    have a := h _ List.mem_cons_self
    have e (x) : ((i::l).count (tally x) : ℝ) =
        (if i.length=x then 1 else 0)+(l.count (tally x) : ℝ) := by
      by_cases g : i.length=x
      · have u : i=tally x := by rw [← g,recover_tally]
        simp [u] <;> ring
      have u : i≠tally x := by intro e; rw [e,tally_length] at g; contradiction
      simp [u,g]
    simp_rw [e,add_mul,sum_add_distrib,ite_mul]
    simp [a]

theorem brave (t : 0<τ) (d : 2≤D) :
    ∃ M : ℕ, ∀ l : List Tally, (∀ i,l.count i ≤ D) →
      acres τ D l+1 ≤ (M:ℝ)*((volume D l+1:ℕ):ℝ)^τ := by
  let z : ℝ := (D:ℝ)^τ
  have hf : 1<z := Real.one_lt_rpow (by exact_mod_cast d) t
  have z0 : 0<z := by linarith
  obtain ⟨M,u⟩ := exists_nat_gt ((D:ℝ)*z/(z-1) + 1)
  refine ⟨M,fun l g => ?_⟩
  have geom (m) : (∑ i∈range m,z^i)*(z-1)=z^m-1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  let m := l.toFinset.sup List.length
  have he : acres τ D l ≤ D * (∑ i∈range (m+1), z^i):= by
    change (List.map (fun x : List Unit => z^x.length) l).sum ≤ _
    rw [exactRate (fun i => z^i) l (m+1) (by
      intro x e; exact Nat.lt_succ_of_le (Finset.le_sup (f:=List.length) (by simpa using e))),Finset.mul_sum]
    gcongr with i _
    exact_mod_cast g (tally i)
  have u0 : z^m ≤ ((volume D l+1:ℕ):ℝ)^τ := by
    have dg : D^m≤volume D l + 1 := by
      by_cases h : l.toFinset.Nonempty
      · obtain ⟨i,a,e⟩ : ∃ i ∈ l.toFinset,List.length i=m := by
          obtain ⟨i,e,r⟩ := exists_max_image l.toFinset List.length h
          exact ⟨i,e,le_antisymm (Finset.le_sup (f:=List.length) e) (Finset.sup_le r) |>.symm.symm⟩
        rw [← e]
        unfold volume
        have h := List.single_le_sum (l:=l.map (fun x => D^x.length)) (fun _ _ => Nat.zero_le _) _
          (List.mem_map_of_mem (a:=i) (by simpa using a))
        omega
      have e : l=[] := by
        cases l with
        | nil => rfl
        | cons x l => exfalso; exact h ⟨x,by simp⟩
      subst l; simp [m]
    have ht : z^m = ((D^m:ℕ):ℝ)^τ := by
      unfold z
      push_cast
      rw [← Real.rpow_natCast_mul (by positivity),← Real.rpow_mul_natCast (by positivity),mul_comm]
      -- x^(n:ℝ)^... ?
    rw [ht]; gcongr
  have top : acres τ D l ≤ ((D:ℝ)*z/(z-1))*((volume D l+1:ℕ):ℝ)^τ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (show 0<z-1 by linarith)]
    calc
     _ ≤ ((D:ℝ) * ∑ i∈range (m+1), z^i) * (z-1) := by gcongr
     _ = (D:ℝ)*(z^m*z - 1) := by rw [mul_assoc,geom,pow_succ]
     _ ≤ (D:ℝ)*(z^m*z) := by gcongr; linarith
     _ ≤ (D:ℝ)*(((volume D l+1:ℕ):ℝ)^τ*z) := by gcongr
     _ = _ := by ring
  have v : 1 ≤ ((volume D l+1:ℕ):ℝ)^τ := Real.one_le_rpow (by exact_mod_cast Nat.le_add_left 1 (volume D l)) t.le
  have c := mul_lt_mul_of_pos_right u (show (0:ℝ)<((volume D l+1:ℕ):ℝ)^τ by linarith)
  linarith
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Spindle_Parcel
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Spindle
open Code Strip Strip.Dims Loom Adic
-- Dims not open before?
variable {I J : Type} [Fintype J] {p D : ℕ}
theorem asize (v : List Tally) (h : 2≤D) :
    size v ≤ 4*volume D v+1 := by
  have q : ∀ j:ℕ,j+1≤D^j := by
    intro j; induction j with
    | zero => simp
    | succ j i => rw [pow_succ]; have := Nat.mul_le_mul i h; omega
  induction v with
  | nil => simp
  | cons j v i =>
    rw [size_cons,size_tally, plus]
    specialize q j.length
    omega

structure Bounds (D p : ℕ) (l : List Tally) where
  scale : ℕ
  P : Tape
  G : Tape
  B : Tape
  solid : ∀ a, a∈P++G++B → 2≤a ∧ a≤p
  tallyOK : (P.length+G.length+B.length+2*volume D l:ℕ) ≤ scale

namespace Bounds

noncomputable abbrev mint {l} (g : Bounds D p l) : List Tally × List Tally × List Tally × List Tally :=
  (l,Dims.shape g.P,Dims.shape g.G,Dims.shape g.B)

variable {a : Tally} {l : List Tally}

variable {t : I→List Tally} {r : Regime I} (s : (i:I)→Bounds D p (t i))
theorem kept (e : r.Has (fun i => (s i).mint)) :
    r.Has t ∧ Told r (fun i => (s i).P) ∧ Told r (fun i => (s i).G) ∧ Told r (fun i => (s i).B) := by
  let g := e.ez Easy.snd
  refine ⟨e.ez Easy.fst,⟨fun i a ha => ?_,g.ez Easy.fst⟩,⟨fun i a ha => ?_, (g.ez Easy.snd).ez Easy.fst⟩,
    fun i a ha => ?_, (g.ez Easy.snd).ez Easy.snd⟩
  all_goals exact ((s i).solid a (by simp [ha])).1

end Bounds
end Spindle

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Mask
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code
variable {A B S : Type}
-- monotone padded series s into t, replicated s K times
variable (s : Series A) (t : Series B) (C : ℕ)

theorem easy_cloud [Codec A] :
    Easy (fun x : Tally × List A => (widen C x.2).take x.1.length) := by
  have u : Easy (widen (A:=A) C) := by
    induction C with
    | zero => exact Easy.const []
    | succ C ih =>
      suffices e : Easy (fun x : List A => x ++ widen C x) from by rw [show widen (A:=A) (C+1)=(fun l : List A => l ++ (List.replicate C l).flatten) by ext; simp [widen,List.replicate_succ]]; simpa [widen,List.replicate_succ] using e
      fun_prop
  exact (easy_cut (Easy.pair Easy.fst (Easy.snd.compose u))).fstCompose

end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Strip_Halo
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Loom
variable {I : Type} {S T K : I→Type} (s : (i:I)→Series (S i)) (t : (i:I)→Series (T i))
variable (C : ℕ) (e : ∀ i,Gap (s i) (t i) C)
variable {r : Regime I} {n l : I→ℕ}
noncomputable section

theorem Rip.factor {v w : I→Tree} (h : Rip r n l v w) {m : I→ℕ}
    (u : ∀ i,1≤ m i) (c : ℕ) (z : ∀ i,n i ≤ c*m i) : Rip r m l v w := by
  obtain ⟨k,b⟩ := h
  refine ⟨k,b.times (unit_mass u _) c (fun i => ?_)⟩
  unfold mass; rw [← mul_assoc]
  gcongr; exact_mod_cast z i
theorem Breeze.factor {v w : I→Tree} {x : I→ℝ} (h : Breeze x r n l v w)
    {m : I→ℕ} (u : ∀ i,1≤ m i) (c : ℕ) (z : ∀ i,n i ≤ c*m i) : Breeze x r m l v w := by
  obtain ⟨a,k,b⟩ := h
  refine ⟨a,k,b.times (fun i => one_le_mul_of_one_le_of_one_le (unit_mass u _ _) (a _)) c (fun i => ?_)⟩
  unfold runrate mass; rw [← mul_assoc,← mul_assoc]
  have t := a i
  gcongr; exact_mod_cast z i

open Fleet

-- arbitrary suffix on operations
theorem teal (u : (i:I)→Series (K i)) (v : (i:I)→S i × K i→Tree)
    (sw : (i:I)→T i→S i) (x : Station r s) (z : Station r u)
    (h : Manifest _ l v)
    (run : let v0 := stackRun s (fun i a => stripe (u i) (fun b => v i (a,b)))
      let y0 := stackRun t (fun i a => stripe (u i) (fun b => v i (sw i a,b)))
      Alive r (fun i => (s i).count*(u i).count) l v0 →
        Drive r (fun i => (s i).count*(u i).count) l v0 y0) :
    Fleet r l (cartS s u) (cartS t u) v (fun i a => v i (sw i a.1,a.2)) := by
  have B := (x.product z)
  have hx := h.lives B
  have n i : (cartS s u i).count=(s i).count*(u i).count := Series.count_cart ..
  simp_rw [n] at hx
  let N i := (s i).count*(u i).count
  have N0 (i) : 1≤N i := Nat.mul_pos (x.1 i) (z.1 i)
  have t₁ := Drive.fetch N0 hx
  have t₂ := Drive.self N0 hx
  have hs := t₁.chain ((Station.supply x (fun i => Nat.le_mul_of_pos_right _ (z.1 i))).twice
    (Station.supply z (fun i => Nat.le_mul_of_pos_left _ (x.1 i))))
  have m := Rip.carve _ _ v hs t₂ x.1 z.1 (fun _ => le_rfl)
  have f := Drive.pipe m (run m.idle)
  unfold Fleet
  simp_rw [n]
  exact Rip.flatten _ _ (fun i a => v i (sw i a.1,a.2)) f

end
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Rank
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Packed.under
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Dims Code Loom Port
variable (P G R S : Tape) {A : Type} (K : Type)
variable {K}

variable {P G R S}
noncomputable instance instFintypePos : Fintype Pos where
  elems := {Pos.sun, Pos.noon, Pos.moon}
  complete x := by cases x <;> simp
open Pos

-- alternative spec from function update when target after controls: toFun appears same in controls.
variable {H L i : ℕ} (t : Turn)
noncomputable abbrev indexOf (q : Pos) (x : Dome P G R S K) := note (peek x) q
-- logical target location depends on wing
noncomputable def target (t : Turn) : Pos := bif t.wing then moon else noon
noncomputable def remote (t : Turn) : Pos := bif t.wing then noon else moon

end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Binary
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip
open Code Dims Fleet Loom
variable {I : Type} {S T : I→Type}
variable (s : (i:I)→Series (S i)) (t : (i:I)→Series (T i))
variable (C : ℕ) (e : ∀ i,Gap (s i) (t i) C)
variable (P G B : I→Tape)
variable {l : I→ℕ} {r : Regime I}
variable (hs : Station r s) (ht : Station r t)
variable (x : Station r (fun i => layout (P i))) (y : Station r (fun i => layout (G i))) (z : Station r (fun i => layout (B i)))
noncomputable section

noncomputable abbrev star_ := fun i => Path (P i) (s i) (G i) (s i) (B i)

-- Combine expansions conserving charges even though intermediary larger.
theorem Fleet.go {I} {S T V : I→Type} {S0 : (i:I)→Series (S i)}
    {D0 : (i:I)→Series (T i)} {V0 : (i:I)→Series (V i)}
    {r : Regime I} {l : I→ℕ} {x y z}
    (h : Fleet r l S0 D0 x y) (g : Fleet r l D0 V0 y z)
    (k : ℕ) (v : ∀ i,(D0 i).count≤k*(S0 i).count) (p : ∀ i,1≤(S0 i).count) :
    Fleet r l S0 V0 x z := Drive.pipe h (Rip.factor g p k v)

include e
theorem budgets i :
    (s i).count ≤ (t i).count ∧ (t i).count ≤ C*(s i).count :=
  ⟨(e i).fit, by simpa only [Nat.mul_comm C] using (e i).maxfold⟩

theorem all_counts i :
    (star_ t P G B i).count ≤ C^2*(star_ s P G B i).count := by
  simp only [star_,Loom.Path,Loom.Board,Series.count_cart]
  obtain ⟨_,b⟩ := budgets s t C e i
  calc
   _ ≤ (layout (P i)).count*(C*(s i).count*((layout (G i)).count*((C*(s i).count)*(layout (B i)).count))) := by
    gcongr
   _ = _ := by ring

end
end Strip

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Short
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Strip.Series
variable {A B : Type}
noncomputable def native (s : Series A) :
    Adopt s (natural s.count) :=
  ⟨s.index,fun {_} f => by
    apply List.ext_getElem
    · rw [Series.card,Series.card,Series.count_natural]
    intro i h v
    let j : Fin s.count := ⟨i,by simpa using h⟩
    rw [s.get _ j, (natural s.count).get _ ⟨i,by simpa using h⟩]
    simp only [Function.comp_apply,index_symm]
    rw [get_natural _ j,index_follow]⟩
end Strip.Series

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Packed_Tower
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Packed
open Strip Code Loom Adic Port Dims
noncomputable section
variable {X : Type} (P G R S : X→Tape) (H L i : X→ℕ) {r : Regime X}
variable (hP : Told r P) (hG : Told r G) (hR : Told r R) (hS : Told r S)
variable (h : r.Has fun x => tally (cap (i x) (H x) (L x)))
variable (D : r.Has fun x => signs (H x) (L x) (i x))
-- Standalone address lemma, without family metavariables
noncomputable abbrev blend (P G R S : Tape) {h1 l j : ℕ} (x : fore P G R (Queue h1 l j))
    (b0 : Block 2 (cap j h1 l) × Pin S) :
    Dome P G R S (Queue h1 l j) :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2,(package h1 l j).cast.symm b0.1,b0.2)

end
end Packed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Align
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Grid phases. Expose a block of one bit per column as a single child,
without reordering spectator fields. Lemmas for telescoping lenses and rows.-/

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Optic Matrix Finset
variable {O A C I J K L R : Type} [CommRing R] [DecidableEq J] [Fintype J]
  [DecidableEq I] [Fintype I]
variable [DecidableEq K] [Fintype K]

variable {N : Type} [Fintype N] [DecidableEq N]

noncomputable abbrev Board (j : J) := {z : J // z ≠ j} → B
noncomputable def pier (j : J) : Lens (Addr J) B (Board j) where
  toFun x := (x j,fun i => x i)
  invFun x := fun i => if h : i=j then x.1 else x.2 ⟨i,h⟩
  left_inv x := by
    funext i; dsimp
    split <;> simp_all
  right_inv x := by
    refine Prod.ext (by simp) (funext fun i => ?_)
    simp [i.property]

end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Room
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Net.Shuttle.Rank.sheen
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Optic Matrix Finset
variable {O I J N K R : Type} [CommRing R] [Fintype J] [DecidableEq J] [Fintype N] [DecidableEq N]

-- Kernel natural under applying a binary change of basis on J
variable (c : Quarter R)

theorem inter [Fintype I] (z : Equiv.Perm I) (a d : Mat I R)
    (h : ∀ x y,d (z x) (z y)=a x y) (m : I→R) :
    d *ᵥ travel z m = travel z (a *ᵥ m) := by
  funext t
  obtain ⟨t,rfl⟩ := z.surjective t
  rw [completed]
  change (∑ j,d _ j * (m ∘ z.symm) j)=∑ j, a t j * m j
  let g j := d (z t) j*(m ∘ z.symm) j
  change ∑ j, g j = _
  rw [← Equiv.sum_comp z g]
  simp only [g,Function.comp_apply,Equiv.symm_apply_apply,h]
theorem crowd [Fintype I] (z : Equiv.Perm I) (a d : Mat I R)
    (h : ∀ x y,d (z x) (z y)=a x y) (m : (N→I) → R) :
    Tensor.mat (fun _ : N => d) *ᵥ travel (project z) m =
      travel (project z) (Tensor.mat (fun _ : N => a) *ᵥ m) :=
  inter _ _ _ (by intro _ _; simp [Tensor.app,project_there,h]) m

theorem steer [Fintype I] (l : Lens O (N→I) K)
    (a d : Mat I R) (z : Equiv.Perm I)
    (h : ∀ x y, d (z x) (z y)=a x y) (m : O→R) :
    let Z := Strip.Optic.field l (project z)
    operate l (Tensor.mat (fun _ => d)) (travel Z m) =
      travel Z (operate l (Tensor.mat (fun _ => a)) m) := by
  simp_rw [inside,operate,everywhere,beam_after]
  congr 1
  funext _ _
  exact crowd z a d h _

omit [DecidableEq J] in
theorem privileged (v : Addr J) (e : v ⬝ᵥ v=1) :
    ∃ j,v j=1 := by
  by_contra! h
  have x : v=0 := funext fun i => (bit_value _).resolve_right (h i)
  simp [x] at e
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Rig
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Strip Dims Loom Packed
variable {O A X : Type} {P G R S D : Tape} {a : Series O} {x : Series X}
variable {b : Series A}

namespace Rig
variable (z : Rig a P G R S x)

noncomputable def store_r (e : Seal b D) : Rig (b.cart a) (D++P) G R S x :=
  let h := e.split z
  (h.thenDo (Adopt.rotate (layout D) (layout P) _).back).thenDo ((Loom.unite D P).split (Adopt.same _))
noncomputable def store_s (e : Seal b D) : Rig (a.cart b) P G R (S++D) x :=
  -- suffix re-assoc
  let c₀ := x.cart (layout S)
  let c₁ := (layout R).cart c₀
  let c₂ := x.cart c₁
  let c₃ := (layout G).cart c₂
  let c₄ := x.cart c₃
  let l₀ := (Adopt.rotate x (layout S) (layout D)).thenDo ((Adopt.same _).split (Loom.unite S D))
  let l₁ := (Adopt.rotate (layout R) c₀ (layout D)).thenDo ((Adopt.same _).split l₀)
  let l₂ := (Adopt.rotate x c₁ (layout D)).thenDo ((Adopt.same _).split l₁)
  let l₃ := (Adopt.rotate (layout G) c₂ (layout D)).thenDo ((Adopt.same _).split l₂)
  let l₄ := (Adopt.rotate x c₃ (layout D)).thenDo ((Adopt.same _).split l₃)
  ((z.split e).thenDo (Adopt.rotate (layout P) c₄ (layout D))).thenDo ((Adopt.same _).split l₄)
theorem fw (e : Seal b D) (i j) :
    why (store_r z e) (i,j) = why z j := rfl
theorem do_f (e : Seal b D) (i j t) :
    serve (store_r z e) (i,j) t = (i,serve z j t) := by
  apply (store_r z e).cast.injective
  rw [set_r]
  have a (i j) : (store_r z e).cast (i,j) =
      (Union D P (e.cast i,(z.cast j).1),(z.cast j).2) := rfl
  rw [a,a,set_r]
theorem do_b (e : Seal b D) (i j t) :
    serve (store_s z e) (i,j) t = (serve z i t,j) := by
  apply (store_s z e).cast.injective
  rw [set_r]
  let en (i : Dome P G R S X) (j : Pin D) :=
    (i.1,i.2.1,i.2.2.1,i.2.2.2.1,i.2.2.2.2.1,i.2.2.2.2.2.1,Union S D (i.2.2.2.2.2.2,j))
  have a (i j) : (store_s z e).cast (i,j) = en (z.cast i) (e.cast j) := rfl
  rw [a,a,set_r]

noncomputable def corner (e : Axis a P x G x S) :
    Rig (x.cart a) [] P G S x :=
  ((Adopt.same _).split e.view).thenDo (Adopt.omitL _).back
theorem quick (e : Axis a P x G x S) i j :
    why (corner e) (i,j) = (i,e.pair j) := rfl
theorem allset (e : Axis a P x G x S) i j t :
    serve (corner e) (i,j) t = (t.1,e.bridge j t.2) := by rfl
end Rig
open Rig

theorem follower {n} (v : Fin (n+1) → X) (i : Fin n)
    (b : X) :
    Loom.join (v 0,Function.update (fun k : Fin n => v k.succ) i b) =
    Function.update v i.succ b := by
  funext k; refine Fin.cases ?_ (fun k => ?_) k
  · simp [Function.update_of_ne (Ne.symm i.succ_ne_zero)]
  rw [tail_j]
  by_cases h : k=i
  · simp [h]
  simp [h,Fin.succ_inj]
noncomputable def Trig (x : Series X) (d : Tape) {n}
    (i j k : Fin n) :=
  ∃ q : Rig (Track x n) (Rack d i.val) (Rack d (j.val-i.val-1))
      (Rack d (k.val-j.val-1)) (Rack d (n-k.val-1)) x,
    (∀ a,why q a=(a i,a j,a k)) ∧
    ∀ a w,serve q a w=
      Function.update (Function.update (Function.update a i w.1) j w.2.1) k w.2.2

variable {n : ℕ} (d : Tape) (l : Seal x d)
include l
theorem proveA (i k : Fin n) (e : i<k) :
    Trig x d (0:Fin (n+1)) i.succ k.succ := by
  let a := Loom.pickTwo x d l i k e
  have b := a.pos
  have c := a.through
  have y := a.size
  have t₁ : a.middle = k.succ.val-i.succ.val-1 := by simp; omega
  have t₂ : a.after = n+1-k.succ.val-1 := by simp; omega
  have t₃ : a.before = i.succ.val-(0:Fin (n+1)).val-1 := by simp [b]
  unfold Trig
  rw [← t₁,← t₂,← t₃]
  refine ⟨(Loom.step x n).thenDo (Rig.corner a.shape),?_,?_⟩
  · intro t; change Rig.why (Rig.corner _) (t 0,_) = _
    rw [Rig.quick,a.who]
    rfl
  intro t w
  change Loom.join (Rig.serve (Rig.corner _) (t 0,fun k:Fin n => t k.succ) w) = _
  rw [allset,a.put]
  -- apply follower twice after initial
  rw [← follower,← follower]
  -- trouble rewriting RHS both, intervening tail
  congr

theorem proveB (i j k : Fin n) (m : Trig x d i j k) :
    Trig x d i.succ j.succ k.succ := by
  obtain ⟨q,t,z⟩ := m
  have y : j.succ.val-i.succ.val-1=j.val-i.val-1 := by simp
  have u : k.succ.val-j.succ.val-1=k.val-j.val-1 := by simp
  have e : n+1-k.succ.val-1=n-k.val-1 := by simp
  unfold Trig
  rw [e,u,y]
  refine ⟨(step x n).thenDo (Rig.store_r q l),?_,?_⟩
  · intro v; change why (store_r ..) (v 0,_) = _
    rw [fw,t]
    rfl
  intro a w
  change Loom.join (serve (store_r q l) (a 0,fun k => a k.succ) w)=_
  rw [do_f,z,← follower,← follower,← follower]
  congr

theorem depth : {n : ℕ} → ∀ i j k : Fin n, i<j→j<k→Trig x d i j k
| 0,i,_,_,_,_ => i.elim0
| n+1,i,j,k,hs,ht => by
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact False.elim (lt_irrefl _ hs)
    | succ j =>
      induction k using Fin.cases with
      | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) ht)
      | succ k => exact proveA d l j k (Fin.succ_lt_succ_iff.mp ht)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) hs)
    | succ j =>
      induction k using Fin.cases with
      | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) ht)
      | succ k =>
        exact proveB d l i j k (depth _ _ _ (Fin.succ_lt_succ_iff.mp hs)
          (Fin.succ_lt_succ_iff.mp ht))
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Wing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Walsh Strip Strip.Optic Strip.Dims Packed Loom
variable {J X : Type} [Fintype J] [DecidableEq J]
variable (j k : J)
variable {P T G C S Y : Tape} {h g m n b : ℕ}
-- changing all occurrences of a selected row
noncomputable abbrev rebind (x y : Screen h g (Fin n)) : Screen h g (Fin n) :=
  fun i => bind (x i) (y i)
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Stamp
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Walsh Net.Tensor Strip Strip.Dims Strip.Optic Adic Code Dusk Loom Packed Finset Matrix
variable {I J A X Y W : Type}
noncomputable section
variable [Codec X] [Codec Y] [Codec W] [FiniteState W]
theorem select_ (f : W→X→Y) (h : ∀ w,Easy (f w)) :
    Easy (fun v : W×X => f v.1 v.2) := by
  apply Task.finite_select (W:=W×X) Prod.fst
  intro b
  let K := {i : W×X // i.1=b}
  have q := (h b).on (Prod.snd ∘ (Subtype.val : K → _))
  refine (q.mono (b':=fun i=> size i.val) (by
    rintro ⟨⟨x,y⟩,_⟩; simp; omega)).conform (by simp) (by simp) ?_
  rintro ⟨⟨x,y⟩,rfl⟩; rfl

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Guild
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Walsh Net.Tensor Strip Strip.Dims Strip.Optic Packed Loom
open Finset Matrix
variable (J W U : Type) [Fintype J] [DecidableEq J] [Fintype W]

noncomputable section
open Net.Shuttle Net.Motif

variable {J W U}
  {b : ℝ}
variable {N O P : Type} [Fintype N] [DecidableEq N] (l : Layout O N J P)
variable {R : Type} [CommRing R] (c : Quarter R)

-- math clock masks
noncomputable def rising (v : J→Bool) (x : Batch N J) : Clock :=
  ∑ j:J, if v j then 2*weight (fun i:N=>x i j) else 0
noncomputable def offset (v : J→Bool) : Clock :=
  ∑ j, if v j then 1 else 0
noncomputable def ebb (v : J→Bool) (x : Batch N J) : Clock :=
  rising v x+(dim N:Clock)*offset v

theorem step_t (x : B) :
    c.ph (2*readX x) = (Quarter.raySign x:R) := c.shift _

omit [DecidableEq J] in
theorem pack_s (v : J→Bool) : pack c v = c.ph (offset v) := by
  unfold offset pack
  rw [c.of_sum]
  apply Finset.prod_congr rfl; intro _ _
  split <;> simp_all [c.bright]

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Uturn
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset Matrix
variable {I J O T R : Type} [CommRing R] [Fintype J] [DecidableEq J]
variable (l : Lens O (Addr J) T) (c : Quarter R)
noncomputable def mag (x : Addr J) := (2:Clock)*weight x

theorem raize (x : O→R) (u) :
    operate l (Matrix.diagonal (swapSignVec (fun _ : J=>true))) x u =
    c.ph (mag (l u).1)*x u := by
  rw [Strip.Optic.diag]
  unfold mag Walsh.weight swapSignVec
  simp only [Finset.mul_sum,c.of_sum,ite_true, if_true]
  congr 2
  funext i
  exact (c.shift _).symm

end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Moment
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Toom.reply_val _root_.OAI.Computability.IntegerMultiplication.Toom.sumval _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset Matrix
variable {J W U I Q : Type} {σ : ℝ}
variable [Fintype J] [DecidableEq J] [Fintype W]
variable {r : Regime I}
  {Y : I→Q→Prop}
variable (p v : I→Tape) (h g n w : I→ℕ)
variable {S : I→ Type} (s : (i:I)→Series (S i)) (L : I→ℕ)
variable (hp : Told r p)
  (hv : Told r v)
  (d : r.Has fun i => signs (h i) (g i) (n i))
variable (m : ∀ i,(s i).count*(2*(w i+1))≤L i)
noncomputable section

variable (R : Series W)

include hp hv m

-- coefficient arithmetic
omit hp hv m
noncomputable def conf (x : Bits.Word) := fill false (ruler x)
theorem set_t {k} (x : day k) :
    conf (trip x)=trip (0:day k) := by
  apply Bits.word_inject
  · simp [conf,fill_eq]
  simp [conf,fill_eq]
noncomputable def letgo (x : Dusk.Pair) : Dusk.Pair := (conf x.1,conf x.2)
theorem leaves {k} (x : Grain k) : letgo (Dusk.mark x)=Dusk.mark (0:Grain k) :=
  Prod.ext (set_t _) (set_t _)
noncomputable def signOf (b : Bool) (x : Dusk.Pair) := if b then lower x else x
noncomputable def actj : Amount → Dusk.Pair → Dusk.Pair
| .none => letgo
| .unit b => signOf b
| .half b => Dusk.half ∘ signOf b
theorem aglow {k} (x : Grain k) (a : Amount) :
    actj a (Dusk.mark x) = Dusk.mark (a.read (gaunt k).half * x) := by
  cases a with
  | none => simp [actj,leaves]
  | unit b | half b => cases b <;> simp [Amount.read,actj,signOf]
theorem easy_act (a : Amount) : Easy (actj a) := by
  cases a with
  | none =>
    have u : Easy conf := easy_fill _ (Easy.ruler easy_id)
    exact ((Easy.fst.compose u).pair (Easy.snd.compose u))
  | unit b => cases b <;> first | exact (show Easy (@id Dusk.Pair) from easy_id) | exact lower_easy
  | half b => cases b
              · exact half_easy
              exact lower_easy.compose half_easy

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Phase_Dawn
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Phase
open Net Net.Shuttle Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk
open Finset
variable {J W U I Q : Type} {σ : ℝ}
variable [Fintype J] [DecidableEq J] [Fintype W]
variable {r : Regime I}
  {Y : I→Q→Prop}
variable (p v : I→Tape) (h g e w : I→ℕ)
variable {S : I→ Type} (s : (i:I)→Series (S i)) (L : I→ℕ)
variable (hp : Told r p) (hv : Told r v)

noncomputable section
variable (m₀ : ∀ i,1≤e i)
variable (j0 : r.Has fun i=> signs (h i) (g i) (e i-1))
variable (m : ∀ i,(s i).count*(2*(w i+1))≤L i)
variable (u : ∀ i,safe (e i) (width (h i) (g i)))

include m₀
omit m₀
theorem succ_f (e : I→ℕ) (h : ∀ i,1≤e i) :
    ∃ n : I → ℕ, e=fun i=> n i+1 :=
  ⟨fun i=>e i-1,funext fun i=> by specialize h i; dsimp; omega⟩

end
end Phase

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Haze_Padding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Haze
open Net Net.Shuttle Net.Tensor Net.Walsh Strip Strip.Dims Strip.Optic Code Packed Loom Dusk IntegerMultiplication.Phase
open Finset Spindle

variable {J I W U : Type} [Fintype J] [DecidableEq J] [Fintype W]
local notation "θ" => Net.Motif.sigma
variable (R : Series W)
  {r : Regime I}
variable (k : I→ℕ)
variable (v : r.Has (tally ∘ k))

-- mask
noncomputable section
noncomputable def feeder (x : (List Dusk.Pair × Tally) × List Dusk.Pair) :=
  x.2 ++ (Code.cutLists (dial (ruler x.2,x.1.2),x.1.1)).1
theorem fastForward : Easy feeder := by
  let j := ((Easy.ruler (Easy.snd (X:=List Dusk.Pair×Tally) (Y:=List Dusk.Pair))).pair
      (Easy.fst.compose Easy.snd)).compose easy_dial
  exact (Easy.snd.pair
    ((Code.easy_cut (j.pair (Easy.fst.compose Easy.fst))).fstCompose)).compose Easy.append
noncomputable def cutback (x : List Dusk.Pair × List Dusk.Pair) :=
  (cutLists (ruler x.2,x.1)).1
theorem easy_back : Easy cutback :=
  (easy_cut ((Easy.ruler Easy.snd).pair Easy.fst)).fstCompose

variable {T : I→Type} (s : (i:I)→Series (T i))
noncomputable def dwells {S} (a : Series S) (i:S) := (a.index i).val
theorem helpCut {A F : Type} (s : Series A) (a : Series F) (z v : A → Dusk.Pair) (x : F→Dusk.Pair)
    (l : s.count ≤ a.count)
    (h : ∀ i,x (a.index.symm ⟨(s.index i).val,((s.index i).isLt.trans_le l)⟩)=z i) :
    cutback (a.tab x,s.tab v)=s.tab z := by
  unfold cutback cutLists
  simp only [ruler_length,Series.card]
  apply List.ext_getElem (by simp only [Series.card,List.length_take]; simp only [Nat.min_eq_left l])
  intro i r u
  rw [List.getElem_take]
  have t : i < s.count := by simpa only [Series.card] using u
  let y : A := s.index.symm ⟨i,t⟩
  rw [a.get _ ⟨i,t.trans_le l⟩,s.get _ ⟨i,t⟩]
  simpa only [y,Equiv.apply_symm_apply] using h y
end
end Haze

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Half
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Grid.lift_congr _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Strip Net Net.Walsh Dusk
noncomputable section -- Codec Clock
variable {R : Type} [CommRing R] (c : Quarter R)

variable {w : ℕ}

-- 2^l in residue via inverse shift
noncomputable def fill_up (x : Tally × Tally) := (cutLists (x.2,()::x.1)).2
theorem fill_easy : Easy fill_up := by
  exact (easy_cut (Easy.snd.pair (show Easy (fun x:Tally × Tally=> ()::x.1) from by fun_prop))).sndCompose
theorem top (l : Tally) (x : Grain w) (h : l.length≤w+1) :
    Dusk.moon (fill_up (tally w,l),Dusk.mark x) = Dusk.mark ((2:Grain w)^l.length*x) := by
  have e : (fill_up (tally w,l)).length=w+1-l.length := by simp [fill_up,cutLists]
  rw [moonlit w _ _ (by rw [e]; omega),e]
  congr 2
  rw [way,bends _ _ (by omega),Nat.sub_sub_self h]
  -- cast real embedding
  have q : ∀ i,(⟨(2:day w)^i,0⟩ : Grain w)= (2:Grain w)^i := by
    intro i; induction i with
    | zero => simp; rfl
    | succ i ih =>
      rw [pow_succ,pow_succ,← ih]
      ext <;> simp
      all_goals first | rfl | (change 0= _ * (0:day w); simp)
  exact q _

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Earth_Fire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Earth
open Code Loom Strip Strip.Dims Net Net.Tensor Net.Shuttle Net.Walsh Phase Haze Packed Dusk Spindle
open Finset Matrix
variable {I J W L A B R : Type} {r : Regime I}
variable (p b : I→Tape) (h g e w : I→ℕ)
variable (hp : Told r p) (hb : Told r b) (H : r.Has (tally ∘ h))
variable (G : r.Has (tally ∘ g)) (E : r.Has (tally ∘ e)) (V : r.Has (tally ∘ w))

include hp hb H G E

noncomputable section
omit hp hb H G E

include hp hb H G E
variable {T:I→Type} (S : (i:I)→Series (T i)) {U : I→ℕ}
variable (z : ∀ i,(S i).count*(w i+1)≤U i)
variable [Fintype J]
  [Fintype W]
  [DecidableEq J]
  (R₀ : Series W)

omit hp hb H G E in
theorem dayS : ∃ A:ℕ,∀ (l:Tally), size (badge l) ≤ A*(l.length+1) := by
  obtain ⟨a,h⟩ := badge_easy.length -- check
  refine ⟨4*a,fun l=>?_⟩
  apply (h l).trans
  rw [size_tally]; nlinarith

end
end Earth

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Axon_Count
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Axon
open Code Adic Packed Net Net.Walsh Strip.Dims Earth IntegerMultiplication.Fourier Loom
open Finset Matrix
variable {k : ℕ}
noncomputable abbrev light (x:Face k) := Adic.code (alpha x)

noncomputable abbrev crest (x:Face (k+1)) := x 0
noncomputable abbrev stem (x:Face (k+1)) : Face k := fun i=> x i.succ
noncomputable abbrev branch (x: (B × Face k)) : Face (k+1) := join x
theorem stem_b (x:B×Face k) : stem (branch x)=x.2 := funext fun i=> tail_j _ _ i
theorem crest_b (x:B×Face k) : crest (branch x)=x.1 := first_j _ _
theorem glow (x:Face (k+1)) : alpha x = (show Fin 2 from crest x) :: alpha (stem x) := List.ofFn_succ
noncomputable abbrev pin (x : B) : ℕ := (x : Fin 2).val
theorem born (x:Face (k+1)) :
    bold x = 2^k*pin (crest x) + bold (stem x) := by
  have hlen : (alpha (stem x)).length = k := List.length_ofFn
  unfold bold
  rw [glow,List.reverse_cons,cat,List.length_reverse,hlen,code,code]
  simp [pin,Nat.add_comm]; rfl
theorem born_l (x : Face (k+1)) :
    light x = 2*light (stem x)+pin (crest x) := by
  unfold light; rw [glow,code,Nat.add_comm]; rfl
noncomputable def refl_ (x : Face k) : Face k := x ∘ Fin.rev
theorem alpha_refl (x:Face k) : alpha (refl_ x)=(alpha x).reverse := by
  apply List.ext_getElem (by rw [alpha_length, List.length_reverse, alpha_length])
  intro i a b
  simp only [List.getElem_reverse]
  have ha : i < k := by rw [alpha_length] at a; exact a
  have hs : (alpha x).length - 1 - i < k := by rw [alpha_length]; omega
  have hrev : (alpha x).length - 1 - i < (alpha x).length := by
    have hl := alpha_length x
    omega
  rw [show (alpha (refl_ x))[i] = refl_ x ⟨i,ha⟩ from alpha_getElem _ ⟨i,ha⟩]
  rw [show (alpha x)[(alpha x).length - 1 - i]'hrev =
      x ⟨(alpha x).length - 1 - i,hs⟩ from alpha_getElem _ ⟨_,hs⟩]
  change x (Fin.rev ⟨i,ha⟩) = x ⟨(alpha x).length - 1 - i,hs⟩
  have hidx : (Fin.rev ⟨i,ha⟩ : Fin k) = ⟨(alpha x).length - 1 - i,hs⟩ := by
    apply Fin.ext
    dsimp [Fin.rev]
    have hl := alpha_length x
    omega
  exact congrArg x hidx
theorem shine (x:Face k) : light (refl_ x)=bold x := by
  unfold light; rw [alpha_refl]

-- suffix for phase
noncomputable def beyond {k : ℕ} (x:Face k) (i:Fin k) : ℕ := bold x % 2^(k-(i.val+1))
theorem beyond_b (x : Face (k+1)) : beyond x 0=bold (stem x) := by
  unfold beyond
  simp only [Fin.val_zero,Nat.zero_add,Nat.add_sub_cancel_right]
  rw [born,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (vellum _)]
theorem beyond_s (x : Face (k+1)) (i:Fin k) : beyond x i.succ=beyond (stem x) i := by
  unfold beyond
  simp only [born,Fin.val_succ]
  have q : i.val < k := i.isLt
  let t := k-(i.val+1)
  rw [show k+1-(i.val+1+1)=t by unfold t; omega]
  have h : k=t+(i.val+1) := (Nat.sub_add_cancel q).symm
  have e : 2^k=2^t*2^(i.val+1) := by conv_lhs => rw [h,pow_add]
  rw [e,Nat.mul_assoc,Nat.mul_add_mod_self_left]
end Axon

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Axon_Rad
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Axon
open Net Net.Walsh Net.Tensor IntegerMultiplication.Fourier
open Matrix Complex
noncomputable section
noncomputable abbrev R (k:ℕ) (i:ℤ) := phase (2^k) i
theorem R_self (k : ℕ) (i:ℤ) :
    R k ((2^k:ℤ)*i)=1 := by
  rw [R,phase_eq_one]; push_cast
  exact dvd_mul_right ..

theorem down (k : ℕ) (i:ℤ) :
    R (k+1) (2*i)=R k i := by
  unfold R phase
  congr 1
  push_cast; rw [pow_succ]
  field
theorem oddR (k : ℕ) (v:ℤ) (e:Odd v) :
    R (k+1) (v*(2^k:ℤ))=-1 := by
  suffices q : R (k+1) (2^k:ℤ)=-1 by
    rw [← q, R,R,phase_inj]
    obtain ⟨t,rfl⟩ := e
    push_cast
    rw [pow_succ]
    exact ⟨t,by ring⟩
  unfold R phase cis
  rw [show (((2^k:ℤ):ℝ)/(((2^(k+1):ℕ)):ℝ))*(2*Real.pi)=Real.pi from ?_]
  · exact Complex.exp_pi_mul_I
  push_cast; rw [pow_succ]; field

theorem vital (k : ℕ) (q:ℤ) (p:Odd q) (a b:B) :
    R (k+1) (q*pin a*pin b*2^k)= Walsh.F a b := by
  rcases bit_value a with ra|ra <;>
    rcases bit_value b with rb|rb <;> subst a <;> subst b
  · change R _ (q*0*0*_) = (if (0:B)*0=1 then -1 else 1)
    simp [R,phase]
  · change R _ (q*0*1*_) = (if (0:B)*1=1 then -1 else 1)
    simp [R,phase]
  · change R _ (q*1*0*_) = (if (1:B)*0=1 then -1 else 1)
    simp [R,phase]
  change R _ (q*1*1*_) = (if (1:B)*1=1 then -1 else 1)
  simp [oddR k q p]
-- local rule
noncomputable def frequency {k : ℕ} (q : ℤ) (i : Fin k) (x : Face k) :=
  R (k-i.val) (q*pin (x i)*beyond x i)
noncomputable abbrev Mb (k : ℕ) := Mat (Face k) ℂ
noncomputable def lineF (k:ℕ) (q : ℤ) : Mb k :=
  Matrix.of (fun x y => R k (q*light x*bold y))

theorem first {k} (x y : Face (k+1)) (q : ℤ) (p:Odd q) :
    lineF (k+1) q x y =
    lineF k q (stem x) (stem y) *
      (frequency q (0:Fin (k+1)) (Loom.join (crest x,stem y)) *
          (Walsh.F (crest x) (crest y):ℂ)) := by
  unfold lineF frequency
  simp only [Matrix.of_apply]
  -- phase exponent
  let a := pin (crest x); let b := pin (crest y)
  let u := light (stem x); let z := bold (stem y)
  rw [born_l x,born y, beyond_b]
  have e := vital k q p (crest x) (crest y)
  rw [← e]
  simp only [show Loom.join (crest x,stem y) 0 = crest x from Loom.first_j _ _,
    show stem (Loom.join (crest x,stem y))=stem y from stem_b ..,Fin.val_zero,Nat.sub_zero]
  push_cast
  change R _ (q*(2*(u:ℤ)+a)*(2^k*(b:ℤ)+z)) = R _ _ * (R _ _ * R _ _)
  calc
   _ = R (k+1) ((2^(k+1):ℤ)*(q*u*b)+(2*(q*u*z)+(q*a*z+q*a*b*2^k))) := by rw [pow_succ]; ring_nf
   _ = _ := by
     unfold R
     simp only [phase_add]
     rw [show phase (2^(k+1):ℕ) _ = 1 from R_self (k+1) (q*u*b)]
     rw [one_mul]; rw [show phase (2^(k+1):ℕ) (2*(q*u*z)) = _ from down k (q*u*z)]
-- symmetry with tails bits
theorem step {k} (x:Face (k+1)) (i:Fin k) (q :ℤ) :
    frequency q i.succ x = frequency q i (stem x) := by
  simp [frequency,beyond_s, Fin.val_succ]
end
end Axon

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Axon_Factor
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Axon
open Net Net.Walsh Net.Tensor IntegerMultiplication.Fourier
open Matrix Finset
variable {k:ℕ} (i:Fin k)
noncomputable section
-- equality at all positions except one
noncomputable def E (x y : Face k) : Bool :=
  decide (∀ j,j≠i→ x j=y j)
theorem inE (x y : Face (k+1)) :
    E 0 x y=true ↔ stem x=stem y := by
  simp only [E,decide_eq_true_eq]
  constructor
  · intro h; exact funext fun i=> h _ (Fin.succ_ne_zero _)
  intro h j; refine Fin.cases ?_ ?_ j
  · simp
  exact fun i _=> congrFun h _
theorem inEs (x y : Face (k+1)) :
    E i.succ x y = (decide (crest x=crest y)&& E i (stem x) (stem y)) := by
  unfold E
  suffices e : ((∀ j,j≠i.succ→ x j=y j)) ↔ crest x=crest y ∧ ∀ j,j≠i→ stem x j=stem y j by
    by_cases h:crest x=crest y <;> simp [*] -- remove

  constructor
  · intro h
    exact ⟨h _ (Ne.symm i.succ_ne_zero),fun j v=> h _ (by intro e; apply v; exact Fin.succ_injective _ e)⟩
  intro h j; refine Fin.cases (fun _=> h.1) ?_ j
  exact fun i x=> h.2 _ (fun e=> x (congrArg Fin.succ e))

-- one radix-two step
noncomputable def headH (i:Fin k) : Mb k := Matrix.of fun x y =>
  if E i x y then (Walsh.F (x i) (y i)) else 0
noncomputable def layer (q : ℤ) (i : Fin k) : Mb k :=
  diagonal (frequency q i) * headH i
theorem active (q : ℤ) (x y : Face k) :
    layer q i x y = frequency q i x * (if E i x y then Walsh.F (x i) (y i) else 0) := by
  rw [layer, mul_apply,Finset.sum_eq_single x]
  · rw [diagonal_apply,ite_eq_left rfl]; rfl
  · intros; rw [diagonal_apply,ite_eq_right (by grind),zero_mul]
  simp

-- tensor recurrence head/tail
noncomputable def tap (M : Mb k) : Mb (k+1) :=
  Matrix.of fun x y => if crest x=crest y then M (stem x) (stem y) else 0
theorem sum1 (g : Face (k+1) → ℂ) :
    ∑ i,g i = ∑ b:B,∑ x:Face k,g (branch (b,x)) := by
  rw [← Loom.join.sum_comp g, Fintype.sum_prod_type]
theorem stamps (x y : Face (k+1)) : x=y ↔ crest x=crest y ∧ stem x=stem y := by
  simp only [← Prod.ext_iff (x:=(crest x,stem x)) (y:=(crest y,stem y))] -- arg names?
  exact Loom.join.symm.injective.eq_iff.symm

theorem atTap (x y : Face (k+1)) (M : Mb k) :
    tap M x y=if crest x=crest y then M (stem x) (stem y) else 0 := rfl
theorem tree (M S : Mb k) :
    tap (M*S) = tap M * tap S := by
  ext x y
  rw [Matrix.mul_apply,sum1,atTap,mul_apply]
  simp_rw [atTap, crest_b,stem_b,ite_mul,zero_mul]
  rw [Finset.sum_eq_single (crest x)]
  · simp only [ite_true, if_true, mul_ite,mul_zero]
    split <;> simp
  · intro j _ e; simp [Ne.symm e]
  simp
theorem tree1 : tap (k:=k) 1=1 := by
  ext x y
  simp only [atTap,Matrix.one_apply,stamps x y]
  by_cases v : crest x=crest y <;> by_cases e : stem x=stem y <;> simp [v,e]
theorem pulseS (q : ℤ) : layer q i.succ=tap (layer q i) := by
  ext x y
  rw [active,step,atTap,active,inEs]
  by_cases v: crest x=crest y <;> simp [v]

theorem combine (q : ℤ) (h : Odd q) : lineF (k+1) q=tap (lineF k q)*layer q 0 := by
  ext x y
  let r := lineF k q
  rw [first x y q h, mul_apply, sum1]
  simp_rw [atTap,active,stem_b,crest_b,ite_mul,zero_mul]
  rw [Finset.sum_eq_single (crest x)]
  · simp only [ite_true, if_true,inE,stem_b]
    rw [Finset.sum_eq_single (stem y)]
    · rw [ite_eq_left rfl]
    · intro j _ t; simp [t]
    simp
  · intro j _ t; simp [Ne.symm t]
  simp

noncomputable def play (q : ℤ) (l:List (Fin k)) : Mb k :=
  l.foldr (fun i s=>s*layer q i) 1
theorem unfoldP (q:ℤ) (l:List (Fin k)) :
    play q (l.map Fin.succ) = tap (play q l) := by
  induction l with
  | nil=>exact tree1.symm
  | cons i l ih =>
    change play q (l.map Fin.succ)*layer q i.succ=tap (play q l*layer q i)
    rw [ih,pulseS,tree]
theorem persist (q:ℤ) (h:Odd q) :
    play q (layers k) = lineF k q := by
  induction k with
  | zero =>
    simp [play,layers]
    ext x y
    rw [Subsingleton.elim y x]
    change (1 : Mb 0) x x = R 0 (q*0*0)
    simp [Fourier.phase,R]
  | succ k ih =>
    have e : layers (k+1) = (0::(layers k).map Fin.succ) := by rw [layers,layers,List.ofFn_succ,List.map_ofFn]; rfl
    rw [combine _ h,e]
    change play q ((layers k).map Fin.succ)*_=_
    rw [unfoldP,ih]

end
end Axon

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Axon_Tuple
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Fourier.win_bound
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Axon
open Net Net.Tensor Net.Walsh Strip Code IntegerMultiplication.Fourier
open Matrix Finset
variable {k : ℕ} {I : Type} [Fintype I] [DecidableEq I]
noncomputable section
noncomputable abbrev Scr (I : Type) (k : ℕ) := I→Face k
noncomputable def clip (i:Fin k) : Face k ≃ B × (Drop i → B) where
  toFun x := (x i,fun j=> x j.val)
  invFun x := fun j=> if h:j=i then x.1 else x.2 ⟨j,h⟩
  left_inv x := by funext j; dsimp; split <;> simp_all
  right_inv x := by
    refine Prod.ext (by simp) (funext fun j=> ?_)
    exact dite_eq_right j.2
noncomputable abbrev mains (i:Fin k) : Lens (Scr I k) (Walsh.Addr I) (I → Drop i → B) where
  toFun x := (fun j=> (clip i (x j)).1,fun j=> (clip i (x j)).2)
  invFun x := fun j=> (clip i).symm (x.1 j,x.2 j)
  left_inv x := funext fun j=> by simpa only [Prod.mk.eta] using (clip i).symm_apply_apply (x j)
  right_inv x := by
    simp only [Equiv.apply_symm_apply]
variable {R:Type} [CommRing R] (i:Fin k) (M : Tensor.Mat B R)
omit [Fintype I] [DecidableEq I] in
theorem off (x y : Scr I k) :
    (mains i x).2=(mains i y).2 ↔ ∀ v,E i (x v) (y v)=true := by
  simp only [E,decide_eq_true_eq]
  constructor
  · intro t v j h
    exact congrFun (congrFun t v) ⟨j,h⟩
  intro q; exact funext fun v=> funext fun j=> q _ j.val j.2

noncomputable def zoom : Mat (Scr I k) R :=
  mat (fun (_:I)=> Matrix.of (fun x y=> if E i x y then M (x i) (y i) else 0))

omit [DecidableEq I] in
theorem zoomed (x y : Scr I k) :
    zoom i M x y= if (mains i x).2=(mains i y).2 then
      mat (fun (_:I)=>M) (mains i x).1 (mains i y).1 else 0 := by
  classical
  rw [zoom]
  simp only [app,of_apply]
  split
  next h =>
    apply prod_congr rfl; intro j _
    rw [ite_eq_left ((off i x y).1 h _)]; rfl
  next h =>
    obtain ⟨j,e⟩ := not_forall.mp (not_iff_not.mpr (off i x y) |>.mp h)
    apply prod_eq_zero (mem_univ j) (ite_eq_right e)
noncomputable def who (i:Fin k) (x : Scr I k) (v : I) := x v i
noncomputable abbrev replaceAt (i:Fin k) (x:Scr I k) (z : I→ B) : Scr I k :=
  fun v=> Function.update (x v) i (z v)

-- target assembly
variable (q:I→ℤ)
noncomputable def spotM :=
  mat (fun j:I => layer (q j) i)
noncomputable def twine (x:Scr I k) :=
  ∏ j, frequency (q j) i (x j)
omit [DecidableEq I] in
theorem twine_ok (x : Scr I k) :
    ‖twine i q x‖=1 := by
  unfold twine
  simp [norm_prod,frequency,R] -- mathlib normProd?
theorem spot_eq :
    spotM i q = diagonal (twine i q) * zoom i F := by
  unfold spotM layer
  rw [← Tensor.multiply,zoom,headH]
  congr 1
  exact Tensor.diag _

-- exponent as shared r
noncomputable abbrev gloss (x : Scr I k) : ℤ :=
  2^i.val*∑ j:I,q j*(pin (x j i) : ℤ)*beyond (x j) i

theorem wave (x : Scr I k) :
    twine i q x=IntegerMultiplication.Axon.R k (gloss i q x) := by
  unfold twine gloss
  have e (s : Finset I) :
      ∏ j∈s,frequency (q j) i (x j)=
      IntegerMultiplication.Axon.R (k-i.val) (∑ j∈s,q j*(pin (x j i):ℤ)*beyond (x j) i) := by
    induction s using Finset.induction_on with
    | empty=> simp [Axon.R,phase]
    | insert j s h ih=> rw [prod_insert h,sum_insert h,ih]; simp only [Axon.R,frequency,phase_add]
  rw [e]
  generalize (∑ j:I, q j*(pin (x j i):ℤ)*beyond (x j) i)=a
  have h : i.val+(k-i.val)=k := by have := i.isLt; omega
  have b : (2^k : ℕ)=2^i.val*2^(k-i.val) := by rw [← pow_add,h]
  rw [Axon.R,Axon.R,phase,phase,b]
  congr 1
  push_cast
  field_simp

-- apply in order
noncomputable def flick : (Scr I k→ℂ) × Fin k → Scr I k→ℂ :=
  fun v => spotM v.2 q *ᵥ v.1
theorem orderR (l : List (Fin k)) (x : Scr I k→ℂ) :
    l.foldl (fun x i=> flick q (x,i)) x = mat (fun j:I=> play (q j) l) *ᵥ x := by
  induction l generalizing x with
  | nil=>
    change x=mat (fun _=> (1:Mb k)) *ᵥ x
    rw [Tensor.unit,one_mulVec]
  | cons i l ih=>
    rw [List.foldl_cons,ih]
    change mat _ *ᵥ (mat (fun j:I=> layer (q j) i)*ᵥ x)=mat (fun j:I=>play (q j) l*layer (q j) i)*ᵥ x
    rw [mulVec_mulVec,Tensor.multiply]

noncomputable abbrev pix (x:Scr I k) : I→Spot (2^k) := localE k ∘ x
noncomputable def pixel : Scr I k ≃ (I→Spot (2^k)) where
  toFun := pix
  invFun x := (localE k).symm ∘ x
  left_inv _ := by simp [pix,Function.comp_def]
  right_inv _ := by simp [pix,Function.comp_def]
noncomputable def mDFT (x:(I→Spot (2^k))→ℂ) : (I→Spot (2^k))→ℂ :=
  fun v=> (mat (fun j:I=> Matrix.of fun a b:Spot (2^k)=> IntegerMultiplication.Axon.R k (q j*rep a*rep b)) *ᵥ x) v
noncomputable abbrev reface (x:Scr I k) := refl_ ∘ x
theorem use (h:∀ i,Odd (q i)) (x:(I→Spot (2^k))→ℂ) (a:Scr I k):
    ((layers k).foldl (fun x i=> flick q (x,i)) (x ∘ pix)) (reface a) =
      mDFT q x (pix a) := by
  rw [orderR]; simp_rw [persist _ (h _)]
  unfold mDFT
  let m := fun v:I→Spot (2^k)=> mat (fun j:I=> Matrix.of fun c b=> IntegerMultiplication.Axon.R k (q j*rep c*rep b)) (pix a) v * x v
  change ∑ v,mat _ _ v*_ = ∑ v,m v
  rw [← (pixel (I:=I) (k:=k)).sum_comp m]
  apply sum_congr rfl
  intro j _
  unfold m
  congr 1
  unfold mat
  change (∏ v:I,lineF k (q v) (refl_ (a v)) (j v)) = ∏ v:I,Axon.R k ((q v)*(bold (a v):ℤ)*(bold (j v):ℤ))
  apply prod_congr rfl; intro i _
  unfold lineF; simp only [Matrix.of_apply,shine]
end
end Axon

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bits_Multiply
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bits
open Code

theorem vals_multPad (x : Toom.IW) :
    value (multPad x).1=value x.1 ∧ value (multPad x).2=value x.2 := by simp [multPad,fill_eq,value_append]

theorem exact_prod (x) : value (product x) = value x.1*value x.2 := by
  simp [product, (vals_multPad x).1,(vals_multPad x).2]

end Bits

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Signs
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Brief.timeV _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits Iter

theorem abs_whole (s : S) : |whole s|=(value s.2:ℤ) := by unfold whole; rw [abs_mul,tag_v]; simp
theorem normal (s : S) : (whole s).natAbs = value s.2 := by
  exact_mod_cast (show ((whole s).natAbs : ℤ) = (value s.2 : ℤ) from (Int.natCast_natAbs ..).trans (abs_whole s))
theorem neg_r (x : S) : whole (neg x) = -whole x := by
  rcases x with ⟨b,w⟩; cases b <;> simp [whole,neg,tag]

theorem plus_v (p q : S) :
    whole (plus (p,q))=whole p+whole q := by
  unfold plus minusMax
  dsimp only
  by_cases h : p.1=q.1
  · simp [h,whole,takePlus,Bits.add_val,mul_add]
  have e : tag p.1= -tag q.1 := by
    cases w:p.1 <;> cases v:q.1 <;> simp_all [tag]
  simp only [h,decide_false, Bool.cond_false]
  by_cases g : borrow (p,q)=true
  ·
    have k : value p.2 < value q.2 := (more_lt ..).1 g
    rw [g]; unfold takeSub whole
    change tag q.1*(value (Bits.sub (q.2,p.2)).1:ℕ)=_
    rw [Bits.sub_val_le q.2 p.2 k.le]
    rw [Nat.cast_sub k.le,e]; ring
  · have u : value q.2 ≤ value p.2 := Nat.le_of_not_gt (fun e=> g ((more_lt ..).2 e))
    rw [Bool.eq_false_iff.mpr g]
    change tag p.1* (Bits.value (Bits.sub (p.2,q.2)).1:ℕ) = _
    rw [Bits.sub_val_le p.2 q.2 u,Nat.cast_sub u,e,whole,whole,e]; ring

theorem t_small (n : ℕ) (s : S) (e : (whole s).natAbs < 2^n) :
    whole (truncate0 (tally n,s))=whole s := by
  rw [normal] at e
  unfold whole; change tag s.1 * (Bits.value (Bits.sized n _):ℕ)=_
  rw [sized_low,Nat.mod_eq_of_lt e]

theorem shift_ (l : Word) (s) :
    value (l.drop s) = value l / 2^s := by
  induction s generalizing l with
  | zero => simp
  | succ s ih =>
    cases l with
    | nil=>simp
    | cons a v =>
      change value (v.drop s)=_
      simp only [pow_succ',← Nat.div_div_eq_div_mul,value_half,ih]

theorem divpow_v (n) (x : S):
    whole (divpow (tally n,x))=slash n (whole x) := by
  unfold slash; rw [normal]
  unfold whole; unfold divpow
  dsimp only
  unfold cutLists; dsimp only
  rw [tally_length,shift_,signal _ (value x.2) _ (tag_v _) (Nat.div_le_self ..)]

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Tax
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits

variable {I : Type}

variable {A Q Z H : Type} {x : I→ A} {s : I→ℕ} [Codec A] [Codec H] [Codec Q] [Codec Z]
theorem prod_exact (x y : S) :
    whole (prod (x,y))=whole x* whole y := by
  unfold prod whole; dsimp only
  rw [sign_r,Bits.exact_prod,Nat.cast_mul]
  ring
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Moon
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Brief.timeV _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Grid.back _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Code Bits Dusk
variable {k:ℕ}
-- represent signs as Mersenne: valid dept k+1 (including magnitude=2^(k+1)-1) if strictly period via h; else still holds reduce subtract once.
theorem towards (x : S) (h : dept x=k+1) :
    insert x=trip (k:=k) (whole x) := by
  rcases x with ⟨b,w⟩
  have t : w.length=k+1 := h
  cases b <;>
    simp only [insert,Bool.cond_true,Bool.cond_false] <;>
    rw [plan_lt (show (ruler w).length=k+1 by simp [t])]
  any_goals simp only [Bool.cond_true,Bool.cond_false,whole,tag,neg_mul,one_mul,Int.cast_natCast,Int.cast_neg,
    Dusk.shaded]
  all_goals
    have v := value_lt w; have := Dusk.certain k; have := Dusk.period_s k; rw [t] at v; omega

theorem top (w : Word) (h : w.length=k+1) :
    w.reverse.headD false=true ↔ 2^k ≤ value w := by
  rcases List.eq_nil_or_concat w with i|⟨v,b,f⟩
  · simp [i] at h
  · rw [List.concat_eq_append] at f
    subst w
    have t : v.length=k := by simpa using h
    have u := value_lt v; rw [t] at u
    simp [value_append,t]
    cases b <;> simp; omega

theorem mile {z : day k} (h: 0<z.val) :
    (-z).val=period k-z.val := by
  have e : (-z:day k)= ↑(Dusk.period k - z.val : ℕ) := by
    rw [Nat.cast_sub (ZMod.val_lt z).le,ZMod.natCast_val,ZMod.cast_id,ZMod.natCast_self,zero_sub]
  have t : Dusk.period k-z.val < Dusk.period k := Nat.sub_lt (Dusk.certain _) h
  rw [e,ZMod.val_natCast,Nat.mod_eq_of_lt t]
theorem lifted (x:day k) :
    whole (pull (trip x))=lift x := by
  unfold pull
  by_cases e : (trip x).reverse.headD false=true
  · have t := (top _ (trip_length x)).1 e
    unfold lift; rw [trips] at t; rw [e,ite_eq_right (by omega)]
    simp only [Bool.cond_true, whole,tag,neg_one_mul, shaded,trips]
    rw [mile (show 0 < x.val from lt_of_lt_of_le (Nat.pow_pos (by decide)) t)]
  · rw [Bool.eq_false_iff.mpr e]
    have t : x.val< 2^k := Nat.lt_of_not_ge fun t=>e ((top _ (trip_length _)).2 (by rwa [trips]))
    simp [whole,tag,lift,t]
-- pull length always full
theorem pull_len (x:day k): dept (pull (trip x))=k+1 := by
  unfold pull
  cases (trip x).reverse.headD false <;> simp only [Bool.cond_true,Bool.cond_false,dept,trip_length,shaded]

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Bond
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Brief.timeV _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Bits Code Dusk

variable {k : ℕ}
noncomputable def divA (n:ℕ) (x:Cell) : Cell := ⟨slash n x.re,slash n x.im⟩
noncomputable def content (x : Coef) : Cell := ⟨whole x.1,whole x.2⟩
theorem key_M (x y : Coef) : content (timesG (x,y))=content x*content y := by
  unfold content timesG; ext
  · simp [plus_v,prod_exact,neg_r]
  simp [plus_v,prod_exact]

noncomputable def Width (w:ℕ) (x:Coef) := dept x.1=w ∧ dept x.2=w
theorem fit_r (w:ℕ) (x:Coef) : Width w (fit (tally w,x)) :=
  ⟨t_len ..,t_len ..⟩
theorem pullG (x:Grain k) : content (disp (Dusk.mark x))=aspect x :=
  QuadraticAlgebra.ext (lifted x.re) (lifted x.im)
theorem pullW (x: Grain k) : Width (k+1) (disp (Dusk.mark x)) :=
  ⟨pull_len _,pull_len _⟩
theorem spellG (x:Coef) (h : Width (k+1) x) :
    spell x=Dusk.mark (wrapMap k (content x)) := Prod.ext (towards _ h.1) (towards _ h.2)
theorem rest_r (n) (x:Coef) : content (rest (tally n,x))=divA n (content x) :=
  QuadraticAlgebra.ext (divpow_v n x.1) (divpow_v n x.2)
theorem fit_small (n) (x:Coef) (h:focus n (content x)) :
    content (fit (tally n,x))=content x := by
  have H {s:S} (i:|whole s| < (2:ℤ)^n) : (whole s).natAbs< (2:ℕ)^n := by
    rw [← Int.natCast_natAbs] at i
    exact_mod_cast i
  apply QuadraticAlgebra.ext <;> unfold fit content
  · exact t_small n _ (H h.1)
  exact t_small n _ (H h.2)

noncomputable def launch (v : Grain k × Orb) : Grain k :=
  wrapMap k (content (fit (tally (k+1),rest (v.2.1,timesG (disp (Dusk.mark v.1),disp v.2.2)))))
theorem inject (v : Grain k) (p : Orb) :
    adjust (Dusk.mark v,p)=Dusk.mark (launch (v,p)) := by
  have d : ruler (Dusk.mark v).1=tally (k+1) := by simp [ruler,tally,Dusk.mark]
  unfold adjust; dsimp only; rw [d,spellG _ (fit_r _ _)]
  rfl
theorem faithful (n) (v u: Grain k)
    (h : focus k (divA n (aspect v*aspect u))) :
    aspect (launch (v,tally n,Dusk.mark u))=divA n (aspect v*aspect u) := by
  have i := ((rest_r n (timesG (disp (Dusk.mark v),disp (Dusk.mark u)))).trans
    (by rw [key_M,pullG,pullG]))
  let p := rest (tally n,timesG (disp (Dusk.mark v),disp (Dusk.mark u)))
  change content p= _ at i
  have v' : focus (k+1) (content p) := by
    rw [i,focus,tiny,pow_succ]
    have y := pow_pos (show 0<(2:ℤ) by decide) k
    unfold focus tiny at h
    norm_num1 at *
    exact ⟨lt_of_lt_of_le h.1 (by omega),lt_of_lt_of_le h.2 (by omega)⟩
  change aspect (wrapMap k (content (fit (tally _,p))))=_
  rw [fit_small _ _ v',i,recovers _ h]

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Net Net.Walsh Net.Tensor Matrix Finset
variable {I J K R : Type} [Fintype I] [DecidableEq I]
variable {k l : ℕ}
noncomputable section

noncomputable def inside (s : ℝ) (x : Cell) : Prop :=
  |(x.re:ℝ)|≤ s ∧ |(x.im:ℝ)|≤ s
theorem into (x:Cell) : inside ‖toC x‖ x := by
  suffices e : (toC x).re=(x.re:ℝ) ∧ (toC x).im=x.im by
    unfold inside; rw [← e.1,← e.2]; exact ⟨Complex.abs_re_le_norm _,Complex.abs_im_le_norm _⟩
  simp [toC]
theorem short {s:ℝ} (x:Cell) (h:inside s x) (g:s < (2:ℝ)^k) :
    focus k x := by
  change |x.re| < ((2:ℕ):ℤ)^k ∧ |x.im| < ((2:ℕ):ℤ)^k
  constructor
  · exact_mod_cast (h.1.trans_lt g)
  exact_mod_cast (h.2.trans_lt g)

end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Faith
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Finset

theorem rs (p) (x) :
    (toC x/(2:ℂ)^p).re=(x.re:ℝ)/(2:ℝ)^p := by
  rw [show (2:ℂ)^p=↑((2:ℝ)^p) by push_cast; rfl,Complex.div_ofReal]
  simp [toC]
theorem si (p) (x) :
    (toC x/(2:ℂ)^p).im=(x.im:ℝ)/(2:ℝ)^p := by
  rw [show (2:ℂ)^p=↑((2:ℝ)^p) by push_cast; rfl,Complex.div_ofReal]
  simp [toC]

theorem embedded (p:ℕ) (x:Cell) :
    ‖toC (divA p x) - toC x/(2:ℂ)^p‖ ≤ (2:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,rs,si]
  have h (a:Cell) : (toC a).re=(a.re:ℝ) ∧ (toC a).im=(a.im:ℝ) := by simp [toC]
  rw [(h _).1,(h _).2]
  change |((slash p x.re):ℝ)- _|+|((slash p x.im):ℝ)-_|≤_
  linarith [box p x.re,box p x.im]

-- stage phase under normalized post product bounds
open Dusk
variable {k:ℕ}
theorem confident (p:ℕ) (x y:Grain k)
    (h : ‖meaning p k x*meaning p k y‖*(2:ℝ)^p + 2 < (2:ℝ)^k) :
    ‖meaning p k (launch (x,Code.tally p,Dusk.mark y))-meaning p k x*meaning p k y‖ ≤ (2:ℝ)/2^p := by
  let a := aspect x*aspect y
  have H : (toC a)/(2:ℂ)^p /(2:ℂ)^p= meaning p k x* meaning p k y := by
    simp only [a,map_mul,meaning]
    field
  have d := embedded p a
  have u : ‖toC (divA p a)‖ ≤ ‖toC a/(2:ℂ)^p‖ + 2 := by
    have e := norm_add_le (toC a/(2:ℂ)^p) (toC (divA p a)-toC a/(2:ℂ)^p)
    rw [add_sub_cancel ..] at e -- orientation
    linarith
  have e : ‖toC a/(2:ℂ)^p‖= ‖meaning p k x * meaning p k y‖ * 2^p := by
    simp only [← H,norm_div,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
    field
  rw [meaning,faithful p _ _ (by
    change focus k (divA p a)
    apply short _ (into _)
    rw [e] at u; linarith)]
  rw [← H, ← sub_div,norm_div,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  gcongr
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Choice
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
open Code Code.Iter
variable {L:ℕ} (p: Equiv.Perm (Fin L))
theorem branches (g : List Coat) (x : Coat) :
    let v := twig (g,x)
    (v=x ∨ v∈g) ∧ ∀ w,w∈x::g→ v.1.length≤ w.1.length := by
  induction g generalizing x with
  | nil=> simp [twig]
  | cons b g ih =>
    change let v:= twig (g,shade (x,b)); (v=x ∨ v∈b::g) ∧ ∀ w,w∈x::b::g→v.1.length≤ w.1.length
    unfold shade small
    by_cases h : b.1.length<x.1.length
    · obtain ⟨v,t⟩ := ih b
      simp only [h, decide_true, Bool.cond_true]
      refine ⟨List.mem_cons.mp ?_,?_⟩
      · apply List.mem_cons_of_mem x
        rcases v with v|v
        · rw [v]; simp
        simpa using (List.mem_cons_of_mem b v)
      intro w u
      rcases List.mem_cons.mp u with u|u
      · subst w; exact (t b (by simp)).trans h.le
      exact t w u
    obtain ⟨v,t⟩ := ih x
    simp only [h,decide_false,Bool.cond_false]
    constructor
    · exact v.imp_right (List.mem_cons_of_mem _)
    intro w u
    rcases List.mem_cons.mp u with u|u
    · subst w; exact t _ (by simp)
    rcases List.mem_cons.mp u with u|u
    · subst w; exact (t _ List.mem_cons_self).trans (le_of_not_gt h)
    exact t _ (List.mem_cons_of_mem _ u)

end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Lace
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
open Net.Walsh Net.Tensor Finset Matrix
variable (J F U : Type)
variable {J F U}
namespace Pin
variable (p : Pin J F U)
theorem dx_s x k : dx p (ret p x) k = dx p x k := by simp [dx,ret]
theorem lo_h x k : lo p (ret p x) k = hi p x k := by simp [lo,ret,hi]
theorem hi_l x k : hi p (ret p x) k = lo p x k := by
  simp [hi,ret,lo,show (1:B)+1=0 by decide]

variable [Fintype J] [DecidableEq J] [Fintype F] [Fintype U]
omit [Fintype J] [DecidableEq J] in
theorem q_s x : q p (ret p x) = q p x := by simp [q,dx_s,lo_h,hi_l,mul_comm]
omit [DecidableEq J] in
theorem p_dot (x y : Addr J) :
    x ⬝ᵥ y = (∑ k,dx p x k * dx p y k)+
             ∑ k,(lo p x k * lo p y k+hi p x k * hi p y k) := by
  let f := fun j => x j*y j
  unfold dotProduct
  change ∑ i, f i = _
  rw [← p.sum_comp f,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [duo] -- duo B
  rfl
omit [DecidableEq J] in
theorem p_ret (x y: Addr J) :
    x ⬝ᵥ ret p y = ret p x ⬝ᵥ y := by
  rw [p_dot p,p_dot p]
  simp_rw [dx_s,lo_h,hi_l]
  simp only [add_comm (lo _ _ _ * hi _ _ _)]
omit [DecidableEq J] in
theorem quadr (x y : Addr J) :
    q p (x+y) = q p x + q p y + exp2 (x ⬝ᵥ ret p y) := by
  rw [q,q,q,p_dot p]
  simp_rw [dx_s,lo_h,hi_l,map_add,map_sum]
  have d (i : F) : dx p (x+y) i = dx p x i+dx p y i := rfl
  have h (i:U) : hi p (x+y) i = hi p x i+hi p y i := rfl
  have l (i:U) : lo p (x+y) i = lo p x i+lo p y i := rfl
  simp_rw [d,h,l, polar,add_mul,mul_add,map_add, Finset.sum_add_distrib,mul_comm (lo p y _)]
  abel

-- reindex address by pairs
noncomputable abbrev Twin : Type := B×B

noncomputable def chooseB (k:Twin) (b:B) : B := if b=0 then k.1 else k.2
noncomputable def tile (x : Addr J) : Addr F × (U→Twin) := (dx p x,fun k=> (lo p x k,hi p x k))
noncomputable def spin (x : Addr F × (U→Twin)) : Addr J :=
  Sum.elim x.1 (fun v=> chooseB (x.2 v.1) v.2) ∘ p.symm
omit [Fintype J] [DecidableEq J] [Fintype F] [Fintype U] in
theorem spin1 x k : dx p (spin p x) k = x.1 k := by simp [spin,dx,alone]
omit [Fintype J] [DecidableEq J] [Fintype F] [Fintype U] in
theorem spin_l x k : lo p (spin p x) k = (x.2 k).1 := by simp [spin,lo,mate,chooseB]
omit [Fintype J] [DecidableEq J] [Fintype F] [Fintype U] in
theorem spin_h x k : hi p (spin p x) k = (x.2 k).2 := by simp [spin,mate,hi,chooseB]
noncomputable def twin : Addr J ≃ Addr F × (U→Twin) where
  toFun := tile p
  invFun := spin p
  left_inv x := by
    funext i
    obtain ⟨i,rfl⟩ := p.surjective i
    cases i with
    | inl i => exact spin1 p _ _
    | inr v =>
      rcases v with ⟨i,b⟩
      rcases bit_value b with e|e
      · subst b; exact spin_l p _ _
      subst b; exact spin_h p _ _
  right_inv x := by
    exact Prod.ext (funext (spin1 p x)) (funext fun k=> Prod.ext (spin_l p x k) (spin_h p x k))

end Pin
-- methods dot and W
variable {R:Type} [CommRing R] (c : Quarter R)
namespace Pin
variable [Fintype J] [DecidableEq J] [Fintype F] [Fintype U] [DecidableEq F] [DecidableEq U]
variable (p : Pin J F U)
noncomputable def G : R := ∑ x,D c p x
theorem gauss_lace :
    G c p = (1+c.i)^Fintype.card F*(2:R)^Fintype.card U := by
  rw [G,← (twin p).symm.sum_comp (D c p)]
  have e (v : Addr F × (U→Twin)) :
      D c p ((twin p).symm v) = (∏ i,c.ph (digit (v.1 i)))*∏ i,c.ph (exp2 ((v.2 i).1*(v.2 i).2)) := by
    unfold D q
    simp only [c.of_add,c.of_sum]
    change (∏ i : F,c.ph (digit (dx p (spin p v) i)))* (_)= _
    simp only [spin1]
    change _ * (∏ i,c.ph (exp2 (lo p (spin p v) i * hi p (spin p v) i))) = _
    simp only [spin_l,spin_h]
  rw [Fintype.sum_prod_type]
  simp_rw [e]
  rw [← Finset.sum_mul_sum]
  rw [← Fintype.prod_sum (fun (_:F) (b:B)=> c.ph (digit b)),← Fintype.prod_sum (fun (_:U) (x:Twin)=> c.ph (exp2 (x.1*x.2)))]
  have a : (∑ b:B,c.ph (digit b))=1+c.i := by
    rw [duo,show digit 0 = 0 by decide,show digit 1=1 by decide]; simp
  have r : (∑ x:Twin,c.ph (exp2 (x.1*x.2)))=(2:R) := by
    rw [Fintype.sum_prod_type]
    simp_rw [duo]
    simp only [mul_zero,mul_one,map_zero,c.null,c.shift,Quarter.sing]
    ring
  simp only [r,a]
  simp
end Pin
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Flux
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock _root_.OAI.Computability.IntegerMultiplication.Phase.instFiniteStateClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Dusk.halve _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.advance _root_.OAI.Computability.IntegerMultiplication.Strip.Optic.pipe_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain.Pin
open Net.Walsh Net.Tensor Finset Matrix
variable {J F U R:Type} [Fintype J] [DecidableEq J] [Fintype F] [Fintype U]
variable [CommRing R] (c : Quarter R)
variable (p : Pin J F U)
omit [DecidableEq J] in
theorem Walsh_at (x y : Addr J) :
    (WalshM : Net.Walsh.Field J R) x y = c.ph (exp2 (x ⬝ᵥ y)) := by
  simp only [WalshM,Net.Tensor.app,dotProduct,map_sum,c.of_sum]
  apply Finset.prod_congr rfl
  intro i _
  rcases bit_value (x i * y i) with h|h
  · show (if x i*y i=1 then -1 else 1) = _
    rw [h,show exp2 0=0 by decide,c.null,ite_eq_right (by decide)]
  show (if x i*y i=1 then -1 else 1) = _
  rw [h,show exp2 1=2 by decide, c.moon, ite_eq_left rfl]

-- complete square reindex
noncomputable def shad (x : Addr J) : Equiv.Perm (Addr J) :=
  {
    toFun := fun y => y+x
    invFun := fun y => y+x
    left_inv y := by simp [add_assoc]
    right_inv y := by simp [add_assoc]
  }
-- square entries via translation sum
theorem f2 (x y : Addr J) :
    (charm c p * charm c p) x y =
      G c p * c.ph (-q p x) * WalshM (ret p x) y := by
  let t := ret p (x+y)
  have z (b : Addr J) :
      charm c p x b * charm c p b y =
        D c p (b+t)*c.ph (-q p x)*WalshM (ret p x) y := by
    simp_rw [chi,Walsh_at c, D,← c.of_add]
    apply congrArg c.ph
    rw [quadr p, show ret p t = x+y from retain p _, q_s p,quadr p,
        dotProduct_add,map_add,dotProduct_comm x, p_ret]
    have : -(exp2 (ret p x ⬝ᵥ y):Clock) = exp2 (ret p x ⬝ᵥ y) := by
      generalize ret p x ⬝ᵥ y = w
      revert w; decide
    -- Clock Abel. Q(b+t)=q b + q x + q y + exp2 xPy + exp2 b(x+y), double
    nth_rw 1 [← this]
    abel
  rw [Matrix.mul_apply]
  simp_rw [z]
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact congrArg (fun b=> b * _ * _) (Equiv.sum_comp (shad t) (D c p))

theorem f3 (x y : Addr J) :
    (charm c p * charm c p * bar c p) x y =
      if ret p x=y then G c p else 0 := by
  have h := congrFun (congrFun (WM c (J:=J)) (ret p x)) y
  rw [Matrix.mul_apply,Matrix.one_apply] at h
  rw [Matrix.mul_apply]
  simp_rw [rho,f2]
  have e (b : Addr J) : G c p*c.ph (-q p x)*WalshM (ret p x) b *
        (WalshI c b y*D c p y) =
      (G c p * c.ph (-q p x)*D c p y) * (WalshM (ret p x) b * WalshI c b y) := by ring
  simp_rw [e,← Finset.mul_sum,h]
  split
  next yy =>
    rw [← yy,mul_one,D,q_s,mul_assoc,← c.of_add,neg_add_cancel,c.null,mul_one]
  simp

theorem slake : c.streak false * (1+c.i) = 1 := by
  unfold Quarter.streak
  simp only [Bool.false_eq_true, ite_false, if_false]
  rw [mul_assoc, show ((1-c.i)*(1+c.i))=(2:R) from by linear_combination -c.ii, mul_comm, c.twice'']

end Curtain.Pin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Curtain_Reflection
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Curtain
open Code Dusk Loom Earth Strip Strip.Dims Strip.Optic Pin
open Adic Net Net.Tensor Net.Walsh Phase Packed Haze
open Matrix Finset

noncomputable section

variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R : Series W)
variable {r : Regime I} (p v : I→Tape) (K e m w U f z : I→ℕ) {T:I→ Type} (s : (i:I)→Series (T i))
variable (hp : Told r p)
  (hv : Told r v)
variable (H : r.Has (tally ∘ K)) (n : r.Has (tally ∘ e)) (B : r.Has (tally ∘ m)) (y : r.Has (tally ∘ w))
variable (l : ∀i,1≤e i) (m0 : ∀i,m i≤K i)
variable (t : ∀ i,(s i).count*(w i+1)≤U i) (a₀ : ∀i,safe (e i) (K i)) (h : ∀i,e i≤w i+1)

theorem sendV {g u v : I→ℕ} (u0 : r.Has (tally ∘ g))
    (v0 : r.Has (tally ∘ v)) (e : r.Has (tally ∘ u)) :
    r.Has (tally ∘ V v g u) := by
  let y := (u0.pair v0).thenDo (chamber (X:=Tally))
  have p' (x y : Tally) : (x.map (fun _=> y)).flatten=tally (x.length*y.length) := by
    induction x with
    | nil => simp [tally]
    | cons _ x ih =>
      rw [List.map_cons,List.flatten_cons, ih,List.length_cons,Nat.add_mul]
      nth_rw 1 [← Code.recover_tally y]
      simp [Dims.mergeTally,Nat.add_comm]
  have χ : r.Has (fun i=> tally (g i*v i)) := by
    simpa only [p',tally_length,Function.comp_def] using y.ez Easy.flatten
  have q := (χ.pair e).ez Easy.append
  simpa only [Function.comp_def,Dims.mergeTally,V] using q

end
end Curtain

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Staff_Tabs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Staff
open Code Strip Loom Iter
variable {I : Type} (n : I→ℕ) {r : Regime I}

variable (q : Realizes r n)
include q

theorem stampGauge :
    Dom (fun i:Across n=>r.scale i.1) (fun i=> (send (box i.2.val)).count) := by
  refine (((Dom.const _ 2).mul ((diameter n q).map (Sigma.fst : Across n→I))).add (Dom.const _ 1)).mono ?_
  intro i; change size (tally _) ≤ _; rw [size_tally,tally_length]
  have : i.2.val<n i.1 := i.2.isLt
  omega
omit q in
noncomputable abbrev signal (q : Realizes r n) := onboard r
    (fun i (x:Fin (n i))=> send (box x.val)) (stampGauge n q)

theorem sendRoof (v:I→ Tree) (e : r.Small v) : (signal n q).Small (v ∘ (at_ n)) :=
  onboard_small _ (stampGauge n q) _ e
theorem landing (m:I→ℕ) (e : Realizes r m) :
    Realizes (signal n q) (m ∘ (at_ n)) := sendRoof n q (fun i=>send (box (m i))) e
theorem floor_ :
    Realizes (signal n q) (fun (x:Across n)=>x.2.val) :=
  onboard_hat _ (stampGauge n q)

-- Rip -> Regime.Small at polynomial n,l
variable {x t : I → ℕ}
omit q in
theorem artis (x₁:Dom r.scale x) (t₁:Dom r.scale t) {z:I→Tree} (h:Rip r x t r.header z) :
    r.Small z := by
  obtain ⟨k,⟨a,b,e,c,C⟩,d⟩ := h
  have u : Dom r.scale (fun i=>c*(x i*(t i+(r.scale i+1)^k))) :=
    (Dom.const _ _).mul (x₁.mul (t₁.add (((Dom.base _).add (Dom.const _ 1)).pow k)))
  refine ⟨b,u.mono ?_,e⟩
  intro i
  specialize C i; unfold mass at C
  exact_mod_cast (show (b i:ℝ)≤_ from (le_trans (by linarith : (b i:ℝ)≤_+1) C)) -- normalize mass
omit q in
theorem native {t_ : ℕ} {O : Type} (v : Fin t_ → O) :
    (Series.natural t_).tab v=List.ofFn v := by
  apply List.ext_getElem (by simp [Series.card])
  intro i hi h
  rw [List.getElem_ofFn,Series.get (i:=⟨i,_⟩)]
  · rw [Series.index_symm, Series.get_natural (t_) (i:=⟨i,_⟩)]
  all_goals simp only [Series.card, Series.count_natural,List.length_ofFn] at *; simp_all
variable {X:Type} [Codec X]
-- extract all computed tallies from anywhere, or List etc arbitrary Codec
theorem harvest (v:(i:I)→ Fin (n i)→ X)
    (h : (signal n q).Has (fun i:Across n=> v i.1 i.2)) :
    r.Has fun i=> List.ofFn (v i) := by
  let s i := Series.natural (n i)
  let A (i:I) (x:Local n i) := send (box x.val)
  let a i := n i +1
  have np i : 1≤a i := by unfold a; omega
  -- generate index sequence as primary
  have index : r.Has (fun i=> List.ofFn fun x:Fin (n i)=> box x.val) := by
    have e := (show r.Has (tally ∘ n) from q).thenDo poly_line
    simpa only [Function.comp_def,lined] using e
  have offer : r.Small (stackRun s A) := by
    unfold stackRun A; simp only [stripe_eq',s,native]; exact index
  obtain ⟨y,of_⟩ := Rip.header (l:=fun _=>0) np offer
  obtain ⟨u,HH⟩ := Rip.header (l:=fun _=>0) np (show r.Small r.header from Regime.self)
  -- clone header via spread
  let c := r.header
  have t₀ : r.Small (fun i=> Tree.fork (send (box (n i))) (c i)) :=
    Regime.Small.pair (k:=fun i=>send (box (n i))) q Regime.self
  obtain ⟨f,t⟩ := Rip.header (l:=fun _=>0) np t₀
  obtain ⟨k,D,e⟩ := r.gauge
  let W k' := mass r a (fun _=>0) k'
  have a0 : Carries (W (k+f)) c (stackRun s (fun i _=> c i)) := by
    have i : (fun i:I=> tally ((s i).count))=box ∘ n := by funext; simp [s,box]
    have u x : (s x).count=n x := Series.count_natural _
    apply spread s _
    · simp_rw [u]; exact t.larger (mass_le (by omega : f≤k+f))
    refine ⟨D, fun i => le_trans ?_ (mul_le_mul_of_nonneg_left (mass_le (by omega : k≤k+f) i) (Nat.cast_nonneg _))⟩
    rw [u]
    have j : ((c i).count:ℝ) ≤ (D:ℝ)*((r.scale i:ℝ)+1)^k := by exact_mod_cast e i
    change _ ≤ (D:ℝ) * W k i
    calc
     _ ≤ ((n i:ℝ)+1) * ((D:ℝ)*((r.scale i:ℝ)+1)^k) := by gcongr
     _ = _ := by unfold W mass a; push_cast <;> ring
  have tp : Rip r a (fun _=>0) c (stackRun s (fun i x=> Tree.fork (c i) (A i x))) :=
    Rip.coalesce _ _ (p:=⟨k+f,a0⟩) ⟨y,of_⟩
  obtain ⟨m,M⟩ := Rip.header (l:=fun _=>0) (r:=signal n q) (n:=fun _=>1) (fun _=>le_rfl) h
  let P (i:I) := mass r (fun _=>1) (fun _=>0) m i
  let T (i:I) (a:Local n i) := send (v i a)
  have H := liftoff s (fun i x=> Tree.fork (c i) (A i x)) T P M
  have m₁ (i): (s i).count*(P i)+1 ≤ (2:ℝ)*W m i := by
    simp only [s,Series.count_natural]
    have E : (1:ℝ)≤ ((r.scale i:ℝ)+1)^m := one_le_pow₀ (by simp)
    simp only [W,P,a,mass]; push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) (n i)]
  have H0 : r.Small (stackRun s T) :=
    artis ((diameter n q).add (Dom.const _ 1)) (Dom.const _ 0)
      (tp.chain ⟨m,H.times (unit_mass np m) 2 (by simpa using m₁)⟩)
  unfold stackRun T s at H0
  simp only [stripe_eq',native] at H0
  exact H0
end Staff

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Gather
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Code Strip Dims Adic Packed Net Net.Walsh Earth IntegerMultiplication.Fourier Staff Loom Axon
open Matrix Finset
variable (f g k m : ℕ)
noncomputable section

noncomputable abbrev row := Fin f→Block 2 (Ht g k m)
noncomputable abbrev Eye (x : row f g k m) : Axon.Scr (Fin f) (Ht g k m) := layBit _ ∘ x
noncomputable def eye : row f g k m≃Axon.Scr (Fin f) (Ht g k m) where
  toFun := Eye f g k m
  invFun x := (layBit _).symm ∘ x
  left_inv _ := by simp [Eye,Function.comp_def]
  right_inv _ := by simp [Eye,Function.comp_def]
noncomputable abbrev Deck (f k : ℕ) := Fin f → Block 2 k
noncomputable abbrev useD (f k : ℕ) := Track (line 2 k) f
noncomputable abbrev col := (Fin g→Deck f k)× Deck f m
noncomputable abbrev colT := (Track (useD f k) g).cart (useD f m)

noncomputable abbrev cup : Adopt (Track (useD f k) g) (line 2 (g*(f*k))) :=
  ((equate (atoms f k) g).thenDo (atoms ..)) -- args?
noncomputable def valve : Adopt (colT f g k m) (line 2 (Len f g k m)) :=
  (((cup f g k).split (atoms f m)).thenDo (splint ..)).thenDo (castN 2 _ _ (len_alt ..))
variable {f g k m}

theorem cast_bit {t y : ℕ} (h : t=y) (x : Block 2 t) (i : Fin t) :
    layBit y ((castN _ _ _ h).cast x) ((finCongr h) i)=layBit _ x i := by
  subst y; rfl

noncomputable abbrev Enact (x : col f g k m) (a : Grind f g k m) : B :=
  a.2.elim (fun s=> layBit _ (x.1 s.1 a.1) s.2) (fun t=> layBit _ (x.2 a.1) t)
-- physical col semantics corpus
noncomputable def legend : col f g k m ≃ Scr (Fin f) (Ht g k m) where
  toFun x i j := Enact x (i,(knot g k m).symm j)
  invFun x := (fun j i=> (layBit k).symm (fun v=> x i (knot _ _ _ (.inl (j,v)))),
               fun i=> (layBit m).symm (fun v=> x i (knot _ _ _ (.inr v))))
  left_inv x := by
    refine Prod.ext (funext fun j=> funext fun i=> ?_) (funext fun i=>?_)
    all_goals simp [Enact]
  right_inv x := by
    funext i j
    obtain ⟨j,rfl⟩ := (knot g k m).surjective j
    rcases j with ⟨q,j⟩|j <;> simp [Enact]
theorem wears (x : col f g k m) (i : Grind f g k m):
    legend x i.1 (knot g k m i.2)=Enact x i := by simp [legend,Enact] -- typo
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Swap
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Code Strip Dims Adic Packed Net Net.Walsh Earth IntegerMultiplication.Fourier Staff Loom Axon Curtain Phase Dusk
open Matrix Finset

noncomputable section
-- package parameters for effect
variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R₁ : Series W)
variable {r : Regime I} (p t : I→Tape) (N K e m w : I→ℕ)
variable (s : Slice r N K e m w)
variable {A : I→Type} (z : (i:I)→ Series (A i))
variable (U : I→ℕ) (u : ∀ i,(z i).count*(w i+1)≤U i)
include R₁ s u
-- orientation generic fast lifts any sparse permutation for which width & spectral meet.
omit s
variable (f g j y : I→ℕ) (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (data_ : Slice r (norm f g j y) K e m w)
noncomputable abbrev zone (i:I) := Phase.order (p i) (t i) (colT (f i) (g i) (j i) (y i))
noncomputable abbrev pos (i:I) := Base (p i) (t i) (row (f i) (g i) (j i) (y i))
noncomputable abbrev group (i:I) := Base (p i) (t i) (col (f i) (g i) (j i) (y i))
noncomputable abbrev source (i:I) := Base (p i) (t i) (Scr (Fin (f i)) (Ht (g i) (j i) (y i)))
noncomputable abbrev rowMap (i:I) : pos p t f g j y i ≃ source p t f g j y i :=
  (.refl _ : Equiv.Perm _).prodCongr ((eye _ _ _ _).prodCongr (Equiv.refl _))
noncomputable abbrev colMap (i:I) : group p t f g j y i ≃ source p t f g j y i :=
  (.refl _ : Equiv.Perm _).prodCongr (legend.prodCongr (Equiv.refl _))
noncomputable abbrev vS (i:I) : Adopt (zone p t f g j y i) (spec p t (norm f g j y) i) :=
  (Adopt.same _).split ((valve ..).split (Adopt.same _))
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Inlet
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Code Strip Dims Strip.Optic Adic Packed Net Net.Tensor Net.Walsh Phase Haze Staff Loom Axon Earth
open Dusk
open Matrix Finset
noncomputable section
variable {A Z R:Type} {p t:Tape} {s:Series A} {L f k : ℕ}
variable [CommRing R]
-- update Deck implementation common position
noncomputable def freeze (i:Fin k) (x:Deck f k) (v:Fin f→B) : Deck f k :=
  fun j=> (layBit k).symm (Function.update (layBit k (x j)) i (v j))

-- logical vs physical. r_i spectator decomposed separately using lens onto complete universe.
variable {e : A ≃ Z × Scr (Fin f) L} {b : Fin L} {v : Fin k}
structure Stream (M : Slot s p (useD f k) t) (e : A ≃ Z×Scr (Fin f) L) (b : Fin L) (v : Fin k) : Prop where
  can (a j) : layBit k (M.read a j) v=(e a).2 j b
  report (a) (y:Walsh.Addr (Fin f)) :
    e (M.alter a (freeze v (M.read a) y))=((e a).1,replaceAt b (e a).2 y)

noncomputable def logic (M : Tensor.Mat B R) (x:Z×Scr (Fin f) L→R) : Z × Scr (Fin f) L→R :=
  fun i=> (zoom b M *ᵥ (fun a=>x (i.1,a))) i.2
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Compass
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Loom Strip.Dims Code Adic Packed Net Net.Tensor Net.Walsh Earth Staff Phase Axon
variable {p t:Tape} {f g k m : ℕ}
noncomputable section

noncomputable abbrev st (f k:ℕ) := Adic.field 2 (f*k)
noncomputable abbrev deckland (f k:ℕ) : Seal (useD f k) (st f k) := atoms f k
noncomputable abbrev spanned (i:Fin g) : Single (useD f k) (st f k) g i := Loom.pick _ _ (deckland f k) _
noncomputable abbrev colH (u:Fin g) := (spanned (f:=f) (k:=k) u).shape.exit (deckland f m)
noncomputable abbrev colT' := (Slot.sole (useD f m)).enter (cup f g k)
theorem learn (v : Fin g) (x : col f g k m) :
    (colH v).read x=x.1 v :=
  (Slot.exit_read ..).trans (Single.who ..)
theorem classT (x : col f g k m) :
    colT'.read x = x.2 := rfl
theorem learn_r (u : Fin g) (x : col f g k m) (v) :
    (colH u).alter x v=(Function.update x.1 u v,x.2) := by
  rcases x with ⟨w₁,w₂⟩; exact (Slot.exit_alter ..).trans (congrArg (fun v=> (v,w₂)) (Single.put ..))
theorem classT_r (x : col f g k m) (v):
    colT'.alter x v = (x.1,v) := by
  rcases x with ⟨i,c⟩; exact Slot.enter_alter ..

-- under p t
noncomputable abbrev baz (p t : Tape) (f g k m : ℕ) := Base p t (col f g k m)
noncomputable def tucked {K : ℕ} {v b : Tape} (d : Slot (colT f g k m) v (useD f K) b) :
    Slot (Loom.Board p (colT f g k m) t) (p++v) (useD f K) (b++t) :=
  (d.exit (Adopt.same _)).enter (Adopt.same _)
theorem tucked_r {K : ℕ} {v b : Tape} (d : Slot (colT f g k m) v (useD f K) b)
    (x : baz p t f g k m) :
    (tucked d).read x=d.read x.2.1 := rfl
theorem tucked_w {K : ℕ} {v b:Tape} (d : Slot (colT f g k m) v (useD f K) b)
    (x : baz p t f g k m) (y) :
    (tucked d).alter x y=(x.1,d.alter x.2.1 y,x.2.2) := by
  rcases x with ⟨x,w,u⟩
  rw [tucked,Slot.enter_alter,Slot.exit_alter]
noncomputable def browser : baz p t f g k m≃(Pin p × Pin t) × Scr (Fin f) (Ht g k m) where
  toFun x := ((x.1,x.2.2),legend x.2.1)
  invFun x := (x.1.1,legend.symm x.2,x.1.2)
  left_inv x := by simp
  right_inv x := by simp

-- export
noncomputable abbrev colPrefix (i:Fin g) := Rack (st f k) (spanned (f:=f) (k:=k) i).before
noncomputable abbrev colPost (i:Fin g) := Rack (st f k) (spanned (f:=f) (k:=k) i).after ++ st f m
noncomputable abbrev colStart (f g k:ℕ) := Adic.field 2 (g*(f*k)) ++ []
noncomputable def notch (i:Fin g) : Slot (Phase.order p t (colT f g k m)) (p++colPrefix (f:=f) (k:=k) i) (useD f k)
    ((colPost (f:=f) (k:=k) (m:=m) i)++t) := tucked (colH i)
noncomputable def final_ : Slot (Phase.order p t (colT f g k m)) (p++colStart f g k)
    (useD f m) ([]++t) := tucked colT'

theorem sees (u:Fin g) (j : Fin k) :
    Stream (notch (p:=p) (t:=t) (f:=f) u) (browser (m:=m))
      (knot g k m (.inl (u,j))) j where
  can x s := by rw [notch,tucked_r,learn]; exact (wears x.2.1 (s,.inl (u,j))).symm
  report x y := by
    set e := knot g k m with de
    change ((_,_),legend _)=((_,_),_)
    rw [notch,tucked_w,learn_r,tucked_r,learn]
    dsimp only
    congr 1; funext s i
    obtain ⟨i,rfl⟩ := e.surjective i
    rcases i with ⟨q,l⟩|l
    · change legend _ s (e (.inl (q,l)))=Function.update (legend x.2.1 s) ((knot g k m) _) (y s) _
      rw [show ∀ x,legend x s (e (.inl (q,l)))=layBit _ (x.1 q s) l from fun x=>wears x (s,.inl (q,l))]
      dsimp only [Prod.fst]
      by_cases h : q=u
      · subst q; rw [Function.update_self]
        change layBit _ ((layBit _).symm _) _=_
        rw [Equiv.apply_symm_apply]
        by_cases h:l=j
        · subst l
          rw [Function.update_self]
          change y s = Function.update (legend x.2.1 s) (e (.inl (u,j))) (y s) (e (.inl (u,j)))
          rw [Function.update_self]
        rw [Function.update_of_ne h,Function.update_of_ne (show e (.inl (u,l)) ≠ e (.inl (u,j)) by simp [h])]
        exact (wears x.2.1 (s,.inl (u,l))).symm
      rw [Function.update_of_ne h,Function.update_of_ne (show e (.inl (q,l))≠e (.inl (u,j)) by simp [h])]
      exact (wears x.2.1 (s,.inl (q,l))).symm
    · change legend _ s (e (.inr l))=Function.update (legend x.2.1 s) ((knot g k m) _) (y s) _
      rw [Function.update_of_ne (show e (.inr l)≠e (.inl (u,j)) by simp)]
      rw [show ∀ (x:col f g k m),legend x s (e (.inr l))=layBit _ (x.2 s) l from fun x=> wears x (s,.inr l)]
      exact (wears x.2.1 (s,.inr l)).symm
theorem wrapUp (i:Fin m) :
    Stream (final_ (p:=p) (t:=t) (f:=f)) browser (knot g k m (.inr i)) i where
  can x s := by rw [final_,tucked_r]; exact (wears x.2.1 (s,.inr i)).symm
  report x y := by
    let e := knot g k m
    change ((_,_),legend _)=((_,_),_)
    rw [final_,tucked_w,classT_r,tucked_r,classT]
    dsimp only
    congr 1; funext s j
    obtain ⟨j,rfl⟩ := e.surjective j
    rcases j with ⟨u,q⟩ | q
    · change legend _ s (e (.inl (u,q)))=Function.update (legend x.2.1 s) ((knot g k m) _) (y s) _
      rw [Function.update_of_ne (show e (.inl (u,q))≠knot g k m (.inr i) by change e _≠ e _; simp)]
      exact (show ∀ (a:col f g k m),legend a s (e (.inl (u,q)))=layBit _ (a.1 u s) q from
        fun x=> wears x (s,.inl (u,q))) _ |>.trans (wears x.2.1 (s,.inl (u,q))).symm
    · change legend _ s (e (.inr q))=Function.update (legend x.2.1 s) ((knot g k m) _) (y s) _
      rw [show ∀ (x:col f g k m),legend x s (e (.inr q))=layBit _ (x.2 s) q from fun x=> wears x (s,.inr q)]
      change layBit _ ((layBit _).symm _) q=_
      rw [Equiv.apply_symm_apply]
      by_cases h : q=i
      · subst q; simp [e]
      rw [Function.update_of_ne h,Function.update_of_ne (show e (.inr q) ≠knot g k m (.inr i) by change e _≠ e _; simp [h])]
      exact (wears x.2.1 (s,.inr q)).symm

end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Drive
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk
variable {I J W A : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,(z i).count*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
noncomputable abbrev residue (i:I) := (Pin (p i) × Pin (t i)) × Scr (Fin (f i)) (Ht (g i) (j i) (y i))
variable (x : (i:I)→ residue p t f g j y i→T i→Grain (w i))
noncomputable section
noncomputable abbrev listB (i:I) := (zone p t f g j y i).count

theorem st_v {f n i:ℕ} :
    i∈st f n→i=2 := by
  unfold st
  generalize f*n=k
  induction k with
  | zero=> simp [Adic.field]
  | succ k ih=> simp_all [Adic.field]; tauto
theorem rk_v {f n i k : ℕ} :
    i∈Loom.Rack (st f n) k→i=2 := by
  induction k with
  | zero=> simp [Loom.Rack]
  | succ k ih =>
    rw [Loom.Rack,List.mem_append]
    exact Or.rec st_v ih

end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Tell
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Loom Strip.Dims Code Iter Adic Packed Net Net.Walsh Phase Haze Axon Earth Staff
variable {I : Type} {r : Regime I}
variable (p t:I→Tape)
  (f g j y w : I→ℕ)
  (F:Realizes r f)
  (G:Realizes r g)
  (J:Realizes r j)
  (Y:Realizes r y)
noncomputable section
noncomputable abbrev roster {v s k m : ℕ} (x : Hook.col v s k m) :=
  List.ofFn fun i:Fin v=> Axon.alpha (legend x i)
include F G J Y
noncomputable abbrev terms {p₀ t₀ : Tape} {f₀ g₀ j₀ y₀ : ℕ}
    (x : Base p₀ t₀ (col f₀ g₀ j₀ y₀)) := roster x.2.1
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Gloss
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Loom Dims Code Iter Adic Packed Net Net.Walsh Phase Haze Axon Earth Staff Dusk Bits
variable {I : Type} {r : Regime I}
variable (p t:I→Tape)
  (f g j y w : I→ℕ)
  (F:Realizes r f)
  (G:Realizes r g)
  (J:Realizes r j)
  (Y:Realizes r y)

noncomputable section
theorem value_s (v : Raw 2) :
    Bits.value (v.map switch0)=code v := by
  induction v with
  | nil=> rfl
  | cons a v ih=>
    have r : Bits.digit (switch0 a)=a.val := by fin_cases a <;> decide
    simp only [List.map_cons,Bits.value_cons,r,Adic.code,ih]
theorem value_tone (x : Raw 2) :
    Bits.value (tone x)=code x.reverse := value_s _

variable {n m : ℕ}
theorem tone_s (v : Raw 2) (n) :
    code ((v.drop n).reverse) = code v.reverse % (2^(v.length-n)) := by
  let L := v.take n; let T:= v.drop n
  have q : v.reverse=T.reverse ++ L.reverse := by rw [← List.reverse_append,List.take_append_drop]
  rw [q,cat,Nat.add_comm,show T.reverse.length=v.length-n by simp [T],Nat.mul_add_mod_self_left]
  refine (Nat.mod_eq_of_lt ?_).symm
  have e := limit (T.reverse)
  simpa [List.length_reverse,T] using e
theorem beyond_r (x:Face n) (i:Fin n) :
    Bits.value (boundary (box i.val,alpha x))=beyond x i := by
  unfold boundary cutLists
  rw [value_tone,tone_s]
  dsimp only
  have hlen : (Axon.alpha x).length = n := List.length_ofFn
  rw [show (()::box i.val).length=i.val+1 by simp [box],hlen]
  rfl

theorem ordinary (x : Face n) (i:Fin n) (q:Word) :
    Bits.value (lightest (box i.val,q,alpha x)) =
      Bits.value q*Axon.pin (x i)*beyond x i := by
  unfold lightest
  dsimp only
  have ePick : Iter.pick (0:Fin 2) (Axon.alpha x, box i.val) = (x i : Fin 2) :=
    Iter.entry (fun a : Fin n => (x a : Fin 2)) i (0:Fin 2)
  rw [ePick]
  have z : ∀ t : Fin 2,t=0 ∨ t=1 := by decide
  rcases z (x i) with t|t -- defeq Fin B
  · simp only [t,show switch0 0=false by decide,Bool.cond_false]
    change 0 = Bits.value q*0*_
    simp
  simp only [t,show switch0 1=true by decide,Bool.cond_true,multiplier]
  rw [Bits.exact_prod,beyond_r]
  change _=Bits.value q*1*_
  simp

noncomputable abbrev θ (i : Fin n) (q:Fin m→ ℕ) (x : Scr (Fin m) n) :=
  2^i.val * ∑ v,q v * Axon.pin (x v i) * beyond (x v) i
noncomputable abbrev target_ (i : Fin n) (q : Fin m → Word) (z : Scr (Fin m) n) :=
    wrap ((box i.val,box n),List.ofFn q,List.ofFn fun i=> Axon.alpha (z i))
theorem wrap_len (i : Fin n) (q : Fin m → Word) (z : Scr (Fin m) n) : (target_ i q z).length=n :=
  Bits.sized_length ..

variable (i:(a:I)→Fin (Ht (g a) (j a) (y a))) (q : (i:I)→Fin (f i)→Word)
variable (Q:r.Has (fun i=>List.ofFn (q i))) (Ih : Realizes r (fun a=> (i a).val))
noncomputable abbrev focus (x:I) (a:baz (p x) (t x) (f x) (g x) (j x) (y x)) :=
  target_ (i x) (q x) (legend a.2.1)
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Pulse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits
variable {I J W A X: Type}
  [Codec X]
  (d₀:X)
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (x : (i:I)→ residue p t f g j y i→T i→Grain (w i))
variable (a:(i:I)→Fin (Ht (g i) (j i) (y i))) (b:Realizes r (fun i=> (a i).val))
variable (o : (i:I)→Fin (f i)→Word) (O:r.Has (fun i=>List.ofFn (o i)))
variable (g₁ : I→ℝ) (X₀ : I→ Ask.Tab (X:=X)) (A₀:I→Dusk.Pair× X→Dusk.Pair) (Y₀ : I→ℕ→X) (L:(i:I)→ Grain (w i) × X→ Grain (w i))
-- requirements
variable (lv : ∀ i,1≤g₁ i)
structure Register (r:I→ℝ) : Prop where
  correct i n (h:n∈X₀ i) : n.2=Y₀ i (Bits.value n.1)
  full (i) (b : ℕ) (h:b < 2^(Ht (g i) (j i) (y i))) : ∃ n∈X₀ i,Bits.value n.1=b
  volume : ∃ D:ℕ,∀i, size (X₀ i) ≤ D*(U i+1)
  fare : ∃ D:ℕ,∀ i,((X₀ i).length+1)*(Ht (g i) (j i) (y i)+1) ≤ D*(U i+1)
  width : ∃ D:ℕ,∀i b,size (Y₀ i b)≤ D*(w i+1)
  released i x b : A₀ i (Dusk.mark x,Y₀ i b) = Dusk.mark (L i (x,Y₀ i b))
  consumes :
    Carries (fun i : Sigma (fun i:I=>Grain (w i) × ℕ)=> ((w i.1:ℝ)+1)*r i.1)
      (fun i=> send (Dusk.mark i.2.1,Y₀ i.1 i.2.2)) (fun i=> send (Dusk.mark (L i.1 (i.2.1,Y₀ i.1 i.2.2))))

-- note consumes allows program depending on i runtime but NO header w, A₀ algorithm must rely on mark & kernel alignment or include precision/scale as part of factor via X, e.g. Y₀ i b carries table width t₁ and common tags. output.
variable (d : Register g j y w U X₀ A₀ Y₀ L g₁)
-- tasks estimates. Input r.h × (bank × rain).
noncomputable section
noncomputable abbrev stampQ (i:I) (x:Scr (Fin (f i)) (Ht (g i) (j i) (y i))) :=
  (θ (a i) (Bits.value ∘ (o i)) x % 2^(Ht (g i) (j i) (y i)))
noncomputable abbrev zenith (i:I) (x:Scr (Fin (f i)) (Ht (g i) (j i) (y i))) :=
  Y₀ i (stampQ f g j y a o i x)
noncomputable abbrev pulse_all (i:I) : (residue p t f g j y i → Grain (w i))→ residue p t f g j y i→Grain (w i) :=
  fun x y => L i (Hook.logic (b:=a i) Walsh.F x y,zenith f g j _ a o Y₀ i y.2)

end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Epos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits
variable {I J W A X: Type}
  [Codec X]
  (d₀:X)
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (o : (i:I)→Fin (f i)→Word) (O:r.Has (fun i=>List.ofFn (o i)))
variable (g₁ : I→ℝ) (X₀ : I→ Ask.Tab (X:=X)) (A₀:I→Dusk.Pair× X→Dusk.Pair) (Y₀ : I→ℕ→X) (L:(i:I)→ Grain (w i) × X→ Grain (w i))
variable (lv : ∀ i,1≤g₁ i)
variable (d : Register g j y w U X₀ A₀ Y₀ L g₁)

noncomputable section
noncomputable abbrev Datum (i:I) := residue p t f g j y i → T i → Grain (w i)
noncomputable def present (i:I) (x : Datum p t f g j y w (T:=T) i) :=
  Tree.fork (send (X₀ i))
    (stripe (zone p t f g j y i)
      (fun a=> strip (z i) fun b=> Dusk.mark (x (browser a) b)))

-- pull Register along
theorem table_alive (s : ∃ a:ℕ,∀ i,size (X₀ i)≤ a*(U i+1))
    (N : I→ℕ) (q :∀ i,1≤N i) : Alive r N U (fun i=> send (X₀ i)) := by
  obtain ⟨B,b⟩:=s
  refine ⟨0,Carries.idles (unit_mass q 0) ⟨B, fun i=>?_⟩⟩
  simp only [mass,pow_zero]
  change ((size (X₀ i)):ℝ) ≤ _
  have H : (size (X₀ i):ℝ)≤ (B:ℝ)*((U i:ℝ)+1) := by exact_mod_cast b i
  refine H.trans ?_
  gcongr; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast q i)
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Frequency
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits
noncomputable section
variable {f k:ℕ}
variable {I J W A X: Type}
  [Codec X]
  (d₀:X)
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (K e m : I→ℕ) (data_ : Slice r (norm f g j y) K e m w)

include F G J₁ Y
include R₁ u data_
-- mirrored logical frequencies using input row representation
noncomputable abbrev rowL (i:I) : pos p t f g j y i ≃ residue p t f g j y i where
  toFun x := ((x.1,x.2.2),eye _ _ _ _ x.2.1)
  invFun x := (x.1.1,(eye _ _ _ _).symm x.2,x.1.2)
  left_inv x := by simp
  right_inv x := by simp

noncomputable def reverseR (i:I) (x : Datum p t f g j y w (T:=T) i) : Datum p t f g j y w (T:=T) i :=
  fun a=> x (a.1, reface a.2)

end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Stage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits Hook
noncomputable section
variable {I J W A : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U frac : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (o : (i:I)→Fin (f i)→Word) (O:r.Has (fun i=>List.ofFn (o i)))
variable (K e m₁ : I→ℕ) (data_ : Hook.Slice r (Hook.norm f g j y) K e m₁ w)
variable (b : (i:I)→ ℕ→Grain (w i))
noncomputable abbrev boxB (i:I) (x : ℕ) : Orb := (tally (frac i),Dusk.mark (b i x))
noncomputable abbrev desk {w_ : ℕ} (k p : ℕ) (b : ℕ → Grain w_) (j : Fin (2^k)) : Ask.Card Orb :=
  (phrase k j.val,tally p,Dusk.mark (b j))
noncomputable def telex {w_ : ℕ} (p k : ℕ) (b : ℕ → Grain w_) := List.ofFn (desk k p b)
end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Shape
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter

theorem sp_le (n) : span_ n ≤ budget n :=
  le_trans (Nat.le_mul_of_pos_left _ (lanes_pos n)) (wall_small n)

theorem upright (n): wall n ≤ (2:ℕ)^budget n :=
  Nat.pow_le_pow_right (by decide) (sp_le n)

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Cut
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter

noncomputable def trace_ n := facing n%chunk n

theorem border_v (n) :
    chunk n ≤ border n ∧ border n ≤ 2*chunk n := by
  have h:= Nat.mod_lt (span_ n) (chunk_pos n)
  unfold border
  omega

theorem faces_shape (n) :
    faces n*chunk n + trace_ n = facing n ∧ trace_ n ≤ chunk n := by
  unfold faces trace_
  rw [mul_comm]
  exact ⟨Nat.div_add_mod _ _,(Nat.mod_lt _ (chunk_pos _)).le⟩

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Costs
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Net Real
/- Normalize analytic costs against d^32sigma' with lots of slack. -/
noncomputable section

theorem spanThrifty (n) :
    span_ n + 1 ≤ 2*lanes n^31 := by
  have h:=wall_small n
  have v : lanes n* span_ n ≤ lanes n*lanes n^31 :=
    h.trans (by unfold budget; ring_nf; exact le_rfl)
  have t := Nat.le_of_mul_le_mul_left v (lanes_pos n)
  have X : 1≤lanes n^31 := Nat.pow_pos (lanes_pos n)
  omega
end
end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Wage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Net Real
theorem direct (n):
    (Grid.tax (budget n):ℝ) ≤ 2*(lanes n:ℝ)^((9:ℝ)/10) := by
  let p := budget n
  let d:ℝ:=lanes n
  have Q : p+1≤ 2^(height n*32+1) := by
    unfold p; rw [budget_shape,pow_succ]
    have h : 0<(2:ℕ)^(height n*32) := by positivity
    omega
  have H : Grid.hail p ≤ height n*32+1 := (Nat.clog_le_iff_le_pow (by decide)).2 Q
  let k := Grid.hail (budget n)/127
  have e : 127*k ≤ height n*32+1 := by rw [mul_comm 127]; exact (Nat.div_mul_le_self (Grid.hail p) 127).trans H
  have x : (127:ℝ)*k ≤ (height n:ℝ)*32+1 := by exact_mod_cast e
  have V : lanes n=(2:ℕ)^height n := rfl
  unfold Grid.tax; rw [V]
  push_cast
  change (8:ℝ)^k ≤ _
  rw [show (8:ℝ)=(2:ℝ)^(3:ℕ) by norm_num,← pow_mul,
    ← Real.rpow_natCast,← Real.rpow_natCast]
  rw [← Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
  calc
    _ ≤ (2:ℝ)^(1+(height n)*(9/10:ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) (height n)]
    _ = _ := by
      rw [Real.rpow_add (by norm_num : 0<(2:ℝ)), Real.rpow_one]

theorem relativeTax (c:ℕ) :
    ∃ k : ℕ,∀ n a, a≤ c*(budget n+1) →
      (Grid.tax a:ℝ) ≤ k*(lanes n:ℝ)^((9:ℝ)/10) := by
  obtain ⟨k,e⟩ := Grid.snow c
  refine ⟨2*k,fun n a h=>?_⟩
  have u : (Grid.tax a:ℝ) ≤ (k:ℝ)*Grid.tax (budget n) := by exact_mod_cast e _ _ h
  exact u.trans ((mul_le_mul_of_nonneg_left (direct n) (Nat.cast_nonneg _)).trans (le_of_eq (by push_cast <;> ring)))

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Spacing
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Nat URL-gap construction from project independent variant Docs/Roadmap. -/
namespace Param

-- basic facts
namespace Margin
variable {d t s:ℕ}
theorem strict (m : Margin d t s) (v : 1≤ t) (e : 1≤d) :
    s < t := by
  by_contra! h
  have w := m.below
  have p : 8*d=(8*d-1)+1 := by omega
  nlinarith [Nat.mul_le_mul_left (8*d) h]

theorem far (m : Margin d t s) (e : 1≤d) :
    t ≤ 2*s := by
  have p : 8*d=(8*d-2)+2 := by omega
  have w := m.above
  by_contra! h
  have z := Nat.mul_le_mul_left (8*d-2) (by omega : 2*s+1≤t)
  nlinarith [Nat.mul_le_mul_left s e]

theorem ratio (m : Margin d t s) (v : 1≤d) :
    ((1:ℝ)+1/(8*d))*(s:ℕ)≤(t:ℝ) := by
  have d₀ : (1:ℝ)≤d := by exact_mod_cast v
  have P : (8:ℝ)*d*s ≤ (8*d-1)*t := by
    have u := m.below
    have q : 1≤ 8*d := by omega
    have : ((8*d:ℕ):ℝ)*s ≤ ((8*d-1:ℕ):ℝ)*t := by exact_mod_cast u
    push_cast [q] at this
    exact this
  have t₁ : s ≤ t := by
    rcases t with _ | n
    · simp only [mul_zero, Nat.cast_zero, Nat.le_zero] at *
      by_contra! h
      have z : (0:ℝ) < s := by exact_mod_cast (by omega : 0 < s)
      nlinarith [mul_pos (by linarith : 0<(8:ℝ)*d) z]
    · exact Nat.le_of_lt (m.strict (by omega) v)
  have A : 0<(8:ℝ)*(d:ℝ) := by linarith
  apply le_of_mul_le_mul_left (a:=(8:ℝ)*(d:ℝ)) ?_ A
  have q : (8:ℝ)*d*((1+1/(8*d))*s)=(8*(d:ℝ)+1)*s := by field_simp
  rw [q]
  have z : (s:ℝ)≤t := by exact_mod_cast t₁
  nlinarith
end Margin

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Progression
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param

theorem relatively {d t J i} {p : ℕ} (P : Nat.Prime p)
    (q : p∣stage d t (red d J) i) :
    ¬ p ∣ red d J := by
  intro a
  have w : p∣ (lift_ d t (red d J)+i)*red d J :=
    Nat.dvd_trans a (Nat.dvd_mul_left ..)
  have e : p∣ 1 := (Nat.dvd_add_iff_right w).mpr q
  have h := Nat.le_of_dvd (by decide : 0<1) e
  have u := P.two_le
  omega
theorem rel_square {d t J i} :
    Nat.Coprime (stage d t (red d J) i) (J^2) :=
  Nat.coprime_of_dvd fun _p P q z=> relatively P q ((P.dvd_of_dvd_pow z).trans
    (Nat.dvd_mul_left ..))
theorem disjoint_lt {d t J i l : ℕ} (h : l < i) (e : i < d) :
    Nat.Coprime (stage d t (red d J) i) (stage d t (red d J) l) := by
  let D := red d J
  refine Nat.coprime_of_dvd fun p P q z=> ?_
  have w : p∣ (i-l)*D := (Nat.dvd_add_iff_right z).mpr ((show stage d t D l+(i-l)*D=stage d t D i from by
    unfold stage
    rw [Nat.add_mul,Nat.add_mul,add_right_comm (b:=1), add_assoc (lift_ d t D *D),← Nat.add_mul l, Nat.add_sub_cancel' h.le]) ▸ q)
  obtain w|w := P.dvd_mul.mp w
  · exact relatively P q (Nat.dvd_trans w (Nat.dvd_trans
      (Nat.dvd_factorial (by omega) (by omega : i-l≤d)) (show Nat.factorial d ∣ D by
        exact dvd_mul_of_dvd_left (Nat.dvd_mul_left ..) _)))
  exact relatively P q w

theorem disjoint_ {d t J i l : ℕ} (h : i≠l) (h₀ : i < d) (h₁ : l < d) :
    Nat.Coprime (stage d t (red d J) i) (stage d t (red d J) l) := by
  rcases lt_or_gt_of_ne h with v | v
  · exact (disjoint_lt v h₁).symm
  exact disjoint_lt v h₀
end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Axis
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- CRT axis parameter stream. Index from 0. Short second from last when >=2.
Tapes use these formulas (not choose/min over relation). -/
namespace Param
open Filter

noncomputable instance axisPos (n i) : NeZero (moduli n i) := by
  refine ⟨?_⟩
  unfold moduli
  split
  · apply ne_of_gt (pow_pos _ _); unfold nugget; omega
  · unfold stage; omega
noncomputable instance sidePos n i : NeZero (side n i) := ⟨pow_ne_zero _ (by decide)⟩

theorem axis_separation n {i j : ℕ} (h : i<lanes n) (q : j<lanes n) (t : i≠j) :
    Nat.Coprime (moduli n i) (moduli n j) := by
  unfold moduli
  split <;> rename_i v
  · split
    · rename_i w; exact (t (v.trans w.symm : i=j)).elim -- short not transparent (.trans?)
    exact rel_square.symm
  split
  · exact rel_square
  exact disjoint_ t h q

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Param_Space
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Param
open Filter Finset

theorem lane2 (n):2≤lanes n :=
  (show 2≤2^1 by decide).trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold height; omega : 1≤height n))
noncomputable def cursor (n):Direction n :=
  ⟨abbreviated n,by have h:=lane2 n; unfold abbreviated; omega⟩

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Season
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open IntegerMultiplication.Fourier Param Filter

-- a binary error envelope.
noncomputable def err (n:ℕ):ℝ:= 1/(2:ℝ)^(3000*P n)
noncomputable def R(n:ℕ):=paramR (lanes n)
noncomputable def L(n:ℕ):=paramL (lanes n)
noncomputable def J(n:ℕ):=paramJ (lanes n)
noncomputable def K(n:ℕ):=paramK (lanes n)
noncomputable def D(n:ℕ) (i: Direction n):=paramD (lanes n) (moduli n i.val)
-- each row gain
noncomputable def slope (n : ℕ) := 8*(ell n+R n+1)
noncomputable def weight (n:ℕ):ℝ := 2^slope n

namespace Season
variable {n:ℕ} (h:Season n)
include h

omit h in
theorem posSide (i: Direction n) : 0 < side n i.val := Nat.pos_of_ne_zero (NeZero.ne _)
theorem ratio (i:Direction n) :
    ((1:ℝ)+1/(8*lanes n))*(moduli n i.val:ℕ)≤(side n i.val:ℝ) :=
  (h.margin i i.isLt).ratio (lanes_pos _)
theorem grass (i:Direction n) :
    2*L n < moduli n i.val ∧ 2*(K n*J n) < moduli n i.val ∧
      J n ≤ 2*D n i ∧ moduli n i.val ≤ D n i :=
  param_geom (h.dim.trans' (by decide : 2≤3)) (h.budget_ i i.isLt)
end Season
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Mix
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.box _root_.OAI.Computability.IntegerMultiplication.Echo.cast_eq _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Echo.unpack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Finset
variable {d:ℕ}
noncomputable abbrev bodyV {s:Bounds (d+1)} (a:Vector_ s) : Vector_ (body s) :=
  fun i=>a i.succ

theorem space_next (s:Bounds (d+1)) : space s=s 0*space (body s) :=
  Fin.prod_univ_succ _

noncomputable def amount (s:Bounds d) (v:Vector_ s) :=
  ∑ i:Fin d,(v i).val*base s i
theorem amount_next (s:Bounds (d+1)) (v:Vector_ s):
    amount s v=(v 0).val +s 0*amount (body s) (bodyV v) := by
  unfold amount
  rw [Fin.sum_univ_succ]; simp only [base0, mul_one,base_next]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl (fun i hi=> by rw [mul_left_comm])
theorem amount_lt (s:Bounds d) (v:Vector_ s) :
    amount s v < space s := by
  induction d with
  | zero => simp [amount,space]
  | succ d ih=>
    rw [amount_next,space_next]
    have u:=ih (body s) (bodyV v)
    have t := (v 0).isLt
    nlinarith [Nat.mul_le_mul_left (s 0) (show amount (body s) (bodyV v)+1≤ space (body s) from u)]
noncomputable def index (s:Bounds d) : Vector_ s → Fin (space s):=
  fun i=>⟨amount s i,amount_lt ..⟩

theorem amount_inj (s:Bounds d) (x y:Vector_ s)
    (e:amount s x=amount s y):
    x=y := by
  induction d with
  | zero=> exact Subsingleton.elim _ _
  | succ d ih=>
    have p:= (x 0).isLt
    have q:= (y 0).isLt
    have t : 0 < s 0:= by omega
    rw [amount_next,amount_next] at e
    have c:= congrArg (·%s 0) e
    have g:= congrArg (·/s 0) e
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt q] at c
    rw [Nat.add_mul_div_left _ _ t,Nat.div_eq_of_lt p,zero_add,Nat.add_mul_div_left _ _ t,Nat.div_eq_of_lt q,zero_add] at g
    funext i
    refine Fin.cases (Fin.ext c) (fun i=> ?_) i
    exact congrFun (ih _ (bodyV x) (bodyV y) g) i

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Estimate
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.born0 _root_.OAI.Computability.IntegerMultiplication.Carry.cut_nil _root_.OAI.Computability.IntegerMultiplication.Carry.cuts _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Carry.school0 _root_.OAI.Computability.IntegerMultiplication.Carry.school_exact _root_.OAI.Computability.IntegerMultiplication.Carry.sub0_v _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits Hook
open Matrix Finset
noncomputable section
variable {n f k : ℕ} (p : ℕ) (q : Fin f→Word) (b : ℕ → Grain k)
noncomputable abbrev Qu (q : Fin f→Word) : Fin f→ℤ := fun i=> Bits.value (q i)
noncomputable abbrev Gl := Scr (Fin f) n
noncomputable abbrev Msec (x:Grain k) := meaning p k x
noncomputable def effort (i : Fin n) (a : Gl (n:=n) (f:=f) → Grain k) :=
  fun v=> Grid.launch
    ((Axon.zoom i F *ᵥ a) v, tally p,Dusk.mark (b (θ i (Bits.value ∘ q) v%2^n)))
noncomputable def spirit (i:Fin n) (x:Gl (f:=f) (n:=n) → ℂ) := Axon.flick (Qu q) (x,i)
theorem spirit_r (i:Fin n) (x) (v : Gl (n:=n) (f:=f)) :
    spirit q i x v = twine i (Qu q) v * (Axon.zoom i F *ᵥ x) v := by
  unfold spirit Axon.flick
  rw [spot_eq,← Matrix.mulVec_mulVec]
  exact diagonal_dotProduct ..

-- phase identity for selector
theorem θ_r (i : Fin n) (x:Scr (Fin f) n) :
    Axon.R n (θ i (Bits.value ∘ q) x%2^n : ℕ)=twine i (Qu q) x := by
  rw [Axon.wave]
  unfold Axon.R
  apply Fourier.phase_inj _ _ _ |>.mpr
  let g := θ i (Bits.value ∘ q) x
  have e : (g:ℤ)=Axon.gloss i (Qu q) x := by unfold g θ Axon.gloss Qu; push_cast; rfl
  change ((2^n:ℕ):ℤ) ∣ ((g%2^n:ℕ):ℤ) - _
  rw [← e,Int.natCast_mod]
  apply Int.modEq_iff_dvd.mp
  simp [Int.ModEq]

variable {d B:ℝ}
variable (d0 : 0 ≤ d) (B0 : 1 ≤ B) (d1 : d≤1)
variable (h : ∀ i:Fin (2^n),‖meaning p k (b i)-Axon.R n (i.val:ℕ)‖≤d)
include h d0 d1
omit d0 in
theorem pitch (i : Fin n) (x:Gl (f:=f) (n:=n)) :
    let u := meaning p k (b (θ i (Bits.value ∘ q) x % 2^n))
    (‖u-twine i (Qu q) x‖ ≤ d) ∧ ‖u‖≤2 := by
  let w:=θ i (Bits.value ∘ q) x % 2^n
  have t := h ⟨w,Nat.mod_lt _ (by positivity)⟩
  change ‖meaning p _ (b w) - Axon.R n (w:ℕ)‖ ≤ d at t
  dsimp only
  rw [show Axon.R n (w:ℕ) = _ from θ_r q i x] at t
  refine ⟨t,?_⟩
  let X := twine i (Qu q) x
  have e := norm_add_le (meaning p k (b w)-X) X
  rw [sub_add_cancel,twine_ok] at e
  change ‖meaning p k (b w)‖≤_
  change ‖meaning p k (b w) - X‖≤ d at t
  linarith

variable (RD : 2/(2:ℝ)^p ≤ d)
include RD B0

omit d0 B0 d1 h RD
theorem spirit_s (i:Fin n) (x y : Gl (n:=n) (f:=f)→ℂ) :
    spirit q i (x-y)=spirit q i x-spirit q i y :=
  Matrix.mulVec_sub ..

end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Comp
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Grid
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk Bits Hook
open Matrix Finset
noncomputable section
variable {n f k : ℕ} (p : ℕ) (q : Fin f→Word) (b : ℕ → Grain k)
noncomputable abbrev Sat := Axon.Scr (Fin f) n
-- telescope FFT
noncomputable def azimuth (x: Sat (n:=n) (f:=f) → Grain k) :=
  let y := (layers n).foldl (fun a i=> effort p q b i a) x
  y ∘ reface
noncomputable def aim (x:Sat (n:=n) (f:=f)→ℂ) :=
  Axon.mDFT (Qu q) (x ∘ (pixel (I:=Fin f)).symm) ∘ Axon.pix
variable (n)
variable {n}
variable (odd : ∀ i, Odd (Bits.value (q i):ℕ))
include odd
theorem arp (x:Sat (n:=n) (f:=f)→ℂ) :
    ((layers n).foldl (fun a i=> spirit q i a) x ∘ reface)=Grid.aim (n:=n) q x := by
  funext i
  have hh a : Odd (Qu q a) := by
    obtain ⟨k,s⟩ := odd a; exact ⟨k,by rw [Qu,s]; push_cast; rfl⟩
  have g := Axon.use (k:=n) (Qu q) hh (x ∘ (pixel (I:=Fin f)).symm) i
  suffices e : x ∘ ⇑(pixel (I:=Fin f) (k:=n)).symm ∘ (pix (I:=Fin f) (k:=n))=x by
    rw [← show ((x ∘ ⇑(pixel (I:=Fin f) (k:=n)).symm) ∘ (pix (I:=Fin f) (k:=n)))=x from e]
    -- rewrites RHS too causing aim of composed x, simplify
    simpa only [e, Function.comp_assoc, Grid.aim,Function.comp_apply,spirit] using g -- maybe
  exact funext fun t=> congrArg x (Equiv.symm_apply_apply (pixel (I:=Fin f)) t)
end
end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Inverse
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.box _root_.OAI.Computability.IntegerMultiplication.Echo.cast_eq _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Echo.unpack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Finset Nat

variable {d:ℕ} {s:Bounds d}
noncomputable def Nice (s:Bounds d) :=
  (∀ i, 2≤ s i) ∧ ∀ a b,a≠b → Nat.Coprime (s a) (s b)
theorem base_coprime (h:Nice s) (i : Fin d) :
    Nat.Coprime (base s i) (s i) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro j _
  split
  next e=> exact h.2 _ _ (Fin.ne_of_lt e)
  exact Nat.coprime_one_left _

noncomputable def coefficient (s:Bounds d) (i:Fin d) :=
  inverse (s i) (base s i)
theorem coefficient_use (h:Nice s) (i):
    coefficient s i< s i ∧ base s i * coefficient s i ≡ 1 [MOD s i] :=
  inverse_use _ _ (h.1 i) (base_coprime h i)

theorem space_mod (h:Nice s) (a b:ℕ):
    (∀ i,a ≡ b [MOD s i]) ↔ a ≡ b [MOD space s] := by
  suffices e : ∀ E:Finset (Fin d),(∀ i∈E,a≡ b [MOD s i]) ↔ a≡b [MOD (∏ i∈E,s i)] by
    simpa [space] using (e univ)
  intro E; induction E using Finset.induction_on with
  | empty=>simp [Nat.ModEq, Nat.mod_one]
  | insert i E hi ih=>
    have j: Nat.Coprime (∏ j∈E,s j) (s i) := by
      apply Nat.coprime_prod_left_iff.mpr
      intro e v
      exact h.2 _ _ (fun w=>hi (w ▸ v))
    rw [prod_insert hi,← Nat.modEq_and_modEq_iff_modEq_mul j.symm,← ih]
    simp only [mem_insert]
    aesop

theorem late (i j:Fin d) (h:i< j):
    s i ∣ base s j := by
  unfold base
  have t:= Finset.dvd_prod_of_mem (fun k=> if k< j then s k else 1) (Finset.mem_univ i)
  simpa only [ite_eq_left h] using t

noncomputable def tilt (x:Vector_ s) (i:Fin d) : ℕ :=
  coefficient s i * ∑ j:Fin d,if j < i then (x j).val*base s j else 0

theorem controls (h:Nice s) (x : Vector_ s) (i:Fin d) :
    coefficient s i*amount s x ≡ (x i).val+tilt x i [MOD s i] := by
  let f j:= (x j).val*base s j
  let g j : ℕ:= (if j < i then coefficient s i*f j else 0)+(if j=i then (x i).val else 0)
  have e (j:Fin d): coefficient s i*f j ≡ g j [MOD s i] := by
    unfold f g
    rcases lt_trichotomy j i with q|q|q
    · simp [q,q.ne, ModEq,f]
    · subst j
      rw [ite_eq_right (by simp),ite_eq_left rfl, Nat.zero_add,
        show coefficient s i * ((x i).val * base s i) =
          (base s i * coefficient s i)*(x i).val by ring]
      simpa only [one_mul] using (coefficient_use h i).2.mul_right (x i).val
    · simp only [ite_eq_right q.ne',ite_eq_right (not_lt_of_gt q), zero_add]
      apply Nat.modEq_zero_iff_dvd.mpr
      apply dvd_mul_of_dvd_right
      exact dvd_mul_of_dvd_right (Cap.late _ _ q) _
  have P := addmods (n:=s i) univ (fun j=>coefficient s i*f j) g (fun i _=> e i)
  unfold amount tilt
  rw [Finset.mul_sum,Finset.mul_sum]
  simp only [g,sum_add_distrib,sum_ite_eq',mem_univ,ite_true, if_true] at P
  rw [Nat.add_comm]
  simpa only [mul_ite,Nat.mul_zero] using P

/-- transport in *output* direction: record at mixed x goes to the address transform x. -/
noncomputable def turn (h:Nice s) (x:Vector_ s):Vector_ s :=
  fun i=>⟨((x i).val+tilt x i)%s i,Nat.mod_lt _ (by have t:=h.1 i; omega)⟩
theorem bears (h:Nice s) (x:Vector_ s) (i:Fin d) :
    (turn h x i).val=coefficient s i*amount s x % s i :=
  Eq.symm (controls h x i)
theorem undo (h:Nice s) (x:Vector_ s) (i):
    (turn h x i).val*base s i ≡ amount s x [MOD s i] := by
  rw [bears]
  refine ModEq.trans ((mod_modEq ..).mul_right _) ?_
  rw [show coefficient s i * amount s x * base s i = (base s i*coefficient s i)*amount s x by ring]
  simpa only [one_mul] using (coefficient_use h i).2.mul_right (amount s x)
theorem turn_unique (h:Nice s):
    Function.Injective (turn h) := by
  intro x y e
  have z := (space_mod h (amount s x) (amount s y)).mp
    (fun i=> (undo h x i).symm.trans (e ▸ undo h y i)) -- rewrite direction occurrences?
  apply amount_inj s x y
  simpa [ModEq,Nat.mod_eq_of_lt (amount_lt ..)] using z
noncomputable def tune (h:Nice s) : Equiv.Perm (Vector_ s) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (turn_unique h))

theorem turn_sum (h:Nice s) (x y z:Vector_ s) :
    (∀ i, (turn h x i).val+(turn h y i).val ≡ (turn h z i).val [MOD s i])
    ↔ amount s x+amount s y ≡ amount s z [MOD space s] := by
  rw [← space_mod h]
  constructor
  · intro e i
    have t := (e i).mul_right (base s i)
    rw [Nat.add_mul] at t
    exact ((undo h x i).add (undo h y i)).symm.trans (t.trans (undo h z i))
  intro e i
  have v (x:Vector_ s): (turn h x i).val ≡ coefficient s i * amount s x [MOD s i] := by rw [bears]; exact mod_modEq _ _
  refine ((v x).add (v y)).trans ?_
  rw [← Nat.mul_add]
  exact ((e i).mul_left _).trans (v z).symm
end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Harmony
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Finset Complex IntegerMultiplication.Fourier
variable {d:ℕ} (s:Bounds d) (q:Fin d→ℤ)

noncomputable def kernel {s:ℕ} (q:ℤ) (x y: Spot s) :ℂ :=
  phase s (-q*rep x*rep y)

noncomputable def sing (x:Along s) (t:Vector_ s) :=
  strand s (fun i=> kernel (q i)) x t

theorem strand_comp (k l:(i:Fin d)→ Spot (s i)→Spot (s i)→ℂ) (x:Along s) (v:Vector_ s):
    strand s k (strand s l x) v=
      strand s (fun i a b=>∑ u,k i a u * l i u b) x v := by
  classical
  unfold strand
  simp_rw [mul_sum,(show ∀ a b c:ℂ,a*(b*c)=(a*b)*c from fun a b c=> by ring)]
  rw [sum_comm]
  simp_rw [← prod_mul_distrib,Fintype.prod_sum,sum_mul]
-- orth sum one axis
theorem trio {s Q:ℕ} [NeZero s] (q : Nat.Coprime s Q)
    (x y z:Spot s) :
    ∑ t:Spot s,kernel (-(Q:ℤ)) z t*kernel (Q:ℕ) t x*kernel (Q:ℕ) t y=
      if x.val+y.val ≡ z.val [MOD s] then (s:ℂ) else 0 := by
  let K:ℤ:= Q*((z.val:ℕ)-(x.val+y.val:ℕ):ℤ)
  have h (t:Spot s) : kernel (-(Q:ℤ)) z t * kernel (Q:ℕ) t x*kernel (Q:ℕ) t y =
      phase s (K*(t.val:ℕ)) := by
    unfold kernel
    simp_rw [← phase_add]
    unfold K rep; congr 1; push_cast <;> ring
  simp_rw [h]
  rw [sum_phase]
  suffices H : (s:ℤ)∣ K ↔ x.val+y.val ≡ z.val [MOD s] by simp only [H]
  have e : (s:ℤ) ∣ K ↔ (Q*(x.val+y.val) ≡ Q*z.val [MOD s]) :=
    Iff.trans (by unfold K; rw [mul_sub]; push_cast; rfl)
      Nat.modEq_iff_dvd.symm -- metavars?
  rw [e]
  exact ⟨fun h=> Nat.ModEq.cancel_left_of_coprime q h, fun h=> h.mul_left _⟩
noncomputable def tonus (x y:Vector_ s) :=
  ∏ i,kernel (q i) (x i) (y i)
variable (Q:Fin d→ℕ) [∀ i,NeZero (s i)]
theorem mesh
    (p:∀ i,Nat.Coprime (s i) (Q i)) (x y z:Vector_ s):
    ∑ t:Vector_ s,
      tonus s (fun i=> -(Q i:ℤ)) z t*
        tonus s (fun i=>(Q i:ℤ)) t x * tonus s (fun i=>(Q i:ℤ)) t y=
      if (∀ i,(x i).val+(y i).val≡(z i).val [MOD s i])
      then ((space s:ℕ):ℂ) else 0 := by
  classical
  let H i (t:Spot (s i)): ℂ:=
    kernel (-(Q i:ℤ)) (z i) t*kernel (Q i:ℕ) t (x i)*kernel (Q i:ℕ) t (y i)
  have eq t: tonus s (fun i=> -(Q i:ℤ)) z t*tonus s (fun i=>(Q i:ℤ)) t x *
    tonus s (fun i=>(Q i:ℤ)) t y=∏ i,H i (t i) := by
    unfold tonus H; rw [← prod_mul_distrib, ← prod_mul_distrib]
  simp_rw [eq]
  have K:(∑ t:Vector_ s,∏ i,H i (t i))=∏ i,∑ t:Spot (s i), H i t:= (Fintype.prod_sum (κ:=fun i=>Spot (s i)) H).symm
  rw [K]
  simp_rw [show ∀ i,∑ t:Spot (s i), H i t=if (x i).val+(y i).val≡(z i).val [MOD s i] then (s i:ℂ) else 0 from fun i=> trio (p i) ..]
  split
  next h =>
    simp only [h, ↓reduceIte,space,Nat.cast_prod]
  next h=>
    obtain ⟨i,h⟩:=not_forall.mp h
    apply prod_eq_zero (mem_univ i) (ite_eq_right h)

/-- exact dft passes incl post normalization over vector.
Can use iterated strand one axis composition. -/
theorem renders (p:∀ i,Nat.Coprime (s i) (Q i)) (x y:Along s) (v:Vector_ s) :
    let f:=sing s (fun i=>(Q i:ℤ))
    let g:=sing s (fun i=> -(Q i:ℤ))
    g (fun z=> f x z*f y z) v / (space s:ℂ)=
    ∑ a:Vector_ s,∑ b:Vector_ s,
      if ∀ i,(a i).val+(b i).val≡(v i).val [MOD s i] then x a*y b else 0 := by
  classical
  let F:=tonus s (fun i=>(Q i:ℤ))
  let G:=tonus s (fun i=> -(Q i:ℤ))
  let M:ℂ:= space s
  have P : M ≠0 := by
    unfold M space
    exact_mod_cast ne_of_gt (Finset.prod_pos (fun i _=> Nat.pos_of_ne_zero (NeZero.ne _)))
  rw [div_eq_iff P]
  dsimp only [sing,strand]
  change ∑ w,G v w*((∑ a,F w a*x a)*(∑ b,F w b*y b)) = _*M
  have L : ∀ a b c d e:ℂ,a*(b*c*(d*e))=a*b*d*(c*e):=by intros; ring
  conv_lhs=>
    arg 2; ext w
    rw [sum_mul,mul_sum]
    simp only [mul_sum,L]
  rw [sum_comm]
  rw [sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun b _=> ?_
  rw [← sum_mul, mesh s Q p]
  split <;> ring

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Convolve
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.box _root_.OAI.Computability.IntegerMultiplication.Echo.cast_eq _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Echo.unpack
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Finset IntegerMultiplication.Fourier Nat
variable {d:ℕ} {s:Bounds d} [∀ i,NeZero (s i)] (q: Fin d→ℕ)
noncomputable def pulse (x y: Along s) (t:Vector_ s):ℂ :=
  sing s (fun i=> -(q i:ℤ))
    (fun z=> sing s (fun i=>(q i:ℤ)) x z*sing s (fun i=>(q i:ℤ)) y z) t /(space s:ℂ)
variable (h:Nice s)
noncomputable def combine (x y:Fin (space s)→ℂ) (t:Fin (space s)) : ℂ :=
  ∑ u:Fin (space s),∑ v:Fin (space s),
    if u.val+v.val≡t.val [MOD space s] then x u*y v else 0

/-- date index coefficients from approximant. -/
noncomputable def tally (x y:Fin (space s)→ ℕ) (t:Fin (space s)) : ℕ :=
  ∑ u:Fin (space s),∑ v:Fin (space s), if u.val+v.val=t.val then x u*y v else 0
variable {M n:ℕ}
omit [∀ (i : Fin d), NeZero (s i)] in
theorem tally_complex (x y:Fin (space s)→ℕ) (r:Fin (space s)) (K:ℕ)
    (hx:∀ v,K≤v.val → x v=0) (hy:∀ v,K≤v.val → y v=0) (q0:2*K≤ space s) :
    combine (s:=s) (fun i=>(x i:ℂ)) (fun i=>(y i:ℂ)) r = (tally (s:=s) x y r:ℂ) := by
  unfold combine tally
  push_cast
  refine sum_congr rfl fun i _=> sum_congr rfl fun j _=> ?_
  -- simp only
  rcases lt_or_ge i.val K with t|t
  · rcases lt_or_ge j.val K with u|u
    · have p:i.val+j.val < space s:=by omega
      simp only [Nat.ModEq,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt r.isLt]
    · rw [hy _ u]
      aesop
  rw [hx _ t]
  aesop

omit [∀ (i : Fin d), NeZero (s i)] in
theorem scoreboard (t) (x y : Fin (space s)→ℕ) (K:ℕ)
    (hx:∀ v,K≤v.val → x v=0) (hy:∀ v,K≤v.val → y v=0) (q0:2*K≤ space s) :
    score t (tally (s:=s) x y)=score t x * score t y := by
  unfold score tally
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  rcases lt_or_ge i.val K with p|p
  · rcases lt_or_ge j.val K with c|c
    · have h : i.val+j.val < space s := by omega
      let k : Fin (space s):= ⟨_,h⟩
      rw [sum_eq_single k]
      · rw [ite_eq_left rfl]
        change t^(i.val+j.val)*_=_
        rw [pow_add]; ring
      · intro u _ e
        have hh : i.val+j.val≠u.val:=fun m=>e (Fin.ext m.symm)
        simp [hh]
      · simp
    simp [hy j c]
  simp [hx i p]

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Carry_Figure
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Carry
open Code Bits Staff Strip

/- Closed header/setup language for polynomial time binary magnitudes with polynomial bit
length; can mint unary output on demand when the analysis validates its allowance. No random access.
-/
variable {I : Type} (r : Regime I)
namespace Figure
variable {r}
variable {a b : I→ℕ} (u:Figure r a) (v: Figure r b)
include u
include v
omit u v
include u v
omit v

theorem phrase_ (v:Realizes r b) (p:∀ i,a i<2^b i) :
    r.Has (fun i=> phrase (b i) (a i)) := by
  simpa only [short,Nat.mod_eq_of_lt (p _)] using u.write v

omit u
theorem fact (h: Realizes r a) :
    Figure r (fun i=> Nat.factorial (a i)) :=
  ⟨_,Regime.Has.thenDo (g:=fun i=> tally (a i)) h factorCost,fun _i=>factors_v _⟩
end Figure
end Carry

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Plan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Code Strip Carry Bits Staff Param
variable {I : Type} {r : Regime I} (n : I→ℕ)

namespace Guide
variable (g:Guide r n)
include g
theorem jumps :
    Realizes r (batches ∘ n) :=
  ((g.tensorSize n).dividing (g.generator n)).minused (.fix 1)
theorem excess :
    Realizes r (border ∘ n) :=
  (g.generator n).plus ((g.tensorSize n).rem (g.generator n))
theorem vision :
    Realizes r (facing ∘ n) :=
  (g.positions n).times (g.tensorSize n)
theorem depth :
    Realizes r (faces ∘ n) :=
  (g.vision n).dividing (g.generator n)
theorem mod_ :
    Realizes r (trace_ ∘ n) :=
  (g.vision n).rem (g.generator n)

-- individual axis data in polynomial directories p
theorem side_long : Figure r (wall ∘ n) :=
  (Figure.natural 2).repeated (g.tensorSize n)
theorem side_short : Figure r (room ∘ n) :=
  (Figure.natural 2).repeated (g.reducedTensor n)
theorem root :
    Figure r (nugget ∘ n) := by
  let d := Figure.of_spoken (g.spread n)
  let t := g.side_short n
  let c := (Figure.natural 8).multiplied d
  let b := Figure.natural (r:=r)
  let S := (((c.subtracted (b 1)).multiplied t).quotients c).rooted
  exact (b 1).maximum (((b 2).multiplied (S.quotients (b 2))).subtracted (b 1))
theorem D :
    Figure r (fun i=> red (lanes (n i)) (nugget (n i))) :=
  ((Figure.natural 2).multiplied (Figure.fact (g.spread n))).multiplied (g.root n)
theorem section_ :
    Figure r (fun i=> lift_ (lanes (n i)) (wall (n i)) (red (lanes (n i)) (nugget (n i)))) := by
  let c := (Figure.natural 8).multiplied (Figure.of_spoken (g.spread n))
  exact (((c.subtracted (.natural 2)).multiplied (g.side_long n)).quotients
    (c.multiplied (g.D n))).added (.natural 1)

variable {x:I→ℕ} (h:Realizes r x)
include h
theorem shorten :
    Classified r (fun i=>Param.short (n i) (x i)) := by
  let z := g.positions n
  have t := (Regime.Has.pair (g:=fun i=>tally (x i)) (f:=fun i=>tally (abbreviated (n i))) h z).ez
    (Iter.linked (X:=Unit) (Y:=Unit))
  simp only [tally_length] at t
  exact ⟨_,t,fun _=>by simp [Param.short]⟩
theorem radix_ :
    Realizes r (fun i=> axle (n i) (x i)) :=
  Realizes.select (g.reducedTensor n) (g.tensorSize n) (g.shorten n h)
theorem length_ :
    Figure r (fun i=> side (n i) (x i)) :=
  (Figure.natural 2).repeated (g.radix_ n h)
theorem size_ :
    Figure r (fun i=> moduli (n i) (x i)) :=
  Figure.variant ((g.root n).repeated (.fix 2))
    ((((g.section_ n).added (Figure.of_spoken h)).multiplied (g.D n)).added (.natural 1))
    (g.shorten n h)

-- extension to tally loop
theorem abroad :
    Guide (signal x h) (n ∘ (Sigma.fst : Across x→I)) := by
  obtain ⟨v,e,i⟩ := g.amount_
  exact ⟨v ∘ Staff.at_ x,sendRoof x h _ e,fun a=>i a.1⟩
end Guide
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_News
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- packet standards and pricing -/
namespace Brief
open Code Carry Bits Staff Param Strip Loom Filter

/- Header size measured in budget. Always the binary input length; all
other data in directory generated on the tapes. -/
variable {I:Type} (n:I→ℕ)

-- Resize to memory scale for table assembly
variable {n}

-- Of just simultaneous scouts
theorem camera {r:Regime I} (n:I→ℕ) (g:Guide r n) :
    let L (x:I) := List.ofFn fun j:Fin (scouts (n x))=> Bits.short (span_ (n x))
      (Param.moduli (n x) j.val)
    r.Has L := by
  let f := scouts ∘ n
  let F:=g.positions n
  apply harvest f F
  let p:= Sigma.fst (β:=fun i=>Fin (f i))
  exact ((g.abroad n F).size_ (n ∘ p) (floor_ f F)).write (landing f F _ (g.tensorSize n))
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Mantissa
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- Polynomial-sized signed integer code -/
namespace Brief
open Code Carry Grid Bits Staff Strip

theorem regV (w) :
    whole (register w)=value w := by simp [whole,register,tag]
theorem negated {x:S} : negative x= decide (whole x<0) := by
  unfold negative whole
  rw [lt_r]
  cases h:x.1
  · simp [tag]
  by_cases a:value x.2=0
  · simp [tag,a]
  have v : (0:ℤ) < value x.2 := by exact_mod_cast Nat.pos_of_ne_zero a
  rw [value_nil]; simp [tag, Nat.pos_of_ne_zero a]

theorem beforeV (x y) : before (x,y) = decide (whole x < whole y) := by
  unfold before; dsimp only; rw [negated,plus_v,Grid.neg_r]
  exact decide_eq_decide.mpr (by omega)

theorem sq_close (x:S) (y:Word) (v : 0 < value y):
    |(whole (sq (x,y)):ℝ) - (whole x:ℝ)/(value y:ℝ)| ≤ 1 := by
  have e (a b:ℕ) (v : 0<b):
      |((a/b:ℕ):ℝ) - (a:ℝ)/(b:ℝ)| ≤1 := by
    have h:(0:ℝ)<b := by exact_mod_cast v
    rw [abs_le]
    constructor
    · have E:= (((div_le_iff₀ h).mpr (show (a:ℝ)≤(1+(a/b:ℕ))*b from by
        exact_mod_cast (show a≤(1+a/b)*b by
          have z:= Nat.div_add_mod' a b
          have y:= Nat.mod_lt a v
          rw [Nat.add_mul,Nat.one_mul]; omega)))
        : (a:ℝ)/b ≤ 1+(a/b:ℕ))
      linarith
    · have g : ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b :=
        (le_div_iff₀ h).mpr (by exact_mod_cast Nat.div_mul_le_self _ _)
      linarith
  unfold whole
  rw [Int.cast_mul,Int.cast_mul, ← mul_div_assoc', ← mul_sub,abs_mul]
  have h : |((tag x.1:ℤ):ℝ)|=1 := by exact_mod_cast Grid.tag_v x.1
  rw [h,one_mul]
  simp only [Int.cast_natCast,(division_rules x.2 y).1]
  exact e _ _ v

theorem waveV (x:List S):
    whole (wave x)=(x.map whole).sum := by
  have e (p:S) (q:List S) :
    whole (q.foldl (fun x b=>Grid.plus (x,b)) p)= whole p+(q.map whole).sum := by
    induction q generalizing p with
    | nil=>simp
    | cons a q ih=>
      simp only [List.foldl_cons,ih,plus_v,List.map_cons,List.sum_cons] <;> ring
  change whole (List.foldl (fun x b=>_root_.OAI.Computability.IntegerMultiplication.Grid.plus (x,b)) (false,[]) x)=_
  rw [e,show whole (false,[])=0 from rfl,zero_add]
theorem chainsV (x:List S):
    whole (chains x)=(x.map whole).prod := by
  have e (p:S) (q:List S) :
    whole (q.foldl (fun x b=>times (x,b)) p)= whole p*(q.map whole).prod := by
    induction q generalizing p with
    | nil=>simp
    | cons a q ih=>simp [List.foldl_cons,ih,mul_assoc]
  change whole (List.foldl (fun x b=>times (x,b)) (false,[true]) x)=_
  rw [e,show whole (false,[true])=1 from rfl,one_mul]

theorem steps_v (x:S) (q:Tally) :
    whole (stepper (x,q))=(whole x)^q.length := by simp [stepper,chainsV,List.map_const']
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Signed
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Code Carry Bits Grid Staff Strip

variable {I:Type} (r:Regime I)
noncomputable def Signed (z:I→ℤ) := ∃ x:I→S, r.Has x ∧ ∀ i,whole (x i)=z i

namespace Signed
variable {r}
theorem up {x:I→ℕ} (t:Figure r x) :
    Signed r (fun i=> (x i:ℤ)) := by
  obtain ⟨f,p,u⟩ := t
  exact ⟨_,p.thenDo positivist,fun i=> (regV _).trans (by rw [u])⟩

variable {x y:I→ℤ} (p:Signed r x) (q:Signed r y)
include p
theorem negative : Signed r (fun i=> -x i) := by
  obtain ⟨f,t,e⟩:=p
  exact ⟨_,t.ez easy_neg,fun i=> (Grid.neg_r _).trans (by dsimp only; rw [e])⟩
theorem down :
    Figure r (fun i=>(x i).natAbs) := by
  obtain ⟨f,t,e⟩:= p
  exact ⟨_,t.ez Easy.snd,fun i=> by dsimp only; rw [← e,Grid.normal]⟩
omit p in
theorem fixed (a:ℤ) : Signed r (fun _=>a) := by
  have h : |a.sign| ≤ 1 := by
    rcases lt_trichotomy (0:ℤ) a with h|h|h <;>
      first|rw [Int.sign_eq_one_of_pos h];norm_num|rw [← h];decide|rw [Int.sign_eq_neg_one_of_neg h]; norm_num
  by_cases v : 0≤a
  · have e : (a.toNat:ℤ)=a := by simp [v]
    have H := up (Figure.natural (r:=r) a.toNat); simp only [e] at H; exact H
  have w : 0≤ -a := by omega
  have e : - ((-a).toNat:ℤ)=a := by omega
  have H := (up (Figure.natural (r:=r) (-a).toNat)).negative
  simpa only [e] using H

include q
theorem operator2 {a:ℤ→ℤ→ℤ} {b:S×S→S}
    (t: Poly b) (h:∀ x y,whole (b (x,y))=a (whole x) (whole y)) :
    Signed r (fun i=>a (x i) (y i)) := by
  obtain ⟨f,T,e⟩:=p
  obtain ⟨g,u,l⟩:=q
  exact ⟨_,(T.pair u).thenDo t,fun i=> by simp only [h,e,l]⟩
theorem adding :
    Signed r (fun i=>x i+y i) := operator2 p q easy_plus.poly Grid.plus_v
theorem multiplying :
    Signed r (fun i=> x i*y i) := operator2 p q timeP timeV
theorem subtraction :
    Signed r (fun i=>x i-y i) := by simp only [sub_eq_add_neg]; exact p.adding q.negative
theorem ordered :
    Classified r (fun i=>x i<y i) := by
  obtain ⟨f,T,e⟩:=p; obtain ⟨g,Q,v⟩:=q
  exact ⟨_,(T.pair Q).thenDo beforeP,fun i=> by simp [beforeV,e,v]⟩
theorem choose {z:I→Prop} [DecidablePred z] (h:Classified r z) :
    Signed r (fun i=> if z i then x i else y i) := by
  obtain ⟨f,t,e⟩:=p; obtain ⟨g,Q,v⟩:=q; obtain ⟨a,u,H⟩:=h
  have V := (u.pair (t.pair Q)).ez (condition (X:=Bool × S × S) Prod.fst (fun i=>i.2.1) (fun i=>i.2.2) (by fun_prop) (by fun_prop) (by fun_prop))
  refine ⟨_,V,?_⟩
  intro i; specialize H i; cases w:a i <;> simp [v,e,w ▸ H]
omit q
theorem power {a} (u:Realizes r a) :
    Signed r (fun i=>x i^a i) := by
  obtain ⟨f,t,e⟩:=p
  exact ⟨_,(t.pair (f:=fun i=> tally (a i)) u).thenDo stepP,fun _=> by simp only [steps_v,e,tally_length]⟩
theorem toNat :
    Figure r (fun i=>(x i).toNat) := by
  have e := (Figure.variant (Figure.natural 0) p.down (p.ordered (.fixed 0)))
  suffices H : ∀ i, (x i).toNat=(if x i<0 then 0 else (x i).natAbs) from by simp only [H];exact e
  intro i; cases x i <;> simp

omit p
-- finite sum
variable {A:Type*} (n:ℕ)
variable (m:I→ℕ) (t:Realizes r m) (v:(i:I)→Fin (m i)→ℤ)
variable (s:Signed (_root_.OAI.Computability.IntegerMultiplication.Staff.signal m t) (fun i:Across m=> v i.1 i.2))
include s
theorem sums :
    Signed r (fun i=>∑ a,v i a) ∧ Signed r (fun i=>∏ a,v i a) := by
  obtain ⟨x,h,e⟩:=s
  let V i:=List.ofFn (fun a=>x ⟨i,a⟩)
  have H : r.Has V := harvest m t _ h
  have p i : (V i).map Grid.whole=List.ofFn (v i) := by simp [V,List.map_ofFn,Function.comp_def,e]
  exact ⟨⟨_,H.thenDo waveP,fun i=> by rw [waveV,p,summing]⟩,
    ⟨_,H.thenDo chainsP,fun i=> by rw [chainsV,p,forming]⟩⟩
end Signed
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Fraction
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Ask.code_true _root_.OAI.Computability.IntegerMultiplication.Dusk.trips _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Code Carry Bits Grid Staff Strip

noncomputable def live (x:Ticket) : Prop := 0 < value x.2
noncomputable def view (x:Ticket) : ℝ := (whole x.1:ℝ)/(value x.2:ℝ)
theorem fuse_v (x y) (a:live x) (b:live y):
    view (fuse (x,y))=view x+view y ∧ live (fuse (x,y)) := by
  unfold view fuse live
  constructor
  · rw [Grid.plus_v,timeV,timeV,tm_value,regV,regV]
    push_cast
    have h : (value x.2:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast a)
    have t : (value y.2:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast b)
    field
  rw [tm_value]; exact Nat.mul_pos a b

theorem sumTicket_v (x) (h : ∀ y∈x,live y) :
    view (sumTicket x)=(x.map view).sum ∧ live (sumTicket x) := by
  have e (x:List Ticket) (s:Ticket) (p:live s) (h:∀ y∈x,live y) :
      let T := x.foldl (fun s y=> fuse (s,y)) s
      view T=view s+(x.map view).sum ∧ live T := by
    induction x generalizing s with
    | nil=> exact ⟨by simp,p⟩
    | cons a x ih=>
      have v:= fuse_v _ _ p (h a (by simp))
      obtain ⟨i,g⟩ := ih (fuse (s,a)) v.2 (fun y e=>h y (by simp [e]))
      exact ⟨by dsimp only [List.foldl_cons]; rw [i,v.1,List.map_cons,List.sum_cons]; ring,g⟩
  obtain ⟨t,g⟩:=e x ((false,[]),[true]) (by simp [live]) h
  exact ⟨by simpa [sumTicket,view,whole] using t,g⟩

end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Blot
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Code Carry Bits Grid Staff Strip

variable {J:Type} (r:Regime J)
/-- rational-valued real expression under construction. Size is bit length not value!
Denominator is positive integer. -/
noncomputable def Blot (f:J→ℝ) : Prop :=
  ∃ (a:J→ℤ) (b:J→ℕ), Signed r a ∧ Figure r b ∧ (∀ i,0<b i) ∧
    ∀ i, f i=(a i:ℤ)/(b i:ℝ)
namespace Blot
variable {r} {x y:J→ℝ}
theorem integer {m:J→ℤ} (h : Signed r m) :
    Blot r (fun i=>(m i:ℝ)) := ⟨m,(fun _=>1),h,.natural 1,(by simp),by simp⟩
theorem constant (n:ℤ) :
    Blot r (fun _=>(n:ℝ)) := integer (.fixed n)
theorem natural {m:J→ℕ} (h:Figure r m) :
    Blot r (fun i=>(m i:ℝ)) := by simpa only [Int.cast_natCast] using integer (Signed.up h)
variable (h:Blot r x) (q:Blot r y)
include h q

theorem adding :
    Blot r (fun i=>x i+y i) := by
  obtain ⟨a,b,s,j,v,e⟩:=h
  obtain ⟨c,d,u,t,w,f⟩:=q
  refine ⟨_,_,(s.multiplying (Signed.up t)).adding (u.multiplying (Signed.up j)),j.multiplied t,fun i=>Nat.mul_pos (v i) (w i),fun i=>?_⟩
  specialize v i; specialize w i
  dsimp only; rw [e,f]; push_cast
  have B:(b i:ℝ) ≠0:= by exact_mod_cast (Nat.ne_of_gt v)
  have D:(d i:ℝ) ≠0:= by exact_mod_cast (Nat.ne_of_gt w)
  field
theorem times :
    Blot r (fun i=> x i*y i) := by
  obtain ⟨a,b,s,l,v,e⟩:=h
  obtain ⟨c,d,u,t,w,f⟩:=q
  refine ⟨_,_,s.multiplying u,l.multiplied t,fun i=>Nat.mul_pos (v i) (w i),fun i=>?_⟩
  dsimp only; rw [e,f]; push_cast; simp only [div_mul_div_comm]
theorem compared :
    Classified r (fun i=> x i<y i) := by
  obtain ⟨a,b,s,j,v,e⟩:=h
  obtain ⟨c,d,u,t,w,f⟩:=q
  have eq i : (x i<y i) ↔ a i*d i < c i*b i := by
    have t₀ : (0:ℝ)<b i := by exact_mod_cast v i
    have s₀ : (0:ℝ)<d i := by exact_mod_cast w i
    rw [e,f,div_lt_div_iff₀ t₀ s₀]
    norm_cast
  simp_rw [eq]
  exact (s.multiplying (Signed.up t)).ordered (u.multiplying (Signed.up j))
theorem choice {a:J→Prop} [DecidablePred a] (t:Classified r a) :
    Blot r (fun i=> if a i then x i else y i) := by
  obtain ⟨l,m,s,j,v,e⟩:=h
  obtain ⟨c,d,u,z,w,f⟩:=q
  exact ⟨_,_,s.choose u t,j.variant z t,fun i=> by split <;> [exact v i; exact w i],fun i=> by dsimp only; split <;> [exact e i; exact f i]⟩

theorem minimum :
    Blot r (fun i=>min (x i) (y i)) := by
  simpa only [min_def_lt] using h.choice q (h.compared q)
theorem maximum :
    Blot r (fun i=>max (x i) (y i)) := by
  simpa only [max_def_lt] using q.choice h (h.compared q)
omit q
theorem minus :
    Blot r (fun i=> -x i) :=
  let ⟨a,b,s,t,v,e⟩:=h
  ⟨_,_,s.negative,t,v,fun i=> by dsimp only; rw [e]; push_cast <;> ring⟩
include q in
theorem sub :
    Blot r (fun i=>x i-y i) := by simpa only [sub_eq_add_neg] using h.adding q.minus
theorem power {a:J→ℕ} (u: Realizes r a) :
    Blot r (fun i=>x i^a i) :=
  let ⟨p,b,s,t,v,e⟩:=h
  ⟨_,_,s.power u,t.repeated u,fun i => Nat.pow_pos (v i),fun i=> by dsimp only; rw [e]; push_cast; rw [div_pow]⟩
-- seldom need denominator reciprocal variable except common. positive assumption easier.
theorem invpos (v : ∀ i,0 < x i) :
    Blot r (fun i=> (x i)⁻¹) := by
  obtain ⟨a,b,s,t,l,e⟩:=h
  have w i : 0 < a i := by
    have t := v i
    rw [e] at t
    have d:(0:ℝ)<b i := by exact_mod_cast l i
    have q:(0:ℝ)<a i := by rw [lt_div_iff₀ d] at t; simpa using t
    exact_mod_cast q
  refine ⟨_,_,Signed.up t,s.toNat,(fun i=>by have:= w i; omega),fun i=>?_⟩
  have g : (Int.toNat (a i):ℤ)=a i := by have := w i; omega
  dsimp only; rw [e,inv_div]
  congr 1
  exact_mod_cast g.symm

include q in
theorem ratio (v:∀ i,0<y i) :
    Blot r (fun i=> x i/y i) := by simpa [div_eq_mul_inv] using h.times (q.invpos v)

theorem ticket :
    ∃ b : J→Ticket,r.Has b ∧ (∀ i,live (b i)) ∧ ∀ i,view (b i)=x i := by
  obtain ⟨a,t,⟨s,V,e⟩,⟨p,T,u⟩,v,g⟩:=h
  refine ⟨_,V.pair T,fun i=>by change 0<value _; rw [u]; exact v i, fun i=>?_⟩
  rw [g]; unfold view; dsimp only; rw [e,u]
omit h
theorem exam (b : J→Ticket) (T:r.Has b) (v:∀ i,live (b i)) :
    Blot r (fun i=>view (b i)) :=
  ⟨_,_,⟨_,T.ez Easy.fst,fun _=>rfl⟩,⟨_,T.ez Easy.snd,fun _=>rfl⟩,v,fun _=>rfl⟩

variable (n:J→ℕ) (p:Realizes r n) (f:(i:J)→Fin (n i)→ℝ)
variable (T : Blot (_root_.OAI.Computability.IntegerMultiplication.Staff.signal n p) fun i:Across n=> f i.1 i.2)
include T
theorem sums :
    Blot r (fun i=>∑ j,f i j) := by
  obtain ⟨u,t,a,b⟩:=T.ticket
  have h := (harvest n p (fun i v=> u ⟨i,v⟩) t).thenDo sumTicketP
  let d i := List.ofFn (fun j=> u ⟨i,j⟩)
  have e (i:J) := sumTicket_v (d i) (fun x v=> by
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp v; exact a _)
  have x : r.Has (fun i=>sumTicket (d i)) := h
  have E := exam _ x (fun i=> (e i).2)
  have B (i:J) : ∀ j,view (u ⟨i,j⟩)=f i j := fun j=>b _
  have W i : view (sumTicket (d i))=∑ j,f i j := by
    rw [(e i).1]
    unfold d; rw [List.map_ofFn,Signed.summing]
    simp only [Function.comp_def,B]
  simpa only [W] using E
-- map to lower index
omit T
include h p in
theorem extend :
    Blot (_root_.OAI.Computability.IntegerMultiplication.Staff.signal n p) (x ∘ Sigma.fst) := by
  obtain ⟨u,t,a,b⟩:=h.ticket
  have q := sendRoof n p _ (show r.Small (send ∘ u) from t)
  refine ?_
  have Z := exam _ (show (_root_.OAI.Computability.IntegerMultiplication.Staff.signal n p).Has (u ∘ Sigma.fst) from q) (fun i=>a i.1)
  simpa only [Function.comp_def,b] using Z
end Blot
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Curve
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Strip Staff Carry Grid Complex
variable {J:Type} (r:Regime J)
noncomputable def Curve (f:J→ℂ) := Blot r (fun i=> (f i).re) ∧ Blot r (fun i=> (f i).im)
namespace Curve
variable {r}
theorem real {f:J→ℝ} (h : Blot r f) :
    Curve r (fun i=>(f i:ℂ)) := ⟨h,by simpa [Blot,Curve] using (Blot.constant (r:=r) (0:ℤ))⟩
theorem imag {f:J→ℝ} (h : Blot r f):
    Curve r (fun i=> (f i:ℂ)*Complex.I) := by
  unfold Curve; simp; exact ⟨(by simpa using (Blot.constant (r:=r) (0:ℤ))),h⟩
theorem constant (n:ℤ) :
    Curve r (fun _=>(n:ℂ)) := by simpa only [Complex.ofReal_intCast] using Curve.real (Blot.constant (r:=r) n)
variable {x y:J→ℂ} (h:Curve r x) (p:Curve r y)
include h p
theorem mul : Curve r (fun i=>x i *y i) :=
  ⟨(h.1.times p.1).sub (h.2.times p.2),
    (h.1.times p.2).adding (h.2.times p.1)⟩
omit p
theorem fixedPower (k:ℕ) : Curve r (fun i=>x i^k) := by
  induction k with
  | zero=> simp only [pow_zero]; simpa using (constant (r:=r) 1)
  | succ n ih=> simp_rw [pow_succ]; exact ih.mul h

-- Complex I power alternating ±
omit h in
theorem oddity {n:J→ℕ} (v:Realizes r n) :
    Curve r (fun i=>Complex.I^n i) := by
  let H:Blot r (fun _=>(-1:ℝ)) := by simpa only [Int.cast_neg,Int.cast_one] using (Blot.constant (r:=r) (-1))
  have u: Blot r (fun i=>(-1:ℝ)^(n i/2)) := H.power (v.dividing (.fix 2))
  have w: Classified r (fun i=> n i%2=0) := by
    have T:= (Realizes.below (Realizes.rem v (.fix 2)) (.fix 1))
    simpa only [Nat.lt_one_iff] using T
  have i₁:= real u
  have i₂:= imag u
  unfold Curve
  have t (i): Complex.I^(n i)=(if n i%2=0 then ((-1)^(n i/2):ℂ)
    else ((-1)^(n i/2):ℂ)*Complex.I) := by
    have eq : 2*(n i/2) + n i%2=n i:= by omega
    nth_rw 1 [← eq]
    rw [pow_add,pow_mul,I_sq]
    split
    · next h=>rw [h,pow_zero,mul_one]
    · next h=>rw [show n i%2=1 by omega,pow_one]
  simp_rw [t,show ∀ j:ℕ,(-1:ℂ)^j= ((↑((-1:ℝ)^j)):ℂ) by simp]
  have T₁ : Curve r (fun i=> if n i%2=0 then (↑((-1:ℝ)^(n i/2)):ℂ) else ↑((-1:ℝ)^(n i/2))*Complex.I) := by
    unfold Curve; simp only [apply_ite Complex.re, apply_ite Complex.im]
    exact ⟨i₁.1.choice i₂.1 w,i₁.2.choice i₂.2 w⟩
  exact T₁

omit h
theorem sums {n:J→ℕ} {v:Realizes r n} (f:(i:J)→Fin (n i)→ℂ)
    (h:Curve (_root_.OAI.Computability.IntegerMultiplication.Staff.signal n v) (fun i:Across n=> f i.1 i.2)) :
    Curve r (fun i=>∑ j:Fin (n i),f i j) := by
  unfold Curve
  simp only [Complex.re_sum,Complex.im_sum]
  exact ⟨Blot.sums _ _ _ h.1, Blot.sums _ _ _ h.2⟩
end Curve
end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Winds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief.Signed
open Code Staff Strip Carry IntegerMultiplication.Fourier
variable {I:Type} {r:Regime I}
theorem modulo {a:I→ℤ} {m:I→ℕ} (p:Signed r a) (q:Figure r m)
    (h:∀ i,0< m i) :
    Figure r (fun i=>(a i%(m i:ℤ)).toNat) := by
  let b:=p.down.modded q
  have P:= Figure.variant ((q.subtracted b).modded q) b (p.ordered (.fixed 0))
  have eq i : (a i%(m i:ℤ)).toNat=
      (if a i<0 then (m i-(a i).natAbs%m i)%m i else (a i).natAbs % m i) := by
    let v:=a i
    let t:=m i
    specialize h i
    change (v %(t:ℤ)).toNat=ite _ _ _
    change (v %(t:ℤ)).toNat=(if v<0 then (t-v.natAbs%t)%t else v.natAbs % t)
    split
    · next z=>
      have e : v = - (v.natAbs:ℤ) := by rw [Int.natCast_natAbs,abs_of_neg z]; simp
      let y:= v.natAbs%t
      have u : y<t := Nat.mod_lt _ h
      have v1 : ((t-y:ℕ):ℤ) ≡ v [ZMOD (t:ℤ)] := by
        rw [Nat.cast_sub u.le]
        have Q : (t:ℤ) ≡ 0 [ZMOD t] := Int.modulus_modEq_zero
        have X : (y:ℤ) ≡ -v [ZMOD (t:ℤ)] := by
          unfold y
          rw [Int.natCast_mod,Int.natCast_natAbs,abs_of_neg z]
          simp [Int.ModEq]
        exact (Q.sub X).trans (by simp)
      have i₁ : (((t-y)%t:ℕ):ℤ)=v%(t:ℤ) := by rw [Int.natCast_mod]; exact v1
      simp only [← i₁,Int.toNat_natCast]; rfl
    · next z =>
      have v1 : ((v.natAbs%t:ℕ):ℤ)=v%(t:ℤ) := by rw [Int.natCast_mod,Int.natCast_natAbs,abs_of_nonneg (by omega)]
      rw [← v1, Int.toNat_natCast]
  simp_rw [eq]
  exact P
theorem pin {n:I→ℕ} {a:I→ℤ} (p:Signed r a) (t:Figure r n)
    [e:∀ i,NeZero (n i)] :
    Figure r (fun i=>(wrap (n i) (a i)).val) := p.modulo t (fun _i=> Nat.pos_of_ne_zero (NeZero.ne _))
end Brief.Signed

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Garden_Hay
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Garden
open Code Brief Carry Grid IntegerMultiplication.Fourier Staff Strip
variable {I:Type} {r:Regime I} (n:I→ℕ) (p:Realizes r n)
include p
theorem ferryF {a:I→ℕ} (h:Figure r a) :
    Figure (_root_.OAI.Computability.IntegerMultiplication.Staff.signal n p) (fun i:Across n=> a i.1) := by
  obtain ⟨f,t,v⟩:=h
  exact ⟨f ∘ Sigma.fst,sendRoof n p _ t,fun i=>v _⟩
variable {D s t l:I→ℕ}
variable [∀ i,NeZero (s i)]
variable (d:Realizes r D) (S:Realizes r s) (T:Realizes r t) (L:Realizes r l)

omit p
include d
omit d
variable {i:(j:I)→Spot (s j)}
variable (x:Figure r (fun j=>(i j).val))
include S T x

include d

omit x
omit d S T in
theorem ident {a b:I→ℕ} (p:Figure r a) (q:Figure r b) :
    Classified r (fun i=>a i=b i) := by
  obtain ⟨f,W,F⟩:=p.compare_ q
  obtain ⟨g,V,G⟩:=q.compare_ p
  have P:= (W.pair V).ez (Easy.finite (fun p: Bool× Bool=>!(p.1||p.2)))
  refine ⟨_,P,?_⟩
  intro i
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff]
  simp only [← Bool.not_eq_true,← F,← G]
  omega

end Garden

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Hoard
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.numeralP _root_.OAI.Computability.IntegerMultiplication.Halo.numeralR
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open Param Net IntegerMultiplication.Fourier Staff IntegerMultiplication.Star
open Finset Real
variable {n:ℕ}

-- binary envelope arithmetic
noncomputable section
noncomputable def hi (n:ℕ) (a:ℕ) : ℝ := 2^(a*P n)
@[simp] theorem hi0 (n): hi n 0=1 := by simp [hi]
theorem hi1 (n a): 1 ≤ hi n a := one_le_pow₀ (by norm_num)
theorem hi_mono (n) : Monotone (hi n) := fun x y i=> pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right (P n) i)
@[simp] theorem heightA (n a b):
    hi n a * hi n b=hi n (a+b) := by rw [hi,hi,hi, Nat.add_mul,pow_add]
theorem way(n):
    2 ≤ hi n 1 := calc
  _ = (2:ℝ)^(1:ℕ) := by simp
  _ ≤ _ := by unfold hi; have : 1≤P n:=budget_p _; gcongr; norm_num; omega
theorem invp(n):
    err n > 0 := by unfold err; positivity
theorem err1 (n) : err n≤1 := by rw [err]; apply div_le_self zero_le_one; exact hi1 n 3000

theorem stop (n):
    err n * hi n 3000=1 := by rw [err,hi]; field
theorem overhead (a n):
    (2:ℝ)*hi n a ≤ hi n (a+1) := calc
  _ ≤ hi n 1 * hi n a := mul_le_mul_of_nonneg_right (way n) (by linarith [hi1 n a])
  _ = _ := by simp [Nat.add_comm 1 a]

theorem price (n):
    (2:ℝ)^W n=hi n 8192 := rfl
theorem fraction (n):
    (2:ℝ)^F n=hi n 4096 := rfl

theorem round_n (n) :
    3*drop_ (F n) ≤ err n := by
  unfold drop_ err F
  rw [one_div,inv_pow]
  -- clear denominators
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have v:= budget_p n
  calc
    _ ≤ (2:ℝ)^((2:ℕ)+3000*P n) := by rw [pow_add]; nlinarith [show 0<(2:ℝ)^(3000*P n) by positivity]
    _ ≤ _ := by have t : 1≤P n:=budget_p _; exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem model (n):
    hi n 1000* (2:ℝ)^F n+2 < (2:ℝ)^W n := by
  rw [fraction,heightA,price]
  have A:= way n
  have R:= hi1 n (1000+4096)
  have L: hi n 1 ≤ hi n (1000+4096) := hi_mono _ (by decide)
  have i:=overhead (1000+4096) n
  calc
    _ ≤ hi n (1000+4096+1) := by linarith
    _ < _ := by
      unfold hi; have t:= budget_p n
      apply pow_lt_pow_right₀ (by norm_num)
      change (1000+4096+1)*budget n<8192*budget n
      omega

theorem digitRoom (n):
    P n ≤ W n := by unfold W; omega
theorem fixRoom n : Param.faces n ≤ W n + 1 :=
  ((Param.face_margin n).1.trans (Param.face_margin n).2).trans (Nat.le_trans (digitRoom _) (Nat.le_succ _))

-- envelope weight product
theorem weight1 (n) : 1≤Scale.weight n := one_le_pow₀ (by norm_num)
theorem weightPay (n) :
    Scale.weight n ^ lanes n ≤ hi n 24 := by
  unfold Scale.weight hi slope
  rw [← pow_mul]
  have p := wall_small n
  have a : lanes n ≤ budget n := Nat.le_self_pow (by decide) _
  have b : R n*lanes n ≤ budget n := by
    unfold R paramR budget
    rw [← pow_succ]
    exact pow_le_pow_right₀ (lanes_pos n) (by decide)
  change (2:ℝ)^_≤_
  apply pow_le_pow_right₀ (by norm_num)
  unfold ell P
  nlinarith

theorem weightPrice (n):
    Scale.weight n ≤ hi n 24 :=
  le_trans (le_self_pow₀ (weight1 n) (by have h:=lanes_pos n; omega)) (weightPay n)

variable (h:Season n)
include h

noncomputable def wash (n:ℕ):ℝ := (2:ℝ)^(4*(ell n+R n+1))
omit h
theorem wash1 (n):1 ≤ wash n := one_le_pow₀ (by norm_num)
theorem wash_sq (n):wash n*wash n=Scale.weight n := by unfold wash Scale.weight slope;rw [← pow_add]; congr 1; omega
theorem wash_le (n):wash n ≤ hi n 24 :=
  le_trans (le_mul_of_one_le_right (by linarith [wash1 n] : 0≤wash n) (wash1 n)) (le_trans (le_of_eq (wash_sq n)) (weightPrice n))
theorem well (n):
    (wall n:ℝ) ≤ wash n := by
  unfold wash wall; push_cast
  apply pow_le_pow_right₀ (by norm_num)
  unfold ell; omega

end
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Deeds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open Param Staff Grid Code Brief IntegerMultiplication.Star Strip Carry Dusk
open scoped BigOperators Real
variable {I:Type} {r:Regime I} (n:I→ℕ)
structure Calendar (r:Regime I) (n:I→ℕ) : Prop where
  shines : ∀ i,Season (n i)
  guide : Guide r n
  localRoom : Realizes r (wall ∘ n)
namespace Calendar
variable (q:Calendar r n)
include q
theorem royalty : Realizes r (lanes ∘ n) := q.guide.spread n
theorem fraction : Realizes r (Scale.F ∘ n) :=
  (.times (Realizes.fix _) (q.guide.fund n))
theorem format : Realizes r (Scale.W ∘ n) :=
  (.times (Realizes.fix _) (q.guide.fund n))
theorem rate : Realizes r (Scale.J ∘ n) :=
  ((Figure.of_spoken (q.royalty n)).repeated (.fix 9)).pay (by
    let a:= (diameter _ (q.royalty n)).pow 9
    exact a)
theorem lamp : Realizes r (Scale.L ∘ n) :=
  ((Figure.of_spoken (q.royalty n)).repeated (.fix 26)).pay ((diameter _ (q.royalty n)).pow _)
theorem drills : Realizes r (Scale.K ∘ n) :=
  ((Figure.of_spoken (q.royalty n)).repeated (.fix 18)).pay ((diameter _ (q.royalty n)).pow _)
variable (m:I→ℕ)
theorem levels (p:Realizes r m) :
    Calendar (_root_.OAI.Computability.IntegerMultiplication.Staff.signal m p) (n ∘ (Sigma.fst:Across m→I)) :=
  ⟨(fun v=> q.shines v.1),q.guide.abroad n p,landing m p _ q.localRoom⟩
end Calendar
variable {n}

structure RoomLine (r : Regime I) (n:I→ℕ) (i:(j:I)→Direction (n j)) : Prop extends Calendar r n where
  aux_ : Realizes r (fun j=> (i j).val)
variable (i:(j:I)→Direction (n j))
namespace RoomLine
variable (Q:RoomLine r n i)
noncomputable abbrev s (x:I) := moduli (n x) (i x)
noncomputable abbrev t (x:I) := Param.side (n x) (i x)
include Q

theorem levels (m:I→ℕ) (p : Realizes r m) :
    RoomLine (_root_.OAI.Computability.IntegerMultiplication.Staff.signal m p) (n ∘ (Sigma.fst:Across m→I)) (fun x=> i x.1) :=
  ⟨Q.toCalendar.levels n m p,landing m p _ Q.aux_⟩

open IntegerMultiplication.Fourier
end RoomLine
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Stars
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open Param Code Carry Brief Staff Strip Loom Hook Dusk Grid IntegerMultiplication.Star
open IntegerMultiplication.Fourier
variable {I:Type} (n:I→ℕ)

noncomputable abbrev Vect i :=
  (a : Direction (n i)) → Spot (side (n i) a) → Spot (moduli (n i) a) → Grain (W (n i))
noncomputable abbrev Vest i :=
  (a : Direction (n i)) → Spot (moduli (n i) a) → Spot (moduli (n i) a) → Grain (W (n i))

noncomputable def ArrayScript (z:(i:I)→Vect n i) (i:I) :=
  List.ofFn fun a:Direction (n i)=>
    List.ofFn fun j : Spot (side (n i) a)=> List.ofFn fun k:Spot (moduli (n i) a)=> Dusk.mark (z i a j k)
noncomputable def RestoreScript (z:(i:I)→Vest n i) (i:I) :=
  List.ofFn fun a:Direction (n i)=>
    List.ofFn fun j : Spot (moduli (n i) a)=> List.ofFn fun k:Spot (moduli (n i) a)=> Dusk.mark (z i a j k)

variable {r:Regime I} (q:Calendar r n)
include q

structure Faculty (n:I→ℕ) where
  widen : (i:I) → Vect n i
  narrow : Bool → (i:I) → Vest n i
  bank : (i:I)→ℕ→Grain (W (n i))

namespace Faculty
variable (v : Faculty n)
structure quality : Prop where
  A i : ∀ a j k,‖meaning (F (n i)) (W (n i)) (v.widen i a j k) - win (D (n i) a) j k‖≤err (n i)
  B i : ∀ (u:Bool) a j k, ‖meaning (F (n i)) (W (n i)) (v.narrow u i a j k) -
    Garden.climate u (mixTable (side (n i) a) (D (n i) a) (nhood (Scale.J (n i))) (Scale.K (n i)) j k)
    (moduli (n i) a)‖ ≤ err (n i)
  C i : ∀ t:Fin (wall (n i)),‖meaning (F (n i)) (W (n i)) (v.bank i t)-
    Axon.R (ell (n i)) (t.val:ℕ)‖≤err (n i)
structure release (r: Regime I) : Prop where
  A : r.Has (ArrayScript n v.widen)
  B u : r.Has (RestoreScript n (v.narrow u))
  C : r.Has (fun i=>telex (F (n i)) (ell (n i)) (v.bank i))
-- possible short width local telex: use same bank request but generate queries poly, usable globally

end Faculty
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Pad
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.erased
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Finset IntegerMultiplication.Fourier Cap
variable {s t:ℕ}
-- any pi dimension
variable {d:ℕ} {n m : Bounds d}
theorem patched (e:n≤ m) : Function.Injective (patch e) :=
  fun _a _b q=> funext fun i=> glue_inj (e i) (congrFun q i)

theorem valid_ (e:n≤ m) (x:Vector_ n): Valid n (patch e x) := fun _=> validGlue ..

noncomputable instance dValid {n:Bounds d} (x:Vector_ m):Decidable (Valid n x):=
  Fintype.decidableForallFintype
noncomputable def shell {A:Type*} [Zero A] (f:Vector_ n→A) (x:Vector_ m): A :=
  if h:Valid n x then f (recover n x h) else 0
theorem barter {A:Type*} [Zero A] (e:n≤ m) (f:Vector_ n→A) (x:Vector_ n):
    shell f (patch e x)=f x := by unfold shell; split; rfl; next h=> exact (h (valid_ e x)).elim
theorem barren {A:Type*} [Zero A] (h_:n≤ m) (f:Vector_ n→A) {x:Vector_ m} (h : x∉ (Set.range (patch (show n≤ m from h_)))) :
    shell f x=0 := by unfold shell; split <;> first|rfl|exact (h ⟨_,box _ _ (by assumption)⟩).elim

theorem cast_v (e:n≤ m) (k:Square n) {z:Vector_ m} (h:z∉Set.range (patch e))(y:Vector_ m):
    ∏ i,cast_ k i (z i) (y i)=0 ∧ ∏ i,cast_ k i (y i) (z i)=0 := by
  have U : ¬Valid n z := fun a=> h ⟨_,box e z a⟩
  obtain ⟨i,v⟩:= not_forall.mp U
  constructor
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact dite_eq_right v
  · apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold cast_ hair; split
    next h =>rfl
    rfl

theorem sumImage {A B:Type*} [Fintype A] [Fintype B] [DecidableEq B] {O:Type*} [AddCommMonoid O] (f:A→B)
    (h:Function.Injective f) (x:B→O) (p:∀ b∉Set.range f,x b=0):
    ∑ b,x b=∑ a,x (f a) := by
  rw [← Finset.sum_subset (subset_univ (Finset.image f univ)) (by intro b _ h; apply p; simpa using h)]
  exact sum_image (fun _ _ _ _=> fun e=> h e)
theorem extension (e:n≤ m) (k:Square n) (x:Along n) :
    strand m (cast_ k) (shell x) = shell (strand n k x) := by
  classical
  funext i
  by_cases h:i∈Set.range (patch e)
  · obtain ⟨z,rfl⟩:=h
    rw [barter]
    unfold strand
    rw [sumImage (patch e) (patched e) _ (by
      intro y v; rw [barren e _ v,mul_zero])]
    simp_rw [cast_eq,barter e]
  unfold strand; rw [barren e _ h]
  apply Finset.sum_eq_zero
  intro j _
  rw [(cast_v e k h j).1,zero_mul]

theorem shell_pt (x y:Along n):
    (fun i:Vector_ m=>shell x i*shell y i)=shell (fun i=>x i*y i) := by
  funext i; unfold shell; split; rfl; simp
end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Sample
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Finset Scale Param IntegerMultiplication.Fourier Cap
open scoped BigOperators ComplexConjugate
noncomputable section
-- linear forms in padded layout, one axis
variable {s t:ℕ} [NeZero s] [NeZero t]

variable (e:s≤t)
noncomputable def pk (_k _q : ℕ) (i:Spot s) (a:ℤ):Spot s :=
  wrap s (rep i+a)
noncomputable def growing (D L : ℕ) : Local t :=
  fun i j=> ∑ a∈rad L, if glue e (nextSample i a)=j then win D i (nextSample i a : Spot s) else 0
noncomputable def mounting (s:ℕ)(u:Bool):Local t :=
    kernel (bif u then (s:ℕ) else -(s:ℤ))
noncomputable def closing (D J k : ℕ)(u:Bool):Local t :=
  fun i j=> hair (s:=s) (fun c:Spot s=> ∑ a∈rad (k*J),
    let z:=pk k J c a
    if pick s t e z=j then Garden.climate u (mixTable t D (nhood J) k c z) s else 0) i
noncomputable def ideal (Q:ℕ) (u:Bool): Local t :=
  fun i j=>hair (s:=s) (fun z:Spot s=> hair (s:=s)
    (fun y:Spot s=> kernel (bif u then -(Q:ℤ) else (Q:ℤ)) z y /
      (bif u then (s:ℂ) else 1)) j) i
-- ideal missing e in args unless include e (hair depends s explicitly but def includes s implicit), e unused.

noncomputable def port (D L J k : ℕ) (u:Bool):Local t :=
  after (closing e D J k u) (after (mounting (t:=t) s u) (growing e D L))

omit [NeZero t] in
theorem page_A (D L) (x:Arr t ℂ) (i:Spot t):
    page (growing e D L) x i=sample s t D L (x ∘ glue e) i := by
  unfold page growing sample
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a h=> ?_
  dsimp only [Function.comp_apply]
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true, if_true]

omit [NeZero s] [NeZero t] in
theorem page_M (u:Bool) (x:Arr t ℂ) :
    page (mounting s u) x=dft t (bif u then (s:ℕ) else -(s:ℤ)) x := rfl

omit [NeZero t] in
theorem page_B (D J k) (u:Bool) (x:Arr t ℂ):
    page (closing e D J k u) x=hair (fun c:Spot s=> ∑ a∈rad (k*J),
      let z:= pk k J c a
      Garden.climate u (mixTable t D (nhood J) k c z) s*x (pick s t e z)) (t:=t) := by -- ext?
  funext i
  unfold page closing hair
  by_cases h:i.val< s
  · simp only [dite_eq_left h,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _=>?_
    simp only [sum_ite_eq,mem_univ,ite_true, if_true]
  simp only [dite_eq_right h,zero_mul,sum_const_zero]

-- ideal page
omit [NeZero s] [NeZero t] in
theorem page_I (q) (u:Bool) (f:Arr t ℂ):
    page (ideal (s:=s) q u) f = hair
    (fun i:Spot s=> (dft s (bif u then -(q:ℤ) else (q:ℕ)) (f ∘ glue e) i)/(bif u then (s:ℂ) else 1)) := by
  classical
  funext i
  unfold page ideal
  by_cases h:i.val< s
  · simp only [hair,dite_eq_left h]
    rw [sumImage (glue e) (glue_inj e)]
    · unfold dft; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj=> ?_
      dsimp only [glue,Function.comp_apply]
      rw [dite_eq_left j.isLt]
      unfold kernel; ring
    · intro t hx
      have t₁ : ¬t.val< s := fun p=> hx ⟨⟨t.val,p⟩,rfl⟩
      rw [dite_eq_right t₁,zero_mul]
  simp only [hair,dite_eq_right h,zero_mul,sum_const_zero]

omit [NeZero t] in
theorem patience (D L J k) (hk : 2*(k*J) < s) (x:Arr t ℂ):
    page (port e D L J k false) x= hair (restore e D J k
      (dft t (-(s:ℤ)) (sample s t D L (x ∘ glue e)))) := by
  rw [port,after_page,after_page,page_B,page_M,show page (growing e D L) x= sample s t D L (x ∘ glue e) from funext (page_A e D L x)]
  congr 1
  funext i; rw [restore_short ..]; dsimp only [pk,Garden.climate]; simp only [Bool.cond_false]
  exact hk
theorem conjugate (n:ℕ) (a:ℤ):
    conj (phase n a)=phase n (-a) := by
  unfold phase cis
  rw [← Complex.exp_conj]; simp
  rw [map_ofNat]; congr 1; ring

omit [NeZero t] in
theorem twin (D L J k):
    port e D L J k true= fun i j=>conj (port e D L J k false i j)/(s:ℂ) := by
  have A i j: conj (growing e D L i j)=growing e D L i j := by
    unfold growing
    simp only [map_sum]
    apply sum_congr rfl; intro _ _; split <;> simp [win,Complex.conj_ofReal]
  have M (i j:Spot t) : mounting s true i j=conj (mounting s false i j) := by
    unfold mounting kernel; simp only [Bool.cond_true,Bool.cond_false,conjugate,neg_neg,neg_mul]
  have B i j : closing e D J k true i j=conj (closing e D J k false i j)/ (s:ℂ) := by
    unfold closing hair; split
    · dsimp only; rw [map_sum,Finset.sum_div]; apply sum_congr rfl; intros; split
      · simp [Garden.climate]
      simp
    · simp
  funext i j; unfold port after page
  simp only [B,M,map_sum,map_mul,A, Finset.sum_div]
  refine sum_congr rfl fun _ _=> ?_
  ring
omit [NeZero s] [NeZero t] in
theorem brothers (i j:Spot t) (Q:ℕ):
    ideal (s:=s) Q true i j=conj (ideal (s:=s) Q false i j)/(s:ℂ) := by
  unfold ideal hair; split
  · dsimp only; split
    · simp only [Bool.cond_false,div_one,Cap.kernel,conjugate,Bool.cond_true,
        neg_neg,neg_mul]
    simp
  simp

end
end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Global
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Finset Scale Param IntegerMultiplication.Fourier Cap
open scoped ComplexConjugate
noncomputable abbrev modulus (n:ℕ) : Cap.Bounds (lanes n):= fun i=>moduli n i
variable {n:ℕ} (h:Season n)
include h
noncomputable def Mounting (n:ℕ) (u:Bool) : Square (criterion n) :=
  fun i=> Echo.mounting (modulus n i) u
noncomputable def Exact (n:ℕ) (u:Bool) (v:Along (criterion n)): Along (criterion n):=
  strand (criterion n) (fun i=> ideal (s:=modulus n i) (criterion n i) u) v

-- local entry error
omit h in
noncomputable def unit {t:ℕ}(j:Spot t) (i:Spot t):ℂ := if i=j then 1 else 0
omit h in
theorem tests {t} (k : Local t) (j i):
    page k (unit j) i=k i j := by simp [page,unit]

omit h in
theorem consts_n (i:Direction n) (u:Bool) (a b:Spot (criterion n i)):
    ‖ideal (s:=modulus n i) (criterion n i) u a b‖≤1 := by
  unfold ideal hair; split
  · dsimp only; split
    · rw [norm_div]
      have t : ∀ q,∀ v j : Spot (modulus n i), ‖kernel q v j‖=1 := fun q i j=>phase_norm .. -- i shadow
      rw [t]
      have h:1≤ modulus n i:= Nat.pos_of_ne_zero (NeZero.ne _)
      cases u
      · simp
      simp only [Bool.cond_true,Complex.norm_natCast]
      exact div_le_self zero_le_one (by exact_mod_cast h)
    simp
  simp

-- normalized exact form
noncomputable def source (n:ℕ) (u:Bool)(x:Along (modulus n)) :=
  fun z=> sing (modulus n) (fun i=>bif u then -(criterion n i:ℤ) else (criterion n i:ℤ)) x z /
    (bif u then (space (modulus n):ℂ) else 1)

omit h in
theorem strip_line {B : ℝ} (x:Along (modulus n)):
    Bound x B→Bound (shell x (m:=criterion n)) B := by
  classical
  intro t i
  have e : 0≤ B := by
    have p : Nonempty (Vector_ (modulus n)) := ⟨fun _ => 0⟩
    exact (norm_nonneg _).trans (t (Classical.choice p))
  unfold shell; split <;> first | exact t _ | simpa only [norm_zero] using e

end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Stability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Finset Scale Param IntegerMultiplication.Fourier Cap
noncomputable section
-- denominators envelopes
variable {n:ℕ} (h:Season n)
include h

-- normalized gain of ideal full source dft
omit h in
theorem strand_sub (K:Square (criterion n)) (x y:Along (criterion n)):
    strand (criterion n) K (x-y)=strand (criterion n) K x - strand (criterion n) K y := by
  classical
  funext i
  simp only [strand,Pi.sub_apply,mul_sub,sum_sub_distrib]
end
end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Stroke
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.look_s _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Finset Scale IntegerMultiplication.Star Grid Dusk
variable {n:ℕ}

noncomputable abbrev punch {n} (x u:G n):G n :=
  Grid.launch (x, Code.tally (Scale.F n),Dusk.mark u)
-- line column rounding lemma if magnitude ≤ hi800 and table factor ≤hi32.
theorem gentle {x u:G n} {c:ℂ} {B C:ℝ} (u_:1≤B)
    (b:‖look n x‖≤B) (q: ‖c‖≤C) (p:‖look n u-c‖ ≤ err n)
    (v:B ≤ hi n 800) (d:C≤hi n 32) :
    ‖look n (punch x u)-look n x*c‖ ≤ 2*err n*B ∧
    ‖look n (punch x u)‖≤ B*(C+2) := by
  let X:=look n x
  let U:=look n u
  let e:=err n
  have e₀ : 0≤e:=(invp n).le
  let Y:=look n (punch x u)
  have i : ‖U‖≤2*hi n 32 := by
    have h:=norm_add_le (U-c) c
    rw [sub_add_cancel] at h
    change ‖U-c‖≤_ at p
    linarith [hi1 n 32,err1 n]
  have h: ‖X*U‖*2^Scale.F n+2 < (2:ℝ)^W n := by
    apply lt_of_le_of_lt _ (model _)
    gcongr
    rw [norm_mul]
    have T : 0≤ hi n 800 := by linarith [hi1 n 800]
    calc
     _ ≤ hi n 800 * (2*hi n 32) :=
        mul_le_mul (b.trans v) i (norm_nonneg _) T
     _ = 2*(hi n 800*hi n 32) := by ring
     _ = 2*hi n (800+32) := by rw [heightA]
     _ ≤ _ := (overhead ..).trans (hi_mono n (by decide :800+32+1≤1000))
  have g:= Grid.confident (Scale.F n) x u h
  have E : ‖Y-X*U‖≤e :=
    calc
      _ ≤ (2:ℝ)/ 2^Scale.F n:=g
      _ ≤ 3*drop_ (Scale.F n) := by unfold drop_; rw [one_div,inv_pow, ← div_eq_mul_inv]; gcongr;norm_num
      _ ≤ _ := round_n n
  change ‖Y-X*c‖≤_ ∧ ‖Y‖≤_
  have z : ‖Y-X*c‖≤2*err n * B := by
    rw [show Y-X*c=(Y-X*U)+X*(U-c) from by ring]
    calc
     _ ≤ ‖Y-X*U‖+‖X*(U-c)‖ := norm_add_le _ _
     _ ≤ e+B*e := by rw [norm_mul]; exact add_le_add E (mul_le_mul b p (norm_nonneg _) (by linarith))
     _ ≤ _ := by change _ ≤ 2*e*B; nlinarith
  refine ⟨z,?_⟩
  have s:=norm_add_le (Y-X*c) (X*c)
  rw [sub_add_cancel,norm_mul] at s
  change ‖X‖≤B at b
  have g:= mul_le_mul b q (norm_nonneg _) (by linarith : 0≤B)
  nlinarith [mul_le_mul_of_nonneg_right (err1 n) (by linarith:0≤B)]

-- sum reliability via wrapping
theorem joined {I:Type} (s:Finset I) (X:I→G n)
    (h : ‖∑ i∈s, look n (X i)‖*(2:ℝ)^Scale.F n < (2:ℝ)^W n):
    look n (∑ i∈s,X i) = ∑ i∈s,look n (X i) := by
  classical
  let z : I→Cell:=fun i=>aspect (X i)
  let A:=∑ i∈s,z i
  have K: ∑ i∈s,X i=wrapMap (W n) A:= by unfold A z; rw [map_sum]; simp
  have Z : ∑ i∈s,look n (X i)= toC A/(2:ℂ)^Scale.F n := by
    unfold A look z meaning; rw [map_sum,Finset.sum_div]
  rw [Z] at h ⊢
  have p: focus (W n) A := by
    apply Grid.short _ (into _)
    simpa only [norm_div,norm_pow,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,
      div_mul_cancel₀ _ (by positivity : (2:ℝ)^Scale.F n≠0)] using h
  rw [look,K,meaning,Grid.recovers _ p]
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Loop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Scale IntegerMultiplication.Fourier Finset Param

variable {n:ℕ}
-- A local-pass witness covering output, ideal norm, and local compute error plus table assumptions.
noncomputable def flare (n:ℕ) : ℝ:=4*weight n
noncomputable section
variable {I:Type} (s:Finset I)
variable (x w:I→G n) (c:I→ℂ)
variable {B:ℝ} (N:1≤ B) (v:B≤ hi n 800) (p:∀ i∈s,‖look n (x i)‖≤B)
variable (q:∀ i∈s,‖c i‖≤ wash n)
variable (e:∀ i∈s,‖look n (w i)-c i‖ ≤ err n)
variable (H:(s.card:ℝ)≤ wash n)
theorem flare1 (n):1≤flare n := by unfold flare; linarith [weight1 n]
theorem flareBound (n): flare n^ lanes n ≤ hi n 26 := by
  unfold flare; rw [mul_pow]
  have g : (4:ℝ)^lanes n ≤ hi n 2 := by
    unfold hi; rw [show (4:ℝ)=(2:ℝ)^(2:ℕ) by norm_num,← pow_mul]
    have p : lanes n ≤ Scale.P n:= Nat.le_self_pow (by decide) _
    gcongr; norm_num
  calc
    _ ≤ hi n 2 * hi n 24 := by
      apply mul_le_mul g (weightPay _) (pow_nonneg (by linarith [weight1 n]) _) (by linarith [hi1 n 2])
    _ = _ := by rw [Scale.heightA]

include N p v q e H
theorem ember :
    let u:=∑ i∈s, punch (x i) (w i)
    ‖look n u‖ ≤ B*flare n ∧
    ‖look n u-∑ i∈s,c i*look n (x i)‖≤ err n*(B*flare n) := by
  classical
  have g i (v_:i∈s):=gentle N (p i v_) (q i v_) (e i v_) v
    (le_trans (wash_le _) (hi_mono n (by decide :24≤32)))
  let t i:= look n (punch (x i) (w i))
  let z:=∑ i∈s,t i
  have A:=wash1 n; have Q:=weight1 n
  have P : ‖z‖≤ B*flare n := by
    have e₁:= norm_sum_le_of_le s (f:=t) (n:=fun _=>B*(wash n+2)) (fun i h=>(g i h).2)
    simp only [sum_const,nsmul_eq_mul] at e₁
    apply e₁.trans
    unfold flare
    rw [← wash_sq]
    nlinarith [mul_le_mul_of_nonneg_right H
      (show 0≤B*(wash n+2) by positivity),
      mul_le_mul_of_nonneg_left (show wash n+2≤4*wash n by linarith) (show 0≤B*wash n by positivity)]
  have j : ‖z‖ * 2^Scale.F n < (2:ℝ)^Scale.W n := by
    have i : flare n≤ hi n 26 :=
      (le_self_pow₀ (flare1 n) (by have v:=lanes_pos n; omega)).trans (flareBound n)
    have t:=model n
    calc
      _ ≤ (B*flare n)*2^Scale.F n := by gcongr
      _ ≤ (hi n 800*hi n 26)*2^Scale.F n := by gcongr <;> linarith [flare1 n,hi1 n 800]
      _ < _ := by
        rw [heightA]
        have e:=hi_mono n (by decide : 800+26 ≤1000)
        nlinarith [mul_le_mul_of_nonneg_right e (show 0≤(2:ℝ)^Scale.F n by positivity)]
  have C: look n (∑ i∈s,punch (x i) (w i))= z :=
    joined s (fun i=>punch (x i) (w i)) j
  dsimp only; rw [C,show z=∑ i∈s,t i from rfl,← sum_sub_distrib]
  refine ⟨P,?_⟩
  have e0:= invp n
  have E:=norm_sum_le_of_le s (f:=fun i=>t i - c i*look n (x i)) (n:=fun _=>2*err n*B)
    (fun i h=> by rw [mul_comm]; exact (g i h).1)
  simp only [sum_const,nsmul_eq_mul] at E
  apply E.trans
  unfold flare; rw [← wash_sq]
  calc
    _ ≤ wash n*(2*err n*B) := by gcongr
    _ = err n*(B*(2*wash n)) := by ring
    _ ≤ _ := by gcongr <;> nlinarith
end
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Rows
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Finset Scale Param Echo IntegerMultiplication.Fourier Cap
variable {source:Type} (n:source→ℕ) (P:Faculty n) (T:P.quality n)
variable (p:source)
noncomputable abbrev N i := criterion (n p) i
noncomputable abbrev S i:=modulus (n p) i
noncomputable abbrev val_ i:= Spot (N n p i)→G (n p)

-- grid actual A/B passes across one dimensional input. compute.
noncomputable section
variable (H:Season (n p))
include T H
variable (i:Direction (n p))
structure Row {t:ℕ} {n:ℕ} (r: Local t)
    (x: (Spot t→G n)→Spot t→G n) : Prop where
  value B f (P:1≤B) (Q:B≤hi n 800) (t:Bound (look n ∘ f) B) :
    Bound (look n ∘ x f) (B*flare n)
  quality B f (P:1≤B) (Q:B≤hi n 800) (t:Bound (look n ∘ f) B) :
    Gap (look n ∘ x f)
      (page r (look n ∘ f)) (err n*(B*flare n))
  ideal B f (P:0≤B) (t:Bound f B) :
    Bound (page r f) (B*flare n)

omit T H in
theorem ward {α:Type} (s:Finset α) (x w:α→ℂ){B:ℝ}
    (P:(s.card:ℝ) ≤ wash (n p))
    (t:∀ i∈s,‖w i‖≤wash (n p))
    (q:∀ i∈s,‖x i‖≤B)
    (w₀:0≤B):
    ‖∑ i∈s,w i*x i‖≤ B*flare (n p) := by
  have h:= wash1 (n p)
  have v:= norm_sum_le_of_le s (f:= fun i=>w i*x i) (n:=fun _=>wash (n p)*B) (fun i e=> by
    simp only [norm_mul]; exact mul_le_mul (t i e) (q i e) (norm_nonneg _) (by linarith))
  rw [sum_const,nsmul_eq_mul] at v
  unfold flare; rw [← wash_sq]
  nlinarith [mul_le_mul_of_nonneg_right P (show 0≤wash (n p)*B by positivity),
    mul_nonneg w₀ (sq_nonneg (wash (n p)))]

end
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Shade
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Finset Cap IntegerMultiplication.Fourier
variable {d:ℕ} {n:Bounds d}
noncomputable abbrev Grid_ (X:Type) := Vector_ n→X
noncomputable abbrev alter (a:Vector_ n) (i:Fin d) (z:Spot (n i)) :Vector_ n:= Function.update a i z
noncomputable def street {X Y:Type} (i:Fin d) (K: (Spot (n i)→X)→Spot (n i)→Y) (v:Grid_ (n:=n) X):Grid_ (n:=n) Y :=
  fun x=> K (fun z=>v (alter x i z)) (x i)

variable (k:Square n)

theorem catches (i:Fin d) (l:List (Fin d)) (u:i∉l)
    (x y:Vector_ n) (z:Spot (n i)):
    ∏ j,profile k l j (alter x i z j) (y j)=
    let C:ℂ:=∏ j∈(univ.erase i),profile k l j (x j) (y j)
    (if z=y i then 1 else 0) *C := by
  classical
  dsimp only
  rw [← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [alter,Function.update_self,profile,ite_eq_right u]
  congr 1
  apply prod_congr rfl; intro j h
  rw [Function.update_of_ne (mem_erase.mp h).1]
theorem crossing (i:Fin d)(l:List (Fin d)) (u:i∉l) (v:Along n) :
    strand n (profile k (i::l)) v=
      street i (page (k i)) (strand n (profile k l) v) := by
  classical
  funext x
  unfold strand street page
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  simp_rw [catches k i l u]
  rw [Finset.sum_eq_single (y i),ite_eq_left rfl,one_mul]
  · rw [← mul_assoc]
    congr 1
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [profile]
    apply prod_congr rfl; intro a h
    have e := (mem_erase.mp h).1
    simp [profile,e]
  · intro b _ e; simp [e]
  simp

theorem schedule (l: List (Fin d)) (v:Along n)
    (p : l.Nodup) (t:∀i,i∈l) :
    l.foldr (fun i x=> street i (page (k i)) x) v=strand n k v := by
  classical
  suffices h : ∀ l:List (Fin d),l.Nodup→ l.foldr (fun i x=> street i (page (k i)) x) v=strand n (profile k l) v from by
    have e : profile k l=k := by funext; simp [profile,t]
    exact (h l p).trans (by rw [e])
  intro l p
  induction l with
  | nil=> simp
  | cons i l ih=>
    have u:=List.nodup_cons.mp p
    simp only [List.foldr_cons]; rw [ih u.2,crossing ..]; exact u.1
end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Brigade
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.look_s
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Echo Scale IntegerMultiplication.Fourier Finset Param Cap
variable (n:ℕ)
noncomputable abbrev Farm := Echo.Grid_ (n:=criterion n) (G n)
noncomputable abbrev Land := Along (criterion n)
noncomputable abbrev Curve i := Spot (criterion n i)→G n
noncomputable abbrev Plans := (i:Direction n)→ Curve n i→Curve n i

noncomputable def array_ (x:Farm n) : Land n:= look n ∘ x
noncomputable def brisk (p:Plans n) (l:List (Direction n)) (x:Farm n) :=
  l.foldr (fun i x=>Echo.street i (p i) x) x
variable {n}
variable (k:Square (criterion n)) (p:Plans n) (h:∀ i,Row (k i) (p i))
include h
theorem page_gap (i:Direction n) {f g} {B:ℝ} (q:0≤B) (x: Gap f g B) :
    Gap (page (k i) f) (page (k i) g) (B*flare n) := by
  have A:= (h i).ideal B (f-g) q x
  intro a
  unfold page
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact A a

theorem rigging {a:Direction n}
    {x:Farm n} {B:ℝ} (t:1≤B) (v:B≤ hi n 800) (e:Bound (array_ n x) B) :
    Bound (array_ n (Echo.street a (p a) x)) (B*flare n) ∧
    Gap (array_ n (Echo.street a (p a) x))
      (street a (Echo.page (k a)) (array_ n x)) (err n*(B*flare n)) := by
  let f (j:Vector_ (criterion n)) q:= x (alter j a q)
  have g j : Bound (look n ∘ f j) B := fun q=>e _
  exact ⟨fun j=> (h a).value B (f j) t v (g j) (j a),
    fun j=> (h a).quality B (f j) t v (g j) (j a)⟩
theorem occupation {a:Direction n}
    {x y:Land n} {B:ℝ}(v:0≤B) (e:Gap x y B):
    Gap (Echo.street a (page (k a)) x)
      (Echo.street a (page (k a)) y) (B*flare n) :=
  fun j => page_gap k p h a v (fun i=>e (alter j a i)) (j a)

theorem odeon (l:List (Direction n)) (x:Farm n) {B:ℝ}
    (t:1≤B) (v:B*(flare n)^l.length ≤ hi n 800)
    (e:Bound (array_ n x) B):
    let f:=l.foldr (fun i z=> Echo.street i (page (k i)) z) (array_ n x)
    let w:=l.foldr (fun i z=> Echo.street i (p i) z) x
    Bound (array_ n w) (B*(flare n)^l.length) ∧
    Gap (array_ n w) f (l.length*err n*(B*(flare n)^l.length)) := by
  have K:= flare1 n
  have B0 : 0≤B:=by linarith -- real
  induction l with
  | nil=> simp [e,Gap.refl]
  | cons i l ih=>
    simp only [List.length_cons,pow_succ, ← mul_assoc] at v
    let R:=B*(flare n)^l.length
    have t0:1 ≤ R := one_le_mul_of_one_le_of_one_le t (one_le_pow₀ K)
    have H : R ≤ hi n 800 := le_trans (le_mul_of_one_le_right (by linarith) K) v
    obtain ⟨a,b⟩:=ih H
    have C:=rigging k p h (a:=i) t0 H a
    have α:(0:ℝ) ≤ l.length*err n* R :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (invp n).le) (by linarith)
    have q:=occupation k p h (a:=i) α b
    simp only [List.foldr_cons,List.length_cons,pow_succ,← mul_assoc]
    refine ⟨C.1,(C.2.trans q).mono ?_⟩
    unfold R
    push_cast; ring_nf; exact le_rfl

theorem assured (x y:Land n) (l:List (Direction n)) {B:ℝ}(v:0≤B)(e:Gap x y B):
    let f (v:Land n):= l.foldr (fun i z=> street i (page (k i)) z) v
    Gap (f x) (f y) (B*(flare n)^l.length) := by
  induction l with
  | nil=>simpa only [List.length_nil,List.foldr_nil,pow_zero,mul_one] using e
  | cons i l ih =>
    have v1 := flare1 n
    have c:0≤ B*flare n^l.length:= by positivity
    simp only [List.foldr_cons,List.length_cons,pow_succ,← mul_assoc]
    exact occupation k p h c ih

end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Pipe
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Echo Scale IntegerMultiplication.Fourier Cap Param
variable {n:ℕ} (spark:Season n)
-- pending FFT source simulation interface, easy algebra bounds
noncomputable section
structure Organ (n:ℕ) where
  rite : Bool→Farm n→Farm n
structure Angled (n) (x:Organ n):Prop where
  norms B u f (v:1≤B)(w:B≤ hi n 700)(t:Bound (array_ n f) B):
    Bound (array_ n (x.rite u f)) (B*hi n 16)
  error B u f (v:1≤B)(w:B≤ hi n 700)(t:Bound (array_ n f) B):
    Gap (array_ n (x.rite u f)) (strand (criterion n) (Echo.Mounting n u) (array_ n f)) (err n*hi n 32*B)

include spark

omit spark
variable {I:Type} (r:I→ℕ) (z:Faculty r) (v:I) (h : Season (r v)) (t:z.quality r)

/-- Shaped local bounds for any fixed complex array operator. Relative uniform. -/
structure Flow {n} (m k l : ℕ) (X : Farm n→Farm n)
    (T:Land n→Land n) : Prop where
  norm_ (B:ℝ) (u:1≤B) (v:B≤hi n m)(x:Farm n)(t:Bound (array_ n x) B):
    Bound (array_ n (X x)) (B*hi n k)
  delta (B:ℝ)(u:1≤B)(v:B≤hi n m)(x:Farm n)(t:Bound (array_ n x) B):
    Gap (array_ n (X x)) (T (array_ n x)) (err n*B*hi n l)
  normal (B:ℝ)(u:0≤B)(x y:Land n)(t:Gap x y B):
    Gap (T x) (T y) (B * hi n k)
-- composition
theorem Flow.chain {p k l a b c:ℕ} {x y:Farm n→Farm n}
    {u v:Land n→ Land n} (T:Flow p k l x u) (Q:Flow a b c y v)
    (P0:ℕ) (h:P0≤p) (H:P0+k ≤ a) :
    Flow P0 (k+b) (l+c+k+b+1) (y ∘ x) (v ∘ u) where
  norm_ B r j f t := by
    let z:= hi n
    have e (b):= hi1 n b
    have I:= T.norm_ B r (j.trans (hi_mono _ h)) f t
    have D:B*hi n k≤hi n a := ((mul_le_mul_of_nonneg_right j (by linarith [e k])).trans (heightA n P0 k).le).trans (hi_mono _ H)
    have G:= Q.norm_ _ (one_le_mul_of_one_le_of_one_le r (e _)) D _ I
    exact G.mono (le_of_eq (by rw [← heightA,mul_assoc]))
  delta B r j f t := by
    let z:= hi n
    have e (b):= hi1 n b
    have I:= T.norm_ B r (j.trans (hi_mono _ h)) f t
    have D:B*hi n k≤hi n a := ((mul_le_mul_of_nonneg_right j (by linarith [e k])).trans (heightA n P0 k).le).trans (hi_mono _ H)
    have G:= Q.delta _ (one_le_mul_of_one_le_of_one_le r (e _)) D _ I
    have E:= T.delta B r (j.trans (hi_mono _ h)) f t
    have e0:= invp n
    have w : 0 ≤ err n * B * hi n l := by have := e l; positivity
    have K:= Q.normal _ w _ _ E
    apply (G.trans K).mono
    rw [show err n*(B* hi n k)*hi n c + err n*B*hi n l*hi n b=err n*B*(hi n k*hi n c+hi n l*hi n b) by ring, heightA,heightA]
    gcongr
    have t1:=hi_mono n (by omega : k+c≤l+c+k+b)
    have t2:=hi_mono n (by omega : l+b≤l+c+k+b)
    exact le_trans (add_le_add t1 t2) (by linarith [overhead (l+c+k+b) n])
  normal B r f g t := by
    have i:=T.normal _ r f g t
    have j : 0≤ B*hi n k := by have := hi1 n k; positivity
    have p:= Q.normal _ j _ _ i
    rw [mul_assoc,heightA] at p; exact p
end
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Color
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Grid Axon Dusk Finset
variable {n k f:ℕ} (q:Fin f→Bits.Word) (b:ℕ→ Cone.G n)
noncomputable abbrev xy (k f:ℕ):=Fin f→Spot (2^k)
noncomputable section
noncomputable def color (x:xy k f→ Cone.G n) : xy k f→ Cone.G n :=
  Grid.azimuth (Scale.F n) q b (x ∘ pixel) ∘ pixel.symm
noncomputable abbrev trueC:=Axon.mDFT (I:=Fin f) (k:=k) (Grid.Qu q)

theorem rayPay (t:(f+2)*k≤P n):
    raygain k f ≤ hi n 1 := by
  unfold raygain amps hi
  rw [show (4:ℝ)*2^f=2^(f+2) by rw [pow_add]; ring,← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)
theorem ribs (t:k≤P n):
    (k:ℝ) ≤ hi n 1 := by
  have t0:k < 2^P n := Nat.lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) t)
  unfold hi; rw [one_mul]; exact_mod_cast t0.le

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Group
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset Cone Grid Axon
noncomputable section
variable {n k f:ℕ}
variable (h:Season n)
noncomputable abbrev sightA : Tri n ≃ xy (ell n) (Focn n) × (sucV n × dayV n) := prism h
noncomputable abbrev unscrew (y: Spot (2^k)) : xy k 1:=fun _=>y
noncomputable def lonely : Spot (2^k)≃xy k 1 where
  toFun:= unscrew
  invFun x:=x 0
  left_inv _:=rfl
  right_inv x := by
    funext i
    change x 0=x i
    exact congrArg x (Subsingleton.elim _ _)
noncomputable def rayB : Jade n≃ xy (reach n) 1 × (primeV n × dayV n) where
  toFun x := (lonely x.2.1,x.1,x.2.2)
  invFun y:= (y.2.1,lonely.symm y.1,y.2.2)
  left_inv x:=by
    rcases x with ⟨a,b,c⟩
    change Spot (2^reach n) at b
    simp [Equiv.symm_apply_apply]
  right_inv y:=by simp
noncomputable def rayC : Jade n≃ xy (ell n) 1 × (primeV n × sucV n) where
  toFun x:=(lonely x.2.2,x.1,x.2.1)
  invFun y:= (y.2.1,y.2.2,lonely.symm y.1)
  left_inv x:=by
    rcases x with ⟨a,b,c⟩
    change Spot (2^ell n) at c
    simp [Equiv.symm_apply_apply]
  right_inv y:=by simp
noncomputable abbrev sightB := (prism h).trans (rayB (n:=n))
noncomputable abbrev sightC := (prism h).trans (rayC (n:=n))

-- true shore q arrays; proof costs
noncomputable abbrev wordN (k : ℕ)(i:Direction n) := Bits.short k (modulus n i)
noncomputable abbrev wordA (n): Scouts n→Bits.Word := fun i=>wordN (ell n) (rook i)
noncomputable abbrev wordB (_: Fin 1) := wordN (reach n) (near h)
noncomputable abbrev wordC (_: Fin 1) := wordN (ell n) (rear h)
include h
theorem pricedN {k}(i:Direction n) (v:criterion n i=2^k):
    Bits.value (wordN k i)=modulus n i := by
  rw [Bits.value_short]
  apply Nat.mod_eq_of_lt
  rw [← v]
  exact (h.margin i i.isLt).strict (Nat.pos_of_ne_zero (NeZero.ne _)) (lanes_pos _)

-- bank adaptation same phase
noncomputable abbrev shortBank (b:ℕ→ Cone.G n)(i:ℕ) := b (2^slack n*i)

noncomputable abbrev Ho (b:ℕ→ Cone.G n) :=
  orbit (sightA h) (color (wordA n) b)
noncomputable abbrev Hs (b:ℕ→ Cone.G n) :=
  orbit (sightB h) (color (wordB h) (shortBank b))
noncomputable abbrev Hl (b:ℕ→ Cone.G n) :=
  orbit (sightC h) (color (wordC h) b)
noncomputable abbrev Fo : Land n→Land n:=orbit (sightA h) (trueC (wordA n))
noncomputable abbrev Fs : Land n→Land n:=orbit (sightB h) (trueC (wordB h))
noncomputable abbrev Fl : Land n→Land n:=orbit (sightC h) (trueC (wordC h))

noncomputable abbrev umi (b:ℕ→ Cone.G n) := Hl h b ∘ Hs h b ∘ Ho h b
noncomputable abbrev glen := Fl h ∘ Fs h ∘ Fo h
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Strand
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset Cone Grid Axon
noncomputable section
variable {n:ℕ} (h:Season n)
variable (x:primeV n) (y:sucV n) (z:dayV n) (a:Land n)
noncomputable abbrev Kx (v u:primeV n):ℂ:=∏ i:Scouts n,kernel (-(modulus n (rook i):ℤ)) (v i) (u i)
noncomputable abbrev Ky (v u:sucV n):ℂ:=kernel (-(modulus n (near h):ℤ)) v u

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Minor
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Finset Cone Grid Axon Dusk
open scoped ComplexConjugate
noncomputable section
variable {n:ℕ} (i:Bool)
noncomputable def skirt (x:Farm n):Farm n:=clime i ∘ x
noncomputable def blush (x:Land n):Land n:=wist i ∘ x
variable (h: Season n) (b:ℕ→ G n)
noncomputable def opera : Organ n:= ⟨fun i=>skirt i ∘ umi h b ∘ skirt i⟩

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Diagram
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Strip Dims Adic Loom Phase Hook Axon Dusk Cone Grid
open Earth Code
variable (k:ℕ)
noncomputable section

-- align amongst logical positions
set_option maxHeartbeats 45000
variable (n:ℕ)
variable {n} (h:Season n)
-- batch gives equality
include h

-- serialization grouped and flat
noncomputable abbrev coda (n:ℕ)(a:Farm n):= Dusk.mark ∘ a
noncomputable abbrev throat (h:Season n)(f:Tri n→ Tree):Tree :=
  stripe (Floorplan n) fun v=> stripe (Peace n) fun z=>f (uX h v.1 v.2 z)
noncomputable abbrev singlet (h: Season n) (x:Farm n) :=
  throat h (send ∘ coda n x)
noncomputable abbrev flat (h:Season n) (x:Farm n):Tree:=
  stripe (walk h) (send ∘ coda n x)

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Larch_Split
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Larch
open Param Scale Halo Strip Dims Loom Phase Echo Cap IntegerMultiplication.Fourier
variable {n:ℕ}
noncomputable abbrev S (a:Direction n):= criterion n a
noncomputable abbrev nom (a: Direction n):=Series.natural (S a)
structure Vista (h:Season n) (a:Direction n) where
  p:Tape
  q:Tape
  cam : Slot (Halo.walk h) p (nom a) q
  sees (x:Tri n):cam.read x=x a
  gives (x:Tri n)(t:Fin (S a)):cam.alter x t=Echo.alter x a t
  span_ : Dims.room p=(if a.val=Focn n+1 then (wall n)^(Focn n)*(Param.room n) else (wall n)^a.val)

variable {A B:ℕ}{X:Type} {d:Series X}{P Q:Tape}
-- exact field toggle equal widths, casts preserving read
noncomputable def rail(h:A=B)(z:Slot d P (Series.natural A) Q): Slot d P (Series.natural B) Q :=
  h ▸ z
theorem lookrail(h:A=B)(z:Slot d P (Series.natural A) Q)(x):
    (rail h z).read x= (finCongr h) (z.read x):= by subst h; rfl
theorem feel(h:A=B)(z:Slot d P (Series.natural A) Q)(x)(y:Fin B):
    (rail h z).alter x y=z.alter x (Fin.cast h.symm y):= by subst B; rfl

noncomputable def t_s(k:ℕ):Seal (Series.natural k) [k]:=
  ((Adopt.skip (Series.natural k)).back).thenDo (Adopt.turn ((Series.natural k).cart (layout [])) (Dims.hinge k []))
theorem sizeR (d:Tape) (k :ℕ):Dims.room (Loom.Rack d k)=Dims.room d^k:=by
  induction k with
  | zero=>rfl
  | succ k ih=>change Dims.room (_++_)=_; rw [room_cat,ih,pow_succ']

variable (h:Season n)
variable (i:Scouts n)(x:primeV n)(y:sucV n)(z:dayV n)
theorem fst_j (t:Fin (S (rook i))):
    uX h (Function.update x i (Fin.cast (rook_f i) t)) y z = Echo.alter (uX h x y z) (rook i) t := by
  apply funext
  intro j
  apply Fin.ext
  refine Halo.cases_ h (fun j=> (uX h (Function.update x i (Fin.cast _ t)) y z j).val=(Echo.alter _ (rook i) t j).val) ?_ ?_ ?_ j
  · intro a
    by_cases v:a=i
    · subst a
      rw [Echo.alter,Function.update_self]
      change numeral h _ (rook i)= _
      rw [numeralP]; dsimp only
      simp
    have U: rook a ≠ rook i := by
      intro g; apply v; apply Fin.ext; exact congrArg (@Fin.val (lanes n)) g
    unfold Echo.alter
    rw [Function.update_of_ne U]
    change numeral h _ (rook a)=numeral h _ (rook a)
    simp [Function.update_of_ne v]
  · rw [Echo.alter,Function.update_of_ne]
    · simp
    intro g
    have q := congrArg Fin.val g
    change Focn n=i.val at q
    have t:=i.isLt
    omega
  rw [Echo.alter,Function.update_of_ne]
  · simp
  intro g; have q:=congrArg Fin.val g; change Focn n+1=i.val at q
  have t:=i.isLt; omega
noncomputable abbrev e0 (i:Scouts n) := Loom.pick (Series.natural (wall n)) [wall n] (t_s _) i -- unknown Psys0 use Series.natural
noncomputable def pCam(i: Scouts n):
    Slot (Halo.walk h)
      (Loom.Rack [wall n] (e0 i).before) (Series.natural (wall n))
      ((Loom.Rack [wall n] (e0 i).after++ [Param.room n])++[wall n]) :=
  (((e0 i).shape.exit (t_s _) |>.exit (t_s _))).arrive (cult h)
theorem read_a (v:Tri n):
    (pCam h i).read v=Fin.cast (rook_f i) (v (rook i)):= by
  obtain ⟨⟨⟨x,y⟩,z⟩,rfl⟩:= (culture h).surjective v
  rw [pCam,Slot.pull]
  simp only [show (cult h).cast ((culture h) ((x,y),z))=((x,y),z) from cult_r ..,Slot.exit_read,Single.who]
  exact Fin.ext (numeralP h (x,y,z) i).symm
theorem alter_a (v:Tri n) (u:Fin (wall n)):
    (pCam h i).alter v u=Echo.alter v (rook i) (Fin.cast (rook_f i).symm u) := by
  obtain ⟨⟨⟨x,y⟩,z⟩,rfl⟩:= (culture h).surjective v
  let y0:Fin (S (rook i)):= Fin.cast (rook_f i).symm u
  have o : Fin.cast (rook_f i) y0=u:=rfl -- proof irrelevance/subtype
  apply (cult h).cast.injective
  rw [show culture h ((x,y),z)= uX h x y z from rfl,← fst_j, pCam,Slot.endorse]
  simp only [cult_r, Slot.exit_alter, Single.put]
  rfl

noncomputable def front: Vista h (rook i) where
  p:= Rack [wall n] (e0 i).before
  q:= ((Rack [wall n] (e0 i).after++ [Param.room n])++[wall n])
  cam:=rail (rook_f i).symm (pCam h i)
  sees x:=by rw [lookrail,read_a]; rfl
  gives x t:=by rw [feel,alter_a];rfl
  span_:=by rw [sizeR,(e0 i).pos]; rw [ite_eq_right]
            · simp [Dims.room];rfl -- maybe simp
            change i.val≠ Focn n+1; have t:=i.isLt; omega
end Larch

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Braid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Cap Echo Strip Loom Earth Halo Adic Packed Net Net.Walsh
variable (f k r:ℕ)
noncomputable section
noncomputable def orderMW: Equiv.Perm (Fin (Mbit f k r)):=
  (Aspot ..).symm.trans (Bspot ..)

variable {f k r}
noncomputable abbrev rowBit {k} (x : Fin (2^k)):Fin k→ B:= layBit k (((noir k).back).cast x)
noncomputable abbrev tip (x:Mid f k r)(p:Fiber f k r):B:=
  p.elim (rowBit x.1) (fun i=>rowBit (x.2 i.1) i.2)
theorem cast_ {t y : ℕ} (h : t=y) (x : Block 2 t) (i : Fin t) :
    layBit y ((castN _ _ _ h).cast x) ((finCongr h) i)=layBit _ x i := by
  subst y; rfl
end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Dye
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Staff
variable (f k r:ℕ)

theorem d1 (p: Fiber f k r):
    go f k r (Aspot f k r p).val=(Bspot f k r p).val:= by
  cases p with
  | inl p=>
    change go _ _ _ p.val=f*k+p.val
    simp [go,p.isLt]
  | inr p=>
    obtain ⟨i,j⟩:=p
    change go f k r (r+(j.val+k*i.rev.val))=j.val+k*i.val
    unfold go
    rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
    rw [(divv (b:=i.rev.val) j.isLt).1,(divv (b:=i.rev.val) j.isLt).2]
    rw [show f-1-i.rev.val=i.val by change f-1-(f-(i.val+1))=i.val; have := i.isLt; omega];ring
theorem d2 (p:Fiber f k r):
    undo_ f k r (Bspot f k r p).val=(Aspot f k r p).val := by
  cases p with
  | inl p=>
    change undo_ _ _ _ (f*k+p.val)=p.val
    simp [undo_]
  | inr p=>
    obtain ⟨i,j⟩:=p
    change undo_ f k r (j.val+k*i.val)=r+(j.val+k*i.rev.val)
    unfold undo_
    have h:=i.isLt; have R:=j.isLt
    have L : j.val+k*i.val<f*k:=by nlinarith [Nat.mul_le_mul_left k (show i.val+1≤ f from h)]
    rw [ite_eq_left L,(divv (b:=i.val) R).1,(divv (b:=i.val) R).2]
    rw [show f-1-i.val=i.rev.val by change _ = f-(i.val+1); omega];ring
theorem followGo (p:Fin (Mbit f k r)):
    go f k r p.val=(orderMW f k r p).val := by
  obtain ⟨j,rfl⟩:=(Aspot f k r).surjective p
  unfold orderMW
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact d1 ..
theorem followUndo (p:Fin (Mbit f k r)):
    undo_ f k r p.val=((orderMW f k r).symm p).val := by
  obtain ⟨j,rfl⟩:=(Bspot f k r).surjective p
  unfold orderMW
  rw [Equiv.symm_trans_apply,Equiv.symm_apply_apply]
  exact d2 ..

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Rank
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Bits.finCodec _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Strip Code
open Code.Task
variable {I X Y : Type} {w : I→ℝ} {z : I→Tree}
variable {S T U V : I→Type}
-- structures with unit budget arbitrary
noncomputable def Roll {A:I→Type} (w:I→ℝ) (z:I→Tree) (s:(i:I)→Series (A i)) :=
  Carries w z (fun i=> send (tally (s i).count))
namespace Roll
variable (s:(i:I)→Series (S i))
theorem rate (r : Roll w z s) : ∃ D:ℕ,∀ i,(s i).count ≤ (D:ℝ)*w i := by
  obtain ⟨D,t⟩ := r.out
  refine ⟨D,fun i=> ?_⟩
  specialize t i
  change (size (tally _):ℝ) ≤ _ at t
  rw [size_tally,tally_length] at t; push_cast at t
  linarith [Nat.cast_nonneg (α:=ℝ) ((s i).count)]
end Roll
-- sufficient cheap area
-- static size fixed nonempty
structure Rim (w : I→ℝ) (z:I→Tree) (s:(i:I)→Series (S i)) : Prop where
  pay : Roll w z s
  li (i):1≤(s i).count

namespace Rim
variable (s : (i:I)→Series (S i)) (t:(i:I)→Series (T i))
theorem mulR (a : Rim w z s) (b : Rim w z t)
    (h : ∃ D : ℕ,∀ i, (s i).count*(t i).count ≤ (D:ℝ)*w i) :
    Rim w z (fun i=>(s i).cart (t i)) := by
  have d : ∃ D:ℕ,∀ i,((s i).count+1:ℝ)*((t i).count+1)≤(D:ℝ)*w i := by
    obtain ⟨D,h⟩ := h; refine ⟨4*D,fun i=>?_⟩
    push_cast; specialize h i
    have y : (1:ℝ)≤(s i).count := by exact_mod_cast a.li i
    have x : (1:ℝ)≤(t i).count := by exact_mod_cast b.li i
    calc
     _ ≤ ((s i).count:ℝ)*2*((t i).count*2) := by gcongr <;> linarith
     _ ≤ _ := by linarith
  refine ⟨?_,fun i=> ?_⟩
  · have c := row_data s t (a.pay.twice b.pay) d
    have q := c.chain (Carries.func (y:=fun i=>List.replicate (s i).count (tally (t i).count)) c.budget c.out List.flatten Easy.flatten)
    simpa only [Function.comp_def,Rim,Roll,Dims.tallies, Series.count_cart] using q
  rw [Series.count_cart]
  exact Nat.mul_pos (a.li i) (b.li i)
end Rim
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Exchange
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Strip Code Code.Task
variable {I X Y : Type} {w : I→ℝ} {z : I→Tree}
variable {S T U V : I→Type}
variable (p : (i:I)→Series (S i)) (g:(i:I)→Series (T i))
    (b : (i:I)→Series (U i))
-- shorthand
noncomputable abbrev fusion {A B : I→Type} (x : (i:I)→Series (A i)) (v : (i:I)→Series (B i)) (i:I) := (x i).cart (v i)
infixr:66 " @@ " => fusion
theorem rimProd {A B:I→Type} {p : (i:I)→Series (A i)} {g : (i:I)→Series (B i)}
    (s : Rim w z p) (t : Rim w z g)
    (n : ∃ D:ℕ,∀ i,(fusion p g i).count ≤ (D:ℝ)*w i) :
    Rim w z (fusion p g) := Rim.mulR p g s t (by simpa only [fusion,Series.count_cart,Nat.cast_mul] using n)

-- transpose X across two under any rest
variable (x:Series X) (qx : 1≤x.count)
noncomputable abbrev sr (_i:I) := x
omit qx
variable (s : Rim w z p) (t : Rim w z g) (u : Rim w z b)
    (fit : ∃ D:ℕ,∀ i,((p @@ g @@ b) i).count ≤ (D:ℝ)*w i)
-- adjust syntax pipe
include qx s t u fit
omit qx s t in
theorem boundS :
    ∃ D:ℕ,∀ i,((p @@ g) i).count ≤ (D:ℝ)*w i := by
  obtain ⟨D,e⟩ := fit
  refine ⟨D,fun i=> le_trans ?_ (e i)⟩
  have f := u.li i
  simp only [fusion,Series.count_cart,Nat.cast_mul]
  gcongr
  exact_mod_cast Nat.le_mul_of_pos_right _ f

end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Wisp
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Loom.instCodecBead _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Fix.Schedule.cons _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Loom.nook _root_.OAI.Computability.IntegerMultiplication.Loom.strands _root_.OAI.Computability.IntegerMultiplication.Packed.altercap _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Packed.readcap _root_.OAI.Computability.IntegerMultiplication.Packed.weave_step _root_.OAI.Computability.IntegerMultiplication.Packed.wind _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Spindle.nonce _root_.OAI.Computability.IntegerMultiplication.Spindle.plus _root_.OAI.Computability.IntegerMultiplication.Spindle.plus_acres _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Strip Dims Loom Code
variable {I X : Type} (r : Regime I) (N:I→ℕ)
noncomputable abbrev seat (k:ℕ) := mass r single N k
noncomputable abbrev Deck (p q : I→Tree) := Rip r single N p q
noncomputable abbrev Live (p : I→Tree) := Deck r N p p
noncomputable abbrev Baggage {A:I→Type} (z:I→Tree) (s:(i:I)→Series (A i)) :=
  Deck r N z (fun i => send (tally (s i).count))
theorem little (k:ℕ) (i:I) : (N i:ℝ)+1 ≤ seat r N k i := by
  unfold seat mass single
  push_cast
  simpa using one_le_pow₀  (show 1 ≤ (r.scale i:ℝ)+1 by simp) (n:=k)
-- variable implicit r
variable {r N} {z:I→Tree}
theorem bags {s : I→Tape} (p : Told r s)
    (h : Deck r N z r.header) (k : ∀ i, Dims.room (s i) ≤ N i) :
    Baggage r N z (fun i=>layout (s i)) := by
  simp only [Baggage,Dims.space]
  apply h.chain (Rip.relay (r:=r) (n:=single) (l:=N) (fun _=> Nat.le_refl _) _
    (Rip.header (fun _=>Nat.le_refl _) p.shape) (Dims.unary.on (fun i:I => ⟨s i,p.solid i⟩)) ?_)
  refine ⟨0,1,fun i=> ?_⟩
  simp only [mass,single] -- goal u i val subtype
  push_cast
  simpa using k i

theorem surveyed {A : I → Type} (s:(i:I)→Series (A i)) (x:(i:I)→A i→Tree)
    (K:ℕ) (l : I→ℕ) (e : ∀ i,(s i).count*(l i+1)≤N i)
    (h : ∀ i a,(x i a).count≤K*(l i+1)) :
    Live r N (stackRun s x) := by
  refine ⟨0,Carries.idles (unit_mass (fun (_:I)=> Nat.le_refl 1) _)
    ⟨K+1,fun i=>?_⟩⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (little r N _ _) (by positivity : (0:ℝ) ≤ ↑(K+1 : ℕ)))
  have b (i) := stripe_size (s i) (x i) _ (h i)
  specialize e i
  exact_mod_cast (show (stripe (s i) _).count ≤ (K+1)*(N i+1) from (b i).trans (by nlinarith [Nat.le_mul_of_pos_right ((s i).count) (Nat.succ_pos (l i))]))

end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Edge
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Code.Iter.lined _root_.OAI.Computability.IntegerMultiplication.Code.Iter.sizeup _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Net Net.Walsh Earth Loom
noncomputable section
variable {k : ℕ}
noncomputable abbrev shell (i j : Fin k) := Byte i.val × Fin 2 × Byte (stride i j) × Fin 2 × Byte (k-j.val-1)
noncomputable abbrev two := Series.natural 2
noncomputable abbrev flush (i j : Fin k) := (line 2 i.val).cart (two.cart ((line 2 (stride i j)).cart (two.cart (line 2 (k-j.val-1)))))
variable (i j m:Fin k)
noncomputable def innerS (h:i<j) :
    Adopt (flush i j) (line 2 k) :=
  let D0 := ((chip 2).split (Adopt.same _)).thenDo (tile 2 1 (k-j.val-1))
  let D1 := ((Adopt.same (line 2 (stride i j))).split D0).thenDo (tile 2 _ _)
  let D2 := ((chip 2).split D1).thenDo (tile 2 _ _)
  let D3 := ((Adopt.same (line 2 i.val)).split D2).thenDo (tile 2 _ _)
  D3.thenDo (Packed.castN 2 _ _ (by unfold stride; have : i.val<j.val:=h; have := j.isLt; omega))
noncomputable def close_ (x : shell i j) : shell i j:=
  (x.1,x.2.2.2.1,x.2.2.1,x.2.1,x.2.2.2.2)
noncomputable def choke (x:Byte k) := (layBit k).symm ((layBit k x) ∘ (Equiv.swap i j))

variable {I : Type} {r : Regime I} {N: I→ℕ} {z : I→Tree}
variable (L:I→ℕ) (u v : (i:I)→Fin (L i)) (guard : ∀i,u i<v i)
variable (n : ∀ i,2^L i ≤ N i)
variable (h : Deck r N z r.header)
variable (h₀ : r.Has (fun i=> tally (u i).val)) (h₁ : r.Has (fun i=> tally (v i).val))
variable (h₂ : r.Has (tally ∘ L))
theorem less (i j) :
    minus (tally i,tally j)=tally (i-j) := by simp [minus,cutLists,tally]

end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Flight
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Net Net.Walsh Earth Loom
noncomputable section
variable {I : Type} {r : Regime I}
variable (k w n : I→ℕ)
noncomputable abbrev Card := Tally × Tally
noncomputable def screen {i j : ℕ} (p : Fin i→Sig j) : List Card :=
  List.ofFn (fun k=> (tally (p k).1.val,tally (p k).2.val))

variable (p : (i:I)→Plane k n i)
variable (Hp : r.Has fun i=> screen (p i))
variable (Hk : r.Has (tally ∘ k)) (Hn : r.Has (tally ∘ n))
variable (gain : ∀ i x,(p i x).1 < (p i x).2)
-- record budget K bound length cert
variable (K:ℕ)
structure Wrapped (i:I) where
  x : Byte (k i)→ Code.Tree
  ok : ∀ a,(x a).count≤K*(w i+1)
noncomputable abbrev ship (i:I) (x : Wrapped k w K i) := stripe (line 2 (k i)) x.x
noncomputable def gangway (i:I) (x:Fin (n i)) (z:Wrapped k w K i) : Wrapped k w K i :=
  ⟨z.x ∘ choke (p i x).1 (p i x).2,fun _j=> z.ok _⟩
noncomputable abbrev rolls (i:I) := 2^k i*(w i+1)

include p Hp Hn Hk gain

-- perm visited = compose all generators in schedule ascending order as action on bits
noncomputable def low {n L} (p:Fin n→ Sig L) :
    (x:ℕ)→ x≤n → Equiv.Perm (Fin L)
| 0,_=>Equiv.refl _
| s+1,h=>
  let a := p ⟨s,h⟩
  (Equiv.swap a.1 a.2).trans (low p s (by omega))

-- order: image perm after (s+1) schedule: accum where applying bit u swap s then s-1. x composed choke s ∘ choke s-1. vector evaluation precomp swap(s-1) ∘ swap(s) i.e. high applied to indices -> our low=s.trans lower. yes

omit p Hp Hk Hn gain
theorem lever_trans {k} (u v:Equiv.Perm (Fin k)) (x:Byte k) :
    lever u (lever v x)=lever (u.trans v) x := by
  unfold lever
  rw [Equiv.apply_symm_apply]
  rfl
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Mirror
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.chi _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.retain _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.rho _root_.OAI.Computability.IntegerMultiplication.Curtain.Pin.spill _root_.OAI.Computability.IntegerMultiplication.Earth.combos_all _root_.OAI.Computability.IntegerMultiplication.Earth.combos_nil _root_.OAI.Computability.IntegerMultiplication.Earth.contract _root_.OAI.Computability.IntegerMultiplication.Earth.lightning _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Net Net.Walsh Earth Loom
noncomputable section
variable {I : Type} {r : Regime I}
variable (k w n : I→ℕ)
variable (p : (i:I)→Plane k n i)
variable (Hp : r.Has fun i=> screen (p i))
variable (Hk : r.Has (tally ∘ k)) (Hn : r.Has (tally ∘ n))
variable (gain : ∀ i x,(p i x).1 < (p i x).2)
variable (K:ℕ)
noncomputable abbrev voyage (i:I) : Equiv.Perm (Fin (k i)) := low (p i) (n i) le_rfl
include Hp Hk Hn gain
omit Hp Hk Hn gain

-- exchange nth fields via disjoint layout
section
variable {n k : ℕ} (u v:Fin n→Fin k) (g:Function.Injective u) (f:Function.Injective v) (q:∀ a b,u a≠ v b)
noncomputable abbrev twin (x : Fin n) := ((u x,v x):Sig k)
include g f q
omit g f q in
theorem dump {x : ℕ} (h : x≤ n) (s : Fin k)
    (z : ∀ i:Fin n,i.val< x→ u i≠ s ∧ v i≠ s) :
    low (twin u v) x h s=s := by
  induction x with
  | zero=>rfl
  | succ i ih =>
    change low _ _ _ (Equiv.swap (u ⟨i,h⟩) (v ⟨i,h⟩) s)=_
    have t := z ⟨i,h⟩ (Nat.lt_succ_self _)
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm t.1) (Ne.symm t.2)]
    exact ih _ fun i h=>z _ (h.trans (Nat.lt_succ_self _))

theorem coupled {x:ℕ} (h:x≤ n) :
    ∀ i:Fin n, i.val< x →
    let π := low (twin u v) x h
    π (u i)=v i ∧ π (v i)=u i := by
  induction x with
  | zero => simp
  | succ s ih =>
    intro i j
    let r : Fin n := ⟨s,h⟩
    change low _ _ _ (Equiv.swap (u r) (v r) _) = _ ∧ low _ _ _ (Equiv.swap (u r) (v r) _) = _
    by_cases z : i=r
    · subst i; rw [Equiv.swap_apply_left,Equiv.swap_apply_right]
      refine ⟨dump u v _ _ ?_,dump u v _ _ ?_⟩
      · intro i hi
        refine ⟨q _ _,fun e=>?_⟩
        have := f e
        subst i; exact lt_irrefl s hi
      intro i hi
      refine ⟨fun e=>?_,Ne.symm (q _ _)⟩
      have := g e; subst i; exact lt_irrefl s hi
    have ke : i.val< s := lt_of_le_of_ne (Nat.le_of_lt_succ j) fun h₁=> z (Fin.ext h₁)
    rw [Equiv.swap_apply_of_ne_of_ne (fun h=> z (g h)) (q _ _)]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm (q _ _)) (fun h=>z (f h))]
    exact ih _ i ke

open Iter
section
-- notation block swap high/low with gap. contact with Packed.tile
variable (c L d b : ℕ)
noncomputable abbrev tn := c + L + d + L + b
noncomputable abbrev nearby (i : Fin L) : Fin (tn c L d b) :=
  ⟨c+i.val,by have := i.isLt; dsimp [tn]; omega⟩

omit u v g f q
theorem unit0 : Function.Injective (nearby c L d b) := by
  intro i j e
  apply Fin.ext
  have t := congrArg Fin.val e
  dsimp only [nearby] at t; omega
noncomputable abbrev Land := Byte c × Byte L × Byte d × Byte L × Byte b
noncomputable abbrev lands := (line 2 c).cart ((line 2 L).cart ((line 2 d).cart ((line 2 L).cart (line 2 b))))
noncomputable def bolt_ : Adopt (lands c L d b) (line 2 (tn c L d b)) :=
  let T := tile 2 L b
  let G := ((Adopt.same (line 2 d)).split T).thenDo (tile 2 _ _)
  let H := ((Adopt.same _).split G).thenDo (tile 2 L _)
  (((Adopt.same _).split H).thenDo (tile 2 c _)).thenDo (castN 2 _ _ (by unfold tn; omega))
variable {c L d b}
theorem most0 (x : Land c L d b) :
    most ((bolt_ _ _ _ _).cast x)=
    most x.1 ++ (most x.2.1 ++ (most x.2.2.1 ++ (most x.2.2.2.1 ++ most x.2.2.2.2))) := by
  change most ((castN 2 _ _ _).cast ((tile 2 _ _).cast (_, (tile 2 _ _).cast (_, (tile 2 _ _).cast (_, (tile 2 _ _).cast _)))))= _
  rcases x with ⟨t,u,v,w,c⟩
  simp only [castN_most,tile_most]; rfl
noncomputable abbrev setD (x:Land c L d b) := layBit _ ((bolt_ c L d b).cast x)
theorem set0 (x:Land c L d b) (i:Fin L) :
    setD x (nearby c L d b i)=layBit _ x.2.1 i := by
  change (most ((bolt_ _ _ _ _).cast x))[c+i.val]'_=(most x.2.1)[i.val]'_
  simp only [most0]
  rw [List.getElem_append_right (by simp)]
  simp only [Adic.length,Nat.add_sub_cancel_left,List.getElem_append_left (show i.val < (most x.2.1).length by simp)]

noncomputable abbrev switch_ (x: Land c L d b) : Land c L d b := (x.1,x.2.2.2.1,x.2.2.1,x.2.1,x.2.2.2.2)
theorem set2 (x:Land c L d b)
    (i:Fin (tn c L d b)) (e : i.val< c ∨
      (i.val≥ c+L ∧ i.val< c+L+d) ∨ i.val≥ c+L+d+L) :
    setD x i = setD (switch_ x) i := by
  change (most _)[i.val]'_=(most _)[i.val]'_
  simp only [most0 x,most0 (switch_ x)]
  rcases e with e|⟨h,e⟩|e <;>
    simp (disch := (simp only [Adic.length]; omega)) only [Adic.length,List.getElem_append_left,List.getElem_append_right]
end
end
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Thin_Rift
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Thin
open Code Strip Dims Adic Packed Earth Loom Iter
noncomputable section
variable {I : Type} {r:Regime I}
theorem aug {c L:I→ℕ} (s : r.Has (tally ∘ c))
    (h : r.Has (tally ∘ L)) :
    r.Has fun i=> tally (c i+L i) := by
  simpa only [Function.comp_def,Dims.mergeTally] using (s.pair h).ez Easy.append
variable (c L d b w : I→ℕ) (v : ℕ)
noncomputable abbrev Mn (i:I) := tn (c i) (L i) (d i) (b i)
end
end Thin

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Cord
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Cap Strip Halo Param Scale Loom Earth Adic Packed Thin
variable (f k r:ℕ)
variable {d:ℕ}

variable {n:ℕ}(h:Season n)
include h
omit h
variable {f k r}

-- align Thin switch
noncomputable def splash (f k r): Adopt (laid f k r) (Thin.lands 0 k (Mbit f k r) 0) :=
  let Z:=noir k
  -- want (a,(m,b)) -> (_,(a,(m,(b,_)))).
  let G:Adopt ((braid f k r).cart (Series.natural (2^k))) ((line 2 (Mbit f k r)).cart ((line 2 k).cart Series.one)) :=
    (Aseal f k r).split (Z.back.thenDo (Adopt.skip _).back)
  (Z.back.split G).thenDo (Adopt.omitL _).back
theorem others (x:View f k r):
    (splash f k r).cast (flipV x)=switch_ ((splash f k r).cast x):= rfl
open Dusk

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Rank
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Cap Echo
variable {d:ℕ} (s:Bounds d)

theorem sumFall (x y:Vector_ s)(h:Fall x y):amount s x < amount s y:= by
  induction d with
  | zero=>exact (isEmptyElim (Classical.choose h))
  | succ d ih=>
    obtain ⟨i,h,e⟩:=h
    rw [amount_next,amount_next]
    cases i using Fin.cases with
    | zero=>
      have v:bodyV x=bodyV y:=funext fun i=>e _ (Nat.succ_pos _)
      rw [v]
      exact Nat.add_lt_add_right h _
    | succ i=>
      have H := ih (body s) (bodyV x) (bodyV y) ⟨i,h,fun j p=>e j.succ (Fin.succ_lt_succ_iff.mpr p)⟩
      have t:= (x 0).isLt
      nlinarith [Nat.mul_le_mul_left (s 0) (show amount (body s) (bodyV x)+1≤ amount (body s) (bodyV y) from H)]

variable {s}
open IntegerMultiplication.Fourier
noncomputable instance instDecidableValid {n m: Bounds d} (x:Vector_ m) : Decidable (Valid n x) :=
  inferInstanceAs (Decidable (∀ i,(x i).val < n i))
noncomputable abbrev flag (s t:Bounds d)(x:Vector_ t): Bool := decide (Valid s x)
variable {t:Bounds d}(e:s≤t)
theorem building (a b : Vector_ s)(h:Fall a b) :
    Fall (patch e a) (patch e b) := by
  obtain ⟨i,v,k⟩:= h
  exact ⟨i,v,fun j p => congrArg (glue (e j)) (k j p)⟩

-- filtered enumeration
theorem filter_ (u:Series (Vector_ s))(v:Series (Vector_ t)){A:Vector_ s→Vector_ s→Prop}
    {B:Vector_ t→Vector_ t→Prop}[Std.Antisymm B][Std.Irrefl B]
    (a:Runs u A)(b:Runs v B)(p:∀ x y,A x y→ B (patch e x) (patch e y)):
    v.explore.filter (flag s t)=u.explore.map (patch e) := by
  have h : List.Pairwise B (v.explore.filter (flag s t)):= b.filter _
  have f : List.Pairwise B (u.explore.map (patch e)):= List.pairwise_map.mpr (a.imp (fun t=> p _ _ t))
  apply h.eq_of_mem_iff f
  simp only [List.mem_filter,List.mem_map,flag,decide_eq_true_eq]
  rintro i
  exact ⟨fun h=>⟨Echo.recover s _ h.2,u.complete _,Echo.box e _ h.2⟩, by rintro ⟨i,-,rfl⟩; exact ⟨v.complete _,Echo.valid_ e _⟩⟩

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Gramme
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Loom Cap Dims
variable {d : ℕ}
set_option allowUnsafeReducibility true -- for rewrite transparency
attribute [local reducible] Cap.body Atoll.top Atoll.bot
noncomputable abbrev digitCoat (k:ℕ): Seal (Series.natural k) [k]:=
  ((Adopt.skip (Series.natural k)).back).thenDo (Adopt.turn ((Series.natural k).cart (layout [])) (Dims.hinge k []))
noncomputable def coat : {d:ℕ}→(r:Bounds d)→Seal (top r) (Widths r)
| 0,r=> (Adopt.turn _ (Vacant r)).back
| _d+1,r=>
  (((Adopt.turn _ (Expand r)).back).thenDo ((digitCoat (r 0)).split (coat (body r)))).thenDo
    (Loom.unite [r 0] _)
noncomputable def coatB : {d:ℕ}→(r:Bounds d)→Seal (bot r) (Shallow r)
| 0,r=> coat r
| _d+1,r=>
  (((Adopt.turn _ (Contract r)).back).thenDo ((coatB (body r)).split (digitCoat (r 0)))).thenDo
    (Loom.unite _ [r 0])

variable (s:Bounds d)(i:Fin d)

variable (s2:Bounds (d+1))
theorem update_lead (a:Fin (s2 0))(x:Vector_ (body s2))(v):
    Expand s2 (v,x) = Function.update (Expand s2 (a,x)) 0 v:= by
  funext i; refine Fin.cases (by rw [Function.update_self]; rfl) (fun j=>?_) i
  rw [Function.update_of_ne (Fin.succ_ne_zero _)]
  exact Eq.refl _
theorem update_next (a:Fin (s2 0))(x:Vector_ (body s2))(i:Fin d)(v):
    Expand s2 (a,Function.update x i v)=Function.update (Expand s2 (a,x)) i.succ v:=by
  funext j
  refine Fin.cases ?_ (fun k=>?_) j
  · rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero _))]
    rfl
  change Function.update x i v k=_
  by_cases p:k=i
  · subst k; rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne p,Function.update_of_ne (fun h=>p (Fin.succ_inj.mp h))]
  rfl

noncomputable def leading :
    Shade s2 0 :=
  let L:= ((Slot.sole (Series.natural (s2 0))).exit (coat (body s2)))
  let e:= (Adopt.turn _ (Expand s2)).back
  ⟨[],[]++Widths (body s2), L.arrive e,
    fun x=> rfl,
    fun x v=>by
      obtain ⟨⟨a,t⟩,rfl⟩:= (Expand s2).surjective x
      apply e.cast.injective
      rw [← update_lead]
      rw [Slot.endorse]
      change L.alter ((Expand s2).symm _) _= (Expand s2).symm _
      simp only [Equiv.symm_apply_apply, L, Slot.exit_alter, Slot.sole_exchange],
    by simp [Dims.room],fun _ _ _ _ h=>False.elim (Nat.not_lt_zero _ h)⟩
noncomputable def trailing :
    Shadow s2 0 :=
  let L:= ((Slot.sole (Series.natural (s2 0))).enter (coatB (body s2)))
  let e:= (Adopt.turn _ (Contract s2)).back
  ⟨Shallow (body s2)++[],[], L.arrive e,fun x=>rfl,by simp [Dims.room]⟩

noncomputable def follow (i:Fin d)(b: Shade (body s2) i) :
    Shade s2 i.succ :=
  let L:=b.cam.enter (digitCoat (s2 0))
  let e:Adopt (top s2) _:= (Adopt.turn _ (Expand s2)).back
  ⟨[s2 0]++b.p,b.q,L.arrive e,
    fun x=>by rw [Slot.pull]; change L.read (x 0,bodyV x)=_; simpa only [L,Slot.enter_read] using b.sees (bodyV x),
    fun x v=>by
      obtain ⟨⟨a,t⟩,rfl⟩:= (Expand s2).surjective x
      apply e.cast.injective
      rw [← update_next,Slot.endorse]
      change L.alter ((Expand s2).symm _) _= (Expand s2).symm _
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      simp only [L,Slot.enter_alter,b.gives],
    by rw [room_cat,b.fee];simp [Dims.room],
    fun x y h=>by
      have t : Union [s2 0] b.p ((digitCoat _).cast (x 0),(b.cam.view.cast (bodyV x)).1) =
        Union [s2 0] b.p ((digitCoat _).cast (y 0),(b.cam.view.cast (bodyV y)).1) := h
      have V := (Union [s2 0] b.p).injective t
      intro j
      refine Fin.cases (fun _=>(digitCoat _).cast.injective (congrArg Prod.fst V))
        (fun k h=>b.prior _ _ (congrArg Prod.snd V) _ (Fin.succ_lt_succ_iff.mp h)) j⟩ -- replace
noncomputable def followB (i:Fin d)(b: Shadow (body s2) i) :
    Shadow s2 i.succ :=
  let L:=b.cam.exit (digitCoat (s2 0))
  let e: Adopt (bot s2) _:= (Adopt.turn _ (Contract s2)).back
  ⟨b.p,b.q++[s2 0],L.arrive e,
    fun x=>by
      rw [Slot.pull]
      change L.read (bodyV x,x 0)=_
      simpa [L,Slot.exit_read] using b.sees (bodyV x),
    by rw [room_cat,b.fee];simp [Dims.room,Nat.mul_comm]⟩
noncomputable def window : {d:ℕ}→ (s2:Bounds d)→(i:Fin d)→ Shade s2 i
| 0,_,i=>i.elim0
| _d+1,s2,i=> Fin.cases (leading s2) (fun i=>follow s2 i (window (body s2) i)) i
noncomputable def drawer : {d:ℕ}→ (s2:Bounds d)→(i:Fin d)→ Shadow s2 i
| 0,_,i=>i.elim0
| _d+1,s2,i=> Fin.cases (trailing s2) (fun i=>followB s2 i (drawer (body s2) i)) i

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Shift
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.erased
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Cap Echo Finset
variable {n m:ℕ}
-- natural width m≥n; localized rotate bins.
noncomputable def slide (e:n ≤ m) (a:ℕ)(x:Fin m): Fin m :=
  if h:x.val<n then glue e (⟨(x.val+a)%n,Nat.mod_lt _ (by omega)⟩) else x
theorem slid_lt (e:n ≤ m)(a)(x:Fin m):
    (slide e a x).val<n ↔ x.val<n := by
  unfold slide; split
  next h=> exact iff_of_true (Echo.validGlue ..) h
  rfl
theorem slid_add (e:n ≤ m)(a b:ℕ)(x:Fin m):
    slide e a (slide e b x)=slide e (a+b) x:=by
  by_cases h:x.val<n
  · have g:= (slid_lt e b x).mpr h
    apply Fin.ext
    unfold slide
    simp only [glue,dite_eq_left h] at *
    simp only [dite_eq_left (Nat.mod_lt (x.val+b) (by omega : 0<n))]
    rw [Nat.mod_add_mod]; congr 1; omega
  simp only [slide,dite_eq_right h]

theorem slidD(e:n ≤ m)(a)(x:Fin m): slide e (debt n a+a) x=x:=by
  unfold slide
  split
  next h=>
    have p:=Nat.mod_lt a (y:=n) (by omega : 0<n)
    apply Fin.ext
    change (x.val+(debt n a+a))%n=x.val
    rw [Nat.add_mod]
    have u:(debt n a+a)%n=0:= by
      rw [show debt n a+a=a+debt n a from Nat.add_comm ..,← Nat.mod_add_mod]
      unfold debt
      rw [Nat.add_sub_cancel' (Nat.le_of_lt p),Nat.mod_self]
    rw [u]
    simp [Nat.mod_eq_of_lt h]
  rfl

noncomputable def bank (e:n ≤ m)(a:ℕ): Equiv.Perm (Fin m) where
  toFun := slide e a
  invFun := slide e (debt n a)
  left_inv x:=by rw [slid_add,slidD]
  right_inv x:=by rw [slid_add,add_comm,slidD]

variable {d:ℕ}{r t:Bounds d} (e:r≤t)
-- evaluate from wide positions
noncomputable def leanValue (r:Bounds d) (i:Fin d)(x:Vector_ t):=
  coefficient r i * ∑ j:Fin d,if j < i then (x j).val*base r j else 0
theorem leanV (x:Vector_ r) (i) : leanValue r i (patch e x)=tilt x i:=rfl
theorem constantV (x y:Vector_ t) (i:Fin d)
    (h:∀ j,j < i → x j=y j): leanValue r i x=leanValue r i y := by
  unfold leanValue; congr 1
  apply sum_congr rfl; intro j _; split
  · rw [h j (by assumption)]
  rfl

noncomputable def column (u:Bool)(i:Fin d)(x:Vector_ t): Vector_ t:=
  let v:=bank (e i) (leanValue r i x)
  let a:=x i
  Function.update x i (bif u then v a else v.symm a)
theorem column_getF (i:Fin d)(x:Vector_ t):
    column e true i x i=bank (e i) (leanValue r i x) (x i):=
  Function.update_self ..
theorem column_getB (i:Fin d)(x:Vector_ t):
    column e false i x i=(bank (e i) (leanValue r i x)).symm (x i):=
  Function.update_self ..
theorem column_off(u i)(x:Vector_ t){j:Fin d}(h:j≠i):
    column e u i x j=x j:= Function.update_of_ne h ..
theorem constantW (u i x) :
    leanValue r i (column e u i x)=leanValue r i x:=
  constantV _ _ _ (fun _j h=>column_off e u i x (Fin.ne_of_lt h))
noncomputable def bridgeT (i:Fin d): Equiv.Perm (Vector_ t) where
  toFun:=column e true i
  invFun:=column e false i
  left_inv x:= by
    funext j; by_cases h:j=i
    · subst j; rw [column_getB,column_getF,constantW]; simp
    rw [column_off e _ _ _ h,column_off e _ _ _ h]
  right_inv x:=by
    funext j; by_cases h:j=i
    · subst j; rw [column_getF,column_getB,constantW];simp
    rw [column_off e _ _ _ h,column_off e _ _ _ h]

theorem imageT (h:Nice r)(x:Vector_ r) (l: List (Fin d))
    (S:l.Pairwise (fun i j=>i.val<j.val)): ∀ i,
    l.foldr (fun j v=>column e true j v) (patch e x) i =
      (if i∈l then glue (e i) (turn h x i) else patch e x i) := by
  induction l with
  | nil=>simp
  | cons j l ih=>
    obtain ⟨t,u⟩:=List.pairwise_cons.mp S
    let y:=(List.foldr (fun j v=>column e true j v) (patch e x) l)
    intro i
    change column e true j y i=_
    by_cases p:i=j
    · subst j; rw [column_getF]
      have g : i ∉ l := fun e=>Nat.lt_irrefl _ (t _ e)
      have w:=ih u
      change ∀ i,y i= _ at w
      have W:= constantV (r:=r) y (patch e x) i (by
        intro k v; rw [w k]
        apply ite_eq_right
        exact fun e=>Nat.not_lt_of_ge v.le (t _ e))
      rw [W,leanV,w i,ite_eq_right g,ite_eq_left List.mem_cons_self]
      apply Fin.ext

      change (slide (e i) (tilt x i) (glue (e i) (x i))).val=_
      simp [slide,turn,glue]
    rw [column_off e _ _ _ p] -- replace
    simpa only [List.mem_cons,p,false_or] using ih u i

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Ensemble
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.erased
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Cap Echo Strip
variable {d:ℕ}{s t:Bounds d}(e:s ≤ t)
variable {A B C:Type} (a:B)
noncomputable def present (u:Bool)(i:Fin d): (Vector_ t→A)→ Vector_ t→A:=
  fun x=>x ∘ column e (!u) i
-- unspecified inverses
noncomputable abbrev stage (u:Bool) (i:Fin d): Equiv.Perm (Vector_ t):=
  if u then bridgeT e i else (bridgeT e i).symm -- Bool expected Prop coercion
theorem exhibit (u:Bool)(i)(x:Vector_ t→A): present e u i x = x ∘ (stage e u i).symm := by cases u <;> rfl
noncomputable def longT (u:Bool)(l: List (Fin d)):Equiv.Perm (Vector_ t) :=
  l.foldr (fun i v=> v.trans (stage e u i)) (Equiv.refl _)
theorem vis (l) (x:Vector_ t):
    longT e true l x = l.foldr (fun j v=>column e true j v) x := by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    change stage e true i _=_
    rw [show (l.foldr _ _)=longT e true l from rfl]
    rw [ih];rfl
theorem consignG (p q):
    longT e true (p++q) = (longT e true q).trans (longT e true p) := by
  induction p with
  | nil=>ext x; rfl
  | cons i l h=>
    refine Equiv.ext fun x=>?_
    change bridgeT e i ((longT e true (l++q)) _) = _
    rw [h];rfl
theorem consign (l):
    (longT e true l).symm = longT e false l.reverse := by
  induction l using List.reverseRecOn with
  | nil=>rfl
  | append_singleton l i ih=>
    rw [consignG]
    simp_rw [List.reverse_append]
    refine Equiv.ext fun x=>?_
    change (longT e true [i]).symm ((longT e true l).symm x)= (longT e false (_ :: _) x)
    rw [ih]
    rfl
theorem inFrame (l:List (Fin d)) (x:Vector_ t→A)(u):
    l.foldr (present e u) x = x ∘ (longT e u l).symm:= by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    rw [List.foldr_cons,exhibit,ih]; rfl

variable (h:Nice s)
theorem cameo (x:Vector_ s):
    longT e true march (patch e x)=patch e (turn h x) := by
  rw [vis]
  have H := imageT e h x march
    (by apply List.pairwise_iff_getElem.mpr; intro i j h g v; simp [march,v])
  funext i
  simpa [march] using H i
theorem cameoV (x:Vector_ s):
    longT e false march.reverse (patch e x)=patch e ((tune h).symm x) := by
  rw [← consign]
  apply (longT e true march).injective
  rw [Equiv.apply_symm_apply,cameo e h]
  exact congrArg (patch e) ((tune h).apply_symm_apply x).symm
include h
theorem beyond (x:Vector_ t) (v : x∉Set.range (patch e))(u:Bool):
    (if u then longT e true march else longT e false march.reverse) x ∉ Set.range (patch e) := by
  rintro ⟨a,q⟩
  apply v
  cases u
  · change patch e a=longT e false march.reverse x at q
    refine ⟨turn h a,?_⟩
    apply (longT e false march.reverse).injective
    rw [← q,cameoV e h]
    exact congrArg (patch e) ((tune h).symm_apply_apply _)
  · change patch e a=longT e true march x at q
    refine ⟨(tune h).symm a,?_⟩
    apply (longT e true march).injective
    rw [← q,cameo e h]
    exact congrArg (patch e) ((tune h).apply_symm_apply _)
theorem matinee [Zero A] (x:Vector_ s→A):
    march.foldr (present e true) (shell x) = shell (x ∘ (tune h).symm) := by
  rw [inFrame]
  funext z
  rw [consign]
  by_cases p:z∈Set.range (patch e)
  · obtain ⟨z,rfl⟩:=p
    simp only [Function.comp_apply,cameoV e h,barter]
  change shell x _ = _
  rw [barren e _ (by exact beyond e h z p false),barren e _ p]
theorem gala (x:Vector_ t→A)(a:Vector_ s):
    march.reverse.foldr (present e false) x (patch e a)= x (patch e ((tune h) a)) := by
  rw [inFrame,← consign,Equiv.symm_symm]
  simp only [Function.comp_apply,cameo e h]
  rfl

end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Lyric
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Halo
open Param Scale Echo Cap IntegerMultiplication.Fourier Strip Dims Adic Loom Phase Hook Axon Dusk Cone Grid
open Earth Code
noncomputable section
-- transport zap
theorem castColor {n k l f:ℕ} (p:k=l) (x:xy l f→G n) (q:Fin f→Bits.Word) (b:ℕ→G n) (z:Axon.Scr (Fin f) k):
    let c:= Fin.cast (congrArg (2^·:ℕ→ℕ) p)
    color q b x (c ∘ pixel z)=
      azimuth (Scale.F n) q b (fun i:Axon.Scr (Fin f) k=>x (c ∘ pixel i)) z := by
  subst l
  dsimp only
  have e (i:Axon.Scr (Fin f) k) :
      Fin.cast (congrArg (2^·:ℕ→ℕ) (rfl:k=k)) ∘ pixel i=pixel i := rfl
  simp_rw [e]
  unfold color; rw [Function.comp_apply,Equiv.symm_apply_apply]; rfl
variable {I:Type}
variable (n:I→ℕ)
noncomputable abbrev Hp : I→Tape := fun _=>[]
noncomputable abbrev hw : I→ℕ:=Scale.W ∘ n
noncomputable abbrev hv : I→ℕ:=Scale.F ∘ n
noncomputable abbrev hab(i:I):Type:=dayV (n i)
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Sure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Param Scale Halo Strip Dims Adic Phase Hook Code Brief Staff Net Loom Cone Grid
variable {I:Type} (n:I→ℕ)(h:∀i,Season (n i))
noncomputable section
variable {J A X : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype A]
variable (v:Series A)
include v
variable (b:(i:I)→ℕ→G (n i)) (x:(i:I)→Farm (n i))
noncomputable abbrev freq (i:I):=send (Grid.telex (Scale.F (n i)) (ell (n i)) (b i))
noncomputable abbrev possession (i:I):=singlet (h i) (x i)
noncomputable abbrev tide := fun (i:I)=> Ho (h i) (b i) (x i)

end
end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Remark
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Param Scale Brief Carry Strip Code Halo
variable {I:Type} {n:I→ℕ} {p q:I→Tree}

variable (n)
variable (h:∀i,Season (n i))(x:(i:I) → Cone.Farm (n i))
noncomputable abbrev facad (i:I) (j:Floor (n i) × dayV (n i)) :=
  send (coda (n i) (x i) (uX (h i) j.1.1 j.1.2 j.2))
theorem facsim (i:I):
    flat (h i) (x i)=stripe ((Floorplan (n i)).cart (Peace (n i))) (facad n h x i) := by
  unfold flat walk stripe
  rw [Series.tab_via]; rfl
noncomputable abbrev LandN i:= flat (h i) (x i)
noncomputable abbrev ExtN i:= singlet (h i) (x i)
end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Cube
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Bureau Strip Code Param Halo Scale Brief Carry
variable {I:Type}(n:I→ℕ)
noncomputable abbrev ct {A:I→Type} (s:(i:I)→Series (A i)) (i:I):ℕ := (s i).count
variable {n}
variable {A B C:I→Type}(s:(i:I)→Series (A i))(t:(i:I)→Series (B i))(g:(i:I)→Series (C i))
noncomputable abbrev land (i:I) := (s i).cart (t i)
variable {s t}
variable (s t)
variable {s t g}
variable (s t g)
noncomputable abbrev raw (v:(i:I)→A i→B i→C i→Tree) :I→Tree:=
  fun i=>stripe (((s i).cart (t i)).cart (g i)) (fun p=>v i p.1.1 p.1.2 p.2)
noncomputable abbrev upper (v:(i:I)→A i→B i→C i→Tree) :I→Tree:=
  fun i=> stripe ((s i).cart (t i)) (fun p=>stripe (g i) (v i p.1 p.2))
noncomputable abbrev triple (v:(i:I)→A i→B i→C i→Tree) :I→Tree:=
  fun i=>stripe (s i) (fun p=>stripe (t i) (fun q=>stripe (g i) (v i p q)))
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Shuffle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Param Scale Strip Code Dims Cap Halo Thin Loom Phase Earth Adic Packed Bureau Staff Curtain
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W]
variable (n:I→ℕ)(h:∀i,Season (n i))
noncomputable abbrev old(i:I):=laid (fu n i) (ku n i) (ru n i)
noncomputable abbrev new_v(i:I):=bent_ (fu n i) (ku n i) (ru n i)
variable (x:(i:I)→Look n i→ Cone.G (n i))
noncomputable section
noncomputable abbrev board (i:I): Look n i→Tree:= (send ∘ Dusk.mark) ∘ x i
noncomputable abbrev smoke := stackRun (old n) (board n x)

end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Squall
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Strip Scale Halo Thin Loom Phase Earth Adic Packed Bureau Staff Brief Curtain
open Net Param Code Dusk
variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R:Series W)
variable (n:I→ℕ)(h:∀i,Season (n i))
variable (s t:(i:I)→Series (ShadeV n i))
variable (c:(i:I)→Adopt (s i) (PS n i))(v:(i:I)→Adopt (t i) (PS n i))
variable (q:(i:I)→Equiv.Perm (Fin (Nu n i)))
variable (x:(i:I)→Look n i→ Cone.G (n i))
noncomputable section

include h R v

noncomputable abbrev curve (i:I):Equiv.Perm (Fin (Nu n i)):= orderMW ..
end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Param Scale Strip Code Dims Cap Halo Thin Loom Phase Earth Adic Packed Bureau Staff Brief Moira
variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R:Series W)
variable (n:I→ℕ)(h:∀i,Season (n i))
variable (s:(i:I)→Series (ShadeV n i))(t:(i:I)→Series (Look n i))
variable (c:(i:I)→Adopt ((s i).cart (sk n i)) (t i))
variable (v:∀ i x,(c i).cast x=(x.1.1,x.1.2,x.2))
variable (x:(i:I)→Look n i→ Cone.G (n i))
noncomputable section
noncomputable abbrev flange :=
  stackRun (Moira.land s (sk n)) (fun i v=> wordV n x i v.1 v.2)
noncomputable abbrev hull:= stackRun t (board n x)

end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Atoll_Opera
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Atoll
open Param Scale Strip Code Dims Echo Cap Halo Thin Loom Phase Earth Adic Packed Bureau Staff Brief Moira Net
variable {I J W L : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype W]
  (R:Series W)
variable (n:I→ℕ)(h:∀i,Season (n i))
noncomputable section
variable (x:(i:I)→Look n i→ Cone.G (n i))
noncomputable abbrev x1 (i:I):=x i ∘ flipV
noncomputable abbrev xA:= hull n (old n) x
noncomputable abbrev xB:= hull n (new_v n) x
include R h

variable (z:(i:I)→ Cone.Farm (n i))
noncomputable abbrev firstLayout:= stackRun (fun i=>bot (criterion (n i))) (fun i=> send ∘ Dusk.mark ∘ z i)
noncomputable abbrev lastLayout:= LandN n h z

end
end Atoll

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Emit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Echo Scale Cap IntegerMultiplication.Fourier Param
open scoped BigOperators
variable {n:ℕ} (h:Season n)
noncomputable section
noncomputable def fare (n a:ℕ) := err n*hi n a

theorem fare_p (n a): 0<fare n a := mul_pos (invp _) (by linarith [hi1 n a])
theorem fare_mon (n):Monotone (fare n) := fun _ _ w=>mul_le_mul_of_nonneg_left (hi_mono n w) (invp n).le
theorem fare_due (n) {l:ℕ} (h:l<3000):
    fare n l <1 := by
  unfold fare
  rw [← Scale.stop n]
  apply mul_lt_mul_of_pos_left _ (invp _)
  unfold hi
  apply pow_lt_pow_right₀ (by norm_num)
  exact Nat.mul_lt_mul_of_pos_right h (budget_p n)
theorem fare_pl (n a):
    fare n a+ fare n a ≤ fare n (a+1):=
  calc
    _ = err n*(2*hi n a) := by unfold fare; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (overhead ..) (invp n).le
theorem fare_mul (n a b):fare n a * hi n b=fare n (a+b) := by unfold fare; rw [mul_assoc, heightA]

theorem Flow.harp (a:Farm n→Farm n)(d e:Land n→Land n)
    (p : Flow 500 68 198 a d) (l:ℕ) (v:l≤500)
    (f:Farm n) (b:Bound (array_ n f) (hi n l))
    (z:Gap (d (array_ n f)) (e (array_ n f)) (err n * hi n 4 * hi n l)):
    Bound (array_ n (a f)) (hi n (l+68)) ∧ Gap (array_ n (a f)) (e (array_ n f)) (fare n (l+199)) := by
  have Q:=hi1 n l
  have W:=hi_mono n v
  refine ⟨(p.norm_ (hi n l) Q W f b).mono (le_of_eq (heightA n l 68)), ((p.delta _ Q W f b).trans z).mono ?_⟩
  change fare n l*hi n 198+fare n 4*hi n l ≤_
  rw [fare_mul,fare_mul]
  have s := add_le_add_right (fare_mon n (by omega : 4+l≤l+198)) (fare n (l+198))
  exact s.trans (by simpa [Nat.add_assoc] using fare_pl n (l+198))
-- conclusion for single transform at exponent i.
variable {I:Type} (r:I→ℕ) (z:Faculty r) (T:z.quality r)(i:I)(q:Season (r i))
variable (x:Organ (r i))(A:Angled (r i) x)
include T A

-- full mathematical answer (before calibration Angled for simultaneous transforms)
noncomputable abbrev idealPulse (n) (b c : Land n) :=
  Exact n true (fun i=>Exact n false b i* Exact n false c i)

omit T A
theorem final_eps : fare (r i) 340< 1/4 := by
  let n:=r i
  have Q:= fare_due n (by decide:342<3000)
  have e:= fare_pl n 340
  have t:= fare_pl n 341
  change fare n 340 < _
  change fare n _+fare n _≤fare n 341 at e
  change fare n _+fare n _≤fare n 342 at t
  linarith
end
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Banner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cone
open Echo Scale IntegerMultiplication.Fourier Cap Param
variable {n:ℕ} (h:Season n)
include h
theorem bars :
    Nice (modulus n) := by
  constructor
  · intro i
    have h₀ : 2 ≤ P n := (lane2 n).trans (Nat.le_self_pow (by decide) _)
    exact h₀.trans (h.budget_ i i.isLt)
  intro i j z
  exact axis_separation _ i.isLt j.isLt fun v=>z (Fin.ext v)
theorem ration (i: Direction n) :
    Nat.Coprime (modulus n i) (criterion n i) :=
  ((h.odd i i.isLt).coprime_two_right).pow_right _

noncomputable abbrev List_ n := Fin (space (modulus n))→ℕ
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Birch_Shell
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Birch
open Grid Bits Code Carry Cone
-- disk-round to nonnegative integer, natural bounds delivered with approximation powers
variable (w n:ℕ)

noncomputable def breath (x:Tally × S) :=
  let y:=x.2
  let q:= Carry.flash x.1
  let z := Bits.add (y.2,q)
  bif y.1 then ([]:Word) else
    (cutLists (()::x.1,z)).2

@[fun_prop] theorem easyB : Easy breath := by
  unfold breath; dsimp only
  apply Carry.condition
  · fun_prop
  · fun_prop
  have z := Carry.easy_flash
  exact (easy_cut ((show Easy (fun x:Tally×S=> (()::x.1,Bits.add (x.2.2,Carry.flash x.1))) from by fun_prop))).sndCompose

theorem shift_ (w) (x:Word):
    value (x.drop w)=value x /2^w := by
  induction w generalizing x with
  | zero=>simp
  | succ w ih=>cases x with
    | nil=>simp
    | cons b x=>
      change value (x.drop w)=_
      simp only [pow_succ',← Nat.div_div_eq_div_mul,value_half,ih]

theorem listen (x:S)
    (p: |(Grid.whole x:ℝ)/(2:ℝ)^(w+1)-n|≤1/4):
    value (breath (tally w,x))=n := by
  rcases x with ⟨b,x⟩
  unfold breath; dsimp only
  cases b
  · simp only [Bool.cond_false,cutLists]
    simp only [List.length_cons,tally_length]
    rw [shift_, add_val,Carry.flash_v,tally_length]
    apply rounded
    have p0 : (Grid.whole ((false:Bool),x):ℝ)=(value x:ℝ) := by simp [tag,whole]
    rw [p0] at p
    linarith
  rw [Bool.cond_true,value_nil, empty w n (value x)]
  simp only [whole,tag] at p
  push_cast at p
  simp only [Bool.cond_true,Int.cast_neg,Int.cast_one,neg_one_mul] at p
  linarith

theorem listen_length (x:S) :
    List.length (breath (tally w,x)) ≤ dept x+w+2 := by
  unfold breath; cases h:x.1
  all_goals
    change (bif x.1 then ([]:Word) else _).length ≤ _
    simp [h,cutLists,Carry.flash,fill,tally_length,Bits.add_length,dept]
  all_goals omega

noncomputable def roundedG (x:Tally × Dusk.Pair) : Word :=
  breath (x.1,(Grid.disp x.2).1)
@[fun_prop] theorem fluent : Easy roundedG := by unfold roundedG; fun_prop
variable {k:ℕ}
theorem rests (x:Dusk.Grain k)
    (h: ‖meaning (w+1) k x-(n:ℂ)‖≤(1:ℝ)/4):
    value (roundedG (tally w,Dusk.mark x))=n := by
  apply listen
  have a:= (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, Complex.natCast_re] at a
  have Q : ((meaning (w+1) k x)).re = ((aspect x).re:ℝ)/(2:ℝ)^(w+1) := by
    unfold meaning
    rw [show (2:ℂ)^(w+1)=↑((2:ℝ)^(w+1)) by push_cast; rfl,Complex.div_ofReal]
    simp [Grid.toC]
  rw [Q,← Grid.pullG] at a
  exact a
theorem range_ (x:Dusk.Grain k):
    List.length (roundedG (tally w,Dusk.mark x)) ≤ k+1+w+2 := by
  apply (listen_length w ((Grid.disp (Dusk.mark x)).1)).trans
  rw [(Grid.pullW x).1]
end Birch

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Brief_Launch
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Brief
open Interface Strip Code Bits Param Carry
variable {I : Type}

variable {n:I→ℕ} (x y : I→Word)
    (p:∀ i,(x i).length=n i) (q:∀ i,(y i).length=n i)
include p q
theorem smallWords :
    Volume (measure n) (send ∘ (fun i=>(x i,y i))) := by
  refine ⟨5,fun i=>?_⟩
  change (size _:ℝ) ≤ _ * ((n i:ℝ)+1)
  rw [size_prod,size_word,size_word,p,q]
  push_cast
  linarith

end Brief

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Valve
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Net.Tensor Strip Loom Adic Dusk Grid Axon Finset
open Code Bits Hook Matrix
variable {k w n:ℕ} (p:ℕ) (q:Bits.Word) (b:ℕ→Grain w)
noncomputable abbrev Dn (k:ℕ):=Axon.Scr (Fin 1) k
noncomputable abbrev solo (x:Face k):Dn k:=fun _=>x

noncomputable abbrev cls (k w:ℕ):=Face k→Grain w
noncomputable abbrev set (i:Fin k)(z: B)(v:Face k) :Face k:=Function.update v i z

noncomputable def wage (u:Grain w)(y:Grain w):Grain w:=
  Grid.launch (u,tally p,Dusk.mark y)

noncomputable abbrev met (i:Fin k) (v:Face k):ℕ:=
  2^i.val * (Bits.value q * Axon.pin (v i)*Axon.beyond v i)
noncomputable def go (i:Fin k) (x:cls k w) (v:Face k):Grain w:=
  wage p (x (set i 0 v)+ (Walsh.F (v i) 1)* x (set i 1 v)) (b ((met q i v)%2^k))

theorem bitSum (f:B→Grain w): ∑ i:B,f i=f 0+f 1 :=
  Fin.sum_univ_two f

variable (x:cls (k+1) w)
noncomputable abbrev pre (c:B)(a:Face k):Face (k+1):=branch (c,a)
noncomputable abbrev stepB (c:B):= fun z:Face k=>x (pre c z)
theorem rewrite_s (c:B) (a:Face k) (z:B) (i:Fin k):
    set i.succ z (pre c a)=pre c (set i z a):= by
  funext j
  refine Fin.cases ?_ (fun u=> ?_) j
  · simp only [set,Function.update_of_ne (Ne.symm i.succ_ne_zero),pre,branch,first_j]
  by_cases h:u=i
  · subst u; simp [set,pre,branch]
  · simp only [set,Function.update_of_ne (fun s=> h (Fin.succ_inj.mp s)),pre,branch,tail_j,Function.update_of_ne h]
theorem rewrite_f (c:B) (a:Face k)(z:B):
    set 0 z (pre c a)=pre z a:= by
  funext j
  refine Fin.cases ?_ (fun u=> ?_) j
  · simp [set,pre,branch]
  simp only [set,Function.update_of_ne (Fin.succ_ne_zero _),pre,branch,tail_j]

theorem met_r (v:Face (k+1))(i:Fin k):
    (met q i.succ v)%2^(k+1) = 2*((met q i (stem v))%2^k) := by
  unfold met
  rw [beyond_s,Fin.val_succ,pow_succ,pow_succ']
  set z:= Bits.value q * Axon.pin (v i.succ)*beyond (stem v) i
  change (2^i.val*2*z)%(2*2^k)=_
  rw [Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_mod_mul_left]
theorem goes_s (c:B)(i:Fin k):
    stepB (go p q b i.succ x) c=go p q (doubleBank b) i (stepB x c) := by
  funext z
  change wage p _ (b ((met q i.succ (pre c _))%2^(k+1)))= wage p _ (b _)
  rw [met_r,show stem (pre c z)=z from stem_b _]
  congr 1
  rw [rewrite_s,rewrite_s,show pre c z i.succ=z i from tail_j _ _ i]

noncomputable abbrev get_ (c:B)(z:Face k) :=
  b ((Bits.value q*pin c*Axon.bold z)%2^(k+1))
noncomputable def blink (c:B) (z:Face k):Grain w :=
  wage p (x (pre 0 z) + F c 1 * x (pre 1 z)) (get_ q b c z)

theorem goes0 (c:B):
    stepB (go p q b 0 x) c=blink p q b x c := by
  funext z
  unfold stepB go blink met get_
  rw [rewrite_f,rewrite_f,beyond_b]
  rw [show pre c z 0 = c from first_j ..,show stem (pre c z)=z from stem_b _]
  simp
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Canon
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Net.Tensor Strip Loom Adic Dusk Grid Axon Finset
open Code Bits Hook Matrix
variable {k w:ℕ}(p:ℕ)(q:Bits.Word)(b:ℕ→Grain w)
noncomputable section
noncomputable def machine (x:cls k w) := (layers k).foldl (fun a i=> go p q b i a) x

variable (x:cls (k+1) w)
theorem divided (c:B):
    stepB (machine p q b x) c=machine p q (doubleBank b) (blink p q b x c) := by
  unfold machine
  rw [stairN,List.foldl_cons,← goes0]
  suffices H: ∀ (l:List (Fin k)) (x:cls (k+1) w),
      stepB ((l.map Fin.succ).foldl (fun a i=> go p q b i a) x) c=l.foldl (fun a i=> go p q (doubleBank b) i a) (stepB x c) from H _ _
  intro l X
  induction l generalizing X with
  | nil=>rfl
  | cons v l ih=>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih,goes_s]

-- natural-order fft reface corresponds to reversed spectral stream
@[simp] theorem twiceR (v:Face k):refl_ (refl_ v)=v:= by unfold refl_; ext; simp
-- result value at x (original FFT output order) = stage at refl? by fold.
noncomputable def pulse (x:cls k w):cls k w := machine p q b x ∘ refl_
-- map to Halo.color via pixel
variable {h:ℕ} (y:Halo.sucV h) (a: Fourier.Spot (2^k)→Grain w)

open Halo Param
-- spectral result recurrence reattach output bit on right
-- append right
noncomputable abbrev fan (z : Face k)(c:B):Face (k+1):=
  Fin.snoc z c -- type dependent index cast
theorem boltFan (z:Face k)(c:B): refl_ (fan z c)= pre c (refl_ z):= by
  funext j
  refine Fin.cases ?_ (fun i=> ?_) j
  · simp [refl_, fan, pre,branch] -- rev zero
  rw [refl_,Function.comp_apply,rev_s,fan,Fin.snoc_castSucc]; exact (tail_j c (refl_ z) i).symm
theorem thermal (x:cls (k+1) w)(z:Face k)(c:B):
    pulse p q b x (fan z c)=
      pulse p q (doubleBank b) (blink p q b x c) z := by
  rw [pulse,Function.comp_apply,boltFan]
  exact congrFun (divided p q b x c) (refl_ z)
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Pilot
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Strip Loom Adic Dusk Grid Axon Finset Code Earth
variable {X:Type} {k w:ℕ}
noncomputable abbrev PhaseL (k:ℕ):Series (Face k):= Earth.canon k
theorem phase_size (k:ℕ): (PhaseL k).count=2^k:=by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Track (Series.natural 2) (k+1)).count = _
    rw [Loom.Track, Series.count_via, Series.count_cart, Series.count_natural]
    change 2 * (PhaseL k).count = 2^(k+1)
    rw [ih, pow_succ]
    ring
theorem follow_pre (f:Face (k+1)→X):
    (PhaseL (k+1)).tab f =
      (PhaseL k).tab (fun v=>f (pre 0 v)) ++ (PhaseL k).tab (fun v=> f (pre 1 v)) := by
  change (Fin (k+1) → Fin 2) → X at f
  change (Track (Series.natural 2) _).tab (f: (Fin (_+1)→Fin 2)→X) = _
  rw [(Loom.step (Series.natural 2) k).back.route,Series.grouped]
  -- route cast is step.cast.symm
  have E:(Series.natural 2).explore=[0,1]:=by decide
  let z(c:B):=(PhaseL k).tab (fun v=> f (pre c v))
  change ((Series.natural 2).explore.map z).flatten = z 0++z 1
  rw [E]; change z 0 ++ (z 1 ++ []) = _; rw [List.append_nil]
@[simp] theorem rootSize (f:Face 0→X):
    (PhaseL 0).tab f = [f Fin.elim0] := rfl
theorem snoc_m {k} (v:Face k)(c d:B):
    pre c (fan v d) = fan (pre c v) d := by
  funext i
  -- cases last or castsucc
  refine Fin.lastCases ?_ (fun i=>?_) i
  · change join (c,fan v d) (Fin.last (k+1))=_
    rw [show Fin.last (k+1) = (Fin.last k).succ from rfl,tail_j]
    change fan v d (Fin.last k)=fan (pre c v) d (Fin.last _)
    simp [fan]
  refine Fin.cases ?_ (fun j=> ?_) i
  · rw [show (0:Fin (k+1)).castSucc =0 from rfl]
    rw [← show (0:Fin (k+1)).castSucc=(0:Fin (k+2)) from rfl,fan,fan,Fin.snoc_castSucc]
    rfl -- unify first
  rw [fan,fan,Fin.snoc_castSucc]
  change join (c,fan v d) j.castSucc.succ=join (c,v) j.succ
  rw [tail_j,fan,Fin.snoc_castSucc,tail_j]
theorem woven (f:Face (k+1)→X):
    (PhaseL (k+1)).tab f=
      ((PhaseL k).tab (fun v=> [f (fan v 0), f (fan v 1)])).flatten := by
  induction k with
  | zero=>
    rw [follow_pre,rootSize,rootSize,rootSize];
    have e (b:B): pre (k:=0) b Fin.elim0=fan Fin.elim0 b:=by
      funext i
      have w:i=Fin.last 0:=by exact @Subsingleton.elim (Fin 1) _ _ _
      simp [w,fan,pre,branch]
      rfl -- maybe
    simp [e]
  | succ k ih =>
    rw [follow_pre,ih (fun v=> f (pre 0 v)),ih (fun v=>f (pre 1 v)),follow_pre (k:=k) (fun v=> [_,_]),List.flatten_append]
    simp [snoc_m]

variable {Y:Type}
@[simp] theorem phase_local (f:Fourier.Spot (2^k)→X):
    (PhaseL k).tab (f ∘ localE k)=List.ofFn f := by
  rw [← show f ∘ (Halo.noir k).cast ∘ (Earth.bolt k).cast=f ∘ localE k from funext (fun i=> by
    change Face k at i
    change f (localE k (layBit k ((Earth.bolt k).cast i)))=_
    rw [Earth.lightning]; rfl)]
  change (canon k).tab ((f ∘ (Halo.noir k).cast) ∘ (Earth.bolt k).cast) = _
  rw [← (Earth.bolt k).route, ← (Halo.noir k).route]
  change List.map f (List.finRange _)=_
  simp [List.finRange,Function.comp_def]
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Club
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Strip Loom Adic Dusk Grid Axon Finset Code Bits
variable {k w t:ℕ} (p:ℕ)(q:Word)(b:ℕ→Grain w)
noncomputable abbrev Seat := List Dusk.Pair
noncomputable abbrev Rows := List Seat
noncomputable abbrev Deck (k t w:ℕ):=Face k → Fin t → Grain w

noncomputable def slump (x:Fin t→Grain w):Seat:= List.ofFn (fun i=>Dusk.mark (x i))
noncomputable def card (x:Deck k t w): Rows:=
  (PhaseL k).tab (fun v=> slump (x v))
noncomputable abbrev card₀ := Grid.Orb × Grid.Orb
noncomputable abbrev BlockT:=List card₀
noncomputable abbrev Scroll:=List BlockT
noncomputable def item (c:B) (v:Face k):Orb:=(tally p,Dusk.mark (get_ q b c v))
noncomputable def shop (v:Face k):card₀:=(item p q b 0 v,item p q b 1 v)
noncomputable def rowT (k:ℕ):= (PhaseL k).tab (shop p q b)
noncomputable def scroll (p:ℕ) (q:Word) : (b:ℕ→Grain w)→ℕ→ Scroll
| _,0=>[]
| b,k+1=> rowT p q b k :: scroll p q (doubleBank b) k
@[simp] theorem scroll_len (k): (scroll p q b k).length=k := by
  induction k generalizing b <;> simp_all [scroll]
@[simp] theorem szT (k): (rowT p q b k).length=2^k := (Series.card ..).trans (phase_size k)
structure Order where
  k:ℕ
  t:ℕ
  w:ℕ
  p:ℕ
  q:Bits.Word
  b:ℕ→Grain w
  x:Deck k t w
  ok:p≤w+1
noncomputable section
open IntegerMultiplication.Morse.Order
noncomputable def prep (i:Order): Scroll × Rows:=(scroll i.p i.q i.b i.k,card i.x)
noncomputable def ready(i:Order): Tree:=send (prep i)
noncomputable def study(i:Order)(x:Deck i.k i.t i.w):Deck i.k i.t i.w:= fun v z=> pulse i.p i.q i.b (fun v=>x v z) v
noncomputable def cure(i:Order):Rows:=card (study i i.x)
noncomputable def react(i:Order):Tree:=send (cure i)
noncomputable abbrev scale_(i:Order):ℕ:=2^i.k*(i.t+1)*(i.w+1)
noncomputable abbrev pay (i:Order):ℕ:=scale_ i*tax i.w
noncomputable abbrev lease (i:Order):= (pay i:ℝ)

theorem price0 (i:Order):1≤ scale_ i:= Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)) (by omega)
theorem price1 (i:Order): scale_ i≤pay i:=Nat.le_mul_of_pos_right _ (tax_pos _)
theorem price2 (i:Order):1≤pay i:=(price0 i).trans (price1 i)
theorem price3 (i:Order):1≤lease i:=by exact_mod_cast price2 i
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Buckle
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Strip Loom Adic Dusk Grid Axon Finset Code Bits
variable {k w t:ℕ}
noncomputable abbrev Dot := Dusk.Pair×Dusk.Pair
noncomputable abbrev Mat := Seat × Seat
-- mixture source. c=0 chooses sum; c=1 diff.
noncomputable def blend (c:B)(x:Dot) :=
  Dusk.gather (x.1,if c=1 then Dusk.lower x.2 else x.2)
@[fun_prop] theorem blend_cost (v:B):Easy (blend v) := by
  unfold blend; split
  · have h := Dusk.lower_easy; have k:=Dusk.gather_easy; fun_prop
  exact Dusk.gather_easy -- pair eta
@[simp] theorem blend_l (c:B)(u v:Grain w):blend c (Dusk.mark u,Dusk.mark v)=
    Dusk.mark (u+Net.Walsh.F c 1*v):=by
  rcases bit_value c with h|h <;> subst c <;> simp [blend,Walsh.F]
-- packet for one. force output Delta
noncomputable def brisk (c:B)(x:Dot×card₀) : Dusk.Pair×Orb :=
  (blend c x.1,if c=0 then x.2.1 else x.2.2)
@[fun_prop] theorem brisk_easy (c:B): Easy (brisk c) := by
  unfold brisk; split <;> fun_prop

theorem bracked (p:ℕ)(v:B) (a:cls (k+1) w)(z:Face k)(q:Word)(b:ℕ→Grain w):
    Grid.adjust (brisk v ((Dusk.mark (a (pre 0 z)),Dusk.mark (a (pre 1 z))),shop p q b z))=
      Dusk.mark (blink p q b a v z) := by
  rcases bit_value v with rfl|rfl <;> simp [brisk,blink,Grid.inject,wage,shop,item]
-- point
structure Hooked where
  n:ℕ -- residual length
  w:ℕ
  p:ℕ
  v:p≤w+1
  q:Word
  b:ℕ→Grain w
  a: cls (n+1) w
  z: Face n
open Hooked
noncomputable def rawD(i:Hooked):Dot:= (Dusk.mark (i.a (pre 0 i.z)),Dusk.mark (i.a (pre 1 i.z)))
noncomputable abbrev rawC(i:Hooked) := shop i.p i.q i.b i.z
noncomputable abbrev brightD(i:Hooked):Dot×card₀:=(rawD i,rawC i)
noncomputable section

-- generic per-row transfer at this Hook.z for all stations in suffix.
structure Panel where
  k:ℕ
  t:ℕ
  w:ℕ
  p:ℕ
  q:Word
  b:ℕ→Grain w
  a: Deck (k+1) t w
  z: Face k
  ok:p≤w+1
noncomputable abbrev individual (r:Panel)(i:Fin r.t) : Hooked:=
  ⟨r.k,r.w,r.p,r.ok,r.q,r.b,(fun v=>r.a v i),r.z⟩
noncomputable abbrev boost (r:Panel) : card₀:=shop r.p r.q r.b r.z
noncomputable abbrev hint (r:Panel): Mat:=
  (slump (r.a (pre 0 r.z)),slump (r.a (pre 1 r.z)))
noncomputable abbrev article (r:Panel): Mat×card₀:=
  (hint r,boost r)
noncomputable abbrev ground (r:Panel)(c:B)(i:Fin r.t) : Grain r.w :=
  blink r.p r.q r.b (fun v=>r.a v i) c r.z
noncomputable abbrev lab (r:Panel):ℝ:= ((r.t:ℝ)+1)*Grid.cost (fun r:Panel=>r.w) r
noncomputable abbrev duoR (r:Panel): Seat×Seat := (slump (ground r 0),slump (ground r 1))

theorem walk0 (r:Panel):1≤lab r:=
  one_le_mul_of_one_le_of_one_le (by simp) (cost_pos ..)

theorem visit {α}(n:ℕ)(f:Fin n→α): Series.tab (Series.natural n) f=List.ofFn f := by
  change List.map f (List.finRange _)=_
  simp [List.finRange,Function.comp_def]
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Opus
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Strip Loom Adic Dusk Grid Axon Finset Code Bits
structure Lute where
  k:ℕ
  t:ℕ
  w:ℕ
  p:ℕ
  q:Bits.Word
  b:ℕ→Grain w
  x:Deck (k+1) t w
  ok:p≤w+1
noncomputable section
variable (i:Lute)
noncomputable abbrev played : Order:= ⟨i.k+1,i.t,i.w,i.p,i.q,i.b,i.x,i.ok⟩
noncomputable abbrev part (z:Face i.k):Panel:=⟨i.k,i.t,i.w,i.p,i.q,i.b,i.x,z,i.ok⟩
noncomputable abbrev partialX (c:B) : Deck i.k i.t i.w:= fun v k=>ground (part i v) c k
noncomputable abbrev child (c:B) : Order:= ⟨i.k,i.t,i.w,i.p,i.q,doubleBank i.b,partialX i c,i.ok⟩
noncomputable abbrev parts (i:Lute):= (PhaseL i.k).tab (fun v=>article (part i v))
noncomputable abbrev brig := Scroll × Rows
noncomputable def handle (x:brig) : List (Mat×card₀) :=
  let u:= x.1.headD []
  let h:=ruler u
  let a:= cutLists (h,x.2)
  let c:= lock id ([]:Seat) ([]:Seat) a
  let d:Dusk.Pair:=([],[])
  let e:Orb:=([],d)
  lock id (([]:Seat),([]:Seat)) (e,e) (c,u)
@[fun_prop] theorem handle_E : Easy handle := by
  unfold handle; dsimp only
  have y:= Iter.leader ([]:BlockT)
  have z:=easy_lock id Easy.identity ([]:Seat) ([]:Seat)
  have c:=easy_lock id Easy.identity (([]:Seat),([]:Seat)) ((([]:Tally),([]:Word),([]:Word)),([]:Tally),([]:Word),([]:Word))
  fun_prop
theorem cutEq {X Y :Type} (c:List X)(l a:List Y)(h:l.length=c.length):
    cutLists (ruler c,l++a)=(l,a):= by simp [cutLists, ← h]

noncomputable abbrev nr (x:Lute):ℝ:=lease (played x)
@[fun_prop] theorem follow_E {X:Type}[Codec X]:Easy (follow (X:=X)) :=
  let e : follow = fun (l:List X)=> List.casesOn (motive:=fun _=>List X) l [] (fun _ t=> t) :=
    funext fun l=> by cases l <;> rfl
  e ▸ Easy.listCase [] Easy.snd

theorem lpos(x:Lute):1≤nr x:=price3 _

noncomputable def ship2 (x: List (Seat × Seat) × Scroll) : List brig×Rows:=
  ([(x.2,x.1.map Prod.fst), (x.2,x.1.map Prod.snd)],[])
@[fun_prop] theorem ship2_E:Easy ship2:=by unfold ship2; fun_prop
noncomputable abbrev package (i:Lute):= ship2 ((PhaseL i.k).tab fun v=> duoR (part i v),scroll i.p i.q (doubleBank i.b) i.k)

-- outputs equal to child preps
theorem bills :
    send (package i)=Tree.fork (Task.forest ready [child i 0,child i 1]) (send ([]:Rows)) := by
  let S:=PhaseL i.k
  unfold package ship2
  rw [send_prod]
  congr 1
  simp only [Series.map_tab]
  rfl

-- universal recovery
noncomputable abbrev mail:= List Rows × Rows
noncomputable def aliveR (l:List Rows):Bool:= Iter.small (([]:List Rows),l)
noncomputable def post (x:mail):Rows:=
  bif aliveR x.1 then (lock duo ([]:Seat) ([]:Seat) (x.1.headD [],(follow x.1).headD [])).flatten else x.2
@[fun_prop] theorem post_E:Easy post := by
  have q : Easy (fun i:mail=>aliveR i.1):=by unfold aliveR; have y:=Iter.small_easy (X:=Rows) (Y:=Rows); fun_prop
  have c (l:Rows):Easy (fun i:List Rows=>i.headD l):=Iter.leader _
  have f:Easy (lock duo ([]:Seat) ([]:Seat)):= easy_lock duo (by unfold duo; fun_prop) ..
  apply easy_bool _ _ _ q _ Easy.snd
  fun_prop
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Tablet
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Strip Loom Adic Dusk Grid Axon Finset Code Bits
variable {k w t:ℕ} (p:ℕ)(q:Word)(b:ℕ→Grain w)
noncomputable abbrev inflate (b:ℕ→Grain w) (n i:ℕ):=b (2^n*i)
theorem reach_row (v:ℕ) (n:ℕ) (t:v<n) :
    (scroll p q b n)[v]'(by rwa [scroll_len])=
      rowT p q (inflate b v) (n-(v+1)) := by
  induction v generalizing b n with
  | zero=> cases n with
    | zero=> omega
    | succ r=>
      rw [show r+1-(0+1)=r by omega]
      simp only [scroll,List.getElem_cons_zero]
      congr 1
      funext z; simp [inflate]
  | succ m ih=>
    cases n with
    | zero=>omega
    | succ n=>
      have e:=ih (doubleBank b) n (by omega)
      change (scroll _ _ (doubleBank b) n)[m]'_ = _
      apply e.trans
      rw [show n+1-(m+1+1)=n-(m+1) by omega]
      congr 1
      funext z
      unfold inflate doubleBank
      rw [pow_succ]; congr 1; ring
noncomputable abbrev sheet (n:ℕ)(v:Fin n):=
  rowT p q (inflate b v.val) (n-(v.val+1))
theorem alone (n:ℕ): scroll p q b n=List.ofFn (sheet p q b n):= by
  apply List.ext_getElem (by simp)
  intro i t g -- number args?
  rw [List.getElem_ofFn]; exact reach_row p q b i n (by simpa using g)
-- specialize q relation maybe supply condition q needs ≤ k but q of lastB reach. table -> Mark of function formula. rowVia
noncomputable abbrev atom (k m:ℕ)(c:B) (a:ℕ): Orb:=
  (tally p,Dusk.mark (inflate b m ((Bits.value q*pin c*a)%2^(k+1))))
noncomputable abbrev pebble (k m:ℕ)(v:Fin (2^k)): card₀ := (atom p q b k m 0 v.val,atom p q b k m 1 v.val)
theorem script (k m:ℕ):
    rowT p q (inflate b m) k=List.ofFn (pebble p q b k m):=
  phase_local  (pebble p q b k m)
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Catalogue
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Strip Loom Adic Dusk Grid Axon Finset Code Bits Staff Brief Carry
variable {I:Type}{r:Regime I}(k w p:I→ℕ)(q:I→Word)(b:(i:I)→ℕ→Grain (w i))
noncomputable abbrev page i:= List.ofFn fun t:Fin (2^k i)=>Dusk.mark (b i t)
theorem minister (v:r.Has fun i=>Grid.telex (p i) (k i) (b i)) :
    r.Has (page k w b) := by
  let F : Ask.Card Orb→Dusk.Pair:= fun x=> x.2.2
  have e:= v.ez (Easy.mapping (show Easy F from by unfold F; fun_prop))
  simp only [Grid.telex,List.map_ofFn, F] at e
  exact e

variable (P:Realizes r p)(K:Realizes r k)(D:Realizes r (fun i=>2^k i))(Q:Realizes r (value ∘ q))
    (A:r.Has (page k w b))
theorem circle {x:I→ℕ}(a:Realizes r x) : Figure r (fun i=> 2^x i) :=
  (Figure.natural 2).repeated a
theorem cypress {x y:I→ℕ}(a:Realizes r x) (b:∀i,x i≤y i)(v:Realizes r (fun i=>2^y i)):
    Realizes r (fun i=>2^x i) :=
  (circle a).pay ((diameter _ v).mono (fun i=>Nat.pow_le_pow_right (by decide) (b i)))

include D A
omit D in
theorem position {x:I→ℕ}(a:Realizes r x)(v:∀i,x i<2^k i):
    r.Has (fun i=>Dusk.mark (b i (x i))) := by
  let U := page k w b
  have e:= (A.pair (g:=U) (f:=fun i=>tally (x i)) a).ez (Iter.facile ([],[]))
  have g i: Iter.pick ([],[]) (U i,tally (x i))=Dusk.mark (b i (x i)) :=
    Iter.entry _ (⟨x i,v i⟩:Fin (2^k i)) _
  simpa only [g] using e

-- derive row family under signal across tap. m step
include Q P K
omit K in
theorem row (m v:I→ℕ)(h:∀i,v i+1+m i=k i)(V:Realizes r v)(M:Realizes r m) :
    r.Has (fun i=>rowT (p i) (q i) (inflate (b i) (m i)) (v i)) := by
  simp_rw [script]
  let H i:=2^v i
  have U:Realizes r H := cypress V (by intro i; specialize h i; exact h ▸ (by omega)) D
  apply harvest H U
  let f:=at_ H
  let R:=_root_.OAI.Computability.IntegerMultiplication.Staff.signal H U
  have X := floor_ H U
  have Y (x:I→ℕ)(a:Realizes r x):Realizes R (x ∘ f):=landing _ _ x a
  have T:(R.Has (page (k ∘ f) (w ∘ f) (fun i=>b i.1))) :=
    sendRoof H U _ A
  let G a : Across H→ℕ:=fun j=>2^(m ∘ f) j*((value (q j.1)*pin a*j.2.val)%2^(v j.1+1))
  have hh (a:B)(j:Across H):
      G a j<2^k j.1 := calc
    _ < 2^(m j.1)*2^(v j.1+1) := Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by positivity)
    _ = _:= by rw [← pow_add,Nat.add_comm (m j.1),h j.1]
  have Z(a:B): R.Has (fun i:Across H=> atom (p i.1) (q i.1) (b i.1) (v i.1) (m i.1) a i.2.val) := by
    let E: Realizes r (fun i=>2^(m i)):= cypress M (fun i=>by specialize h i; omega) D
    have N: Realizes r (fun i=>2^(v i+1)):= cypress (V.plus (Realizes.fix 1)) (fun i=>by specialize h i; omega) D
    have q0:Realizes R (G a):=(Y _ E).times (((((Y _ Q).times (Realizes.fix _)).times X).rem (Y _ N)))
    exact Regime.Has.pair (g:=fun i=>tally ((p ∘ f) i)) (Y _ P) (position (r:=R) (k ∘ f) (w ∘ f) _ T q0 (hh a))
  exact Regime.Has.pair (Z 0) (Z 1)

theorem bib :
    r.Has (fun i=> scroll (p i) (q i) (b i) (k i)) := by
  simp_rw [alone]
  apply harvest k K
  let f:=at_ k
  let R:=_root_.OAI.Computability.IntegerMultiplication.Staff.signal k K
  have y (a:I→ℕ)(x:Realizes r a):Realizes R (a ∘ f):=landing _ _ a x
  have m:=floor_ k K
  exact row (k ∘ f) (w ∘ f) (p ∘ f) (q ∘ f) (fun i=>b i.1)
    (y _ P) (y _ D) (y _ Q) (sendRoof k K _ A) _ _ (by
      intro i; have t:= i.2.isLt; change k i.1-(i.2.val+1)+1+i.2.val=k i.1; change i.2.val<k i.1 at t; omega) ((y _ K).minused (m.plus (Realizes.fix 1))) m

end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Crest
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Net Net.Walsh Strip Loom Adic Dusk Grid Axon Finset Code Bits Staff Brief Carry
open Param Halo Morse Scale Echo
variable {I:Type} (n:I→ℕ) (h:∀ i,Season (n i))
variable (b:(i:I)→ℕ→ Cone.G (n i)) -- fix G0
noncomputable abbrev r0 := reach ∘ n
noncomputable abbrev r1 := ell ∘ n
noncomputable abbrev r2 := Scale.F ∘ n
noncomputable abbrev r3 := Scale.W ∘ n
noncomputable abbrev q0 (i:I):=wordB (h i) 0
noncomputable abbrev q1 (i:I):=wordC (h i) 0
noncomputable abbrev β0 (i:I):=Halo.shortBank (b i)
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Alex
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Morse
open Net Net.Walsh Strip Loom Adic Dusk Grid Axon Finset Code Bits
noncomputable section
structure Tone where
  t:ℕ
  w:ℕ
  p:ℕ
  q:Word
  b:ℕ→Grain w
  x:Deck 0 t w
  v:p≤w+1
noncomputable abbrev lone (u:Tone):Order:= ⟨0,u.t,u.w,u.p,u.q,u.b,u.x,u.v⟩
noncomputable abbrev label(i:Order):Bool:=decide (i.k≠0)
noncomputable def g_sons:Order→ List Order
| ⟨0,_,_,_,_,_,_,_⟩=>[]
| ⟨k+1,t,w,p,q,b,x,v⟩=> let i : Lute:=⟨k,t,w,p,q,b,x,v⟩; [child i 0,child i 1]
@[simp] theorem desc (i:Lute):g_sons (played i)=[child i 0, child i 1]:= by cases i; rfl
noncomputable abbrev restS(i:Order):Rows:= bif label i then [] else card i.x
noncomputable abbrev restT(i:Order):Tree:=send (restS i)


noncomputable abbrev dispatch i:= Tree.fork (Task.forest ready (g_sons i)) (restT i)

noncomputable def waveFlag (i:brig): Bool:=Iter.small (([]:Scroll),i.1)
theorem flagE:Easy waveFlag:=by unfold waveFlag;have y:=Iter.small_easy (X:=BlockT) (Y:=BlockT); fun_prop
theorem sign(i:Order):
    waveFlag (prep i)=label i:= by unfold waveFlag prep label Iter.small; simp only [List.length_nil,scroll_len]; congr 1; ext; omega
theorem playedSurj (x:Order)(v:label x=true):
    ∃ i:Lute, played i=x := by
  cases x with
  | mk k t w p q b x z=>
    cases k
    · exact (by contradiction : False).elim
    rename_i k
    exact ⟨⟨k,t,w,p,q,b,x,z⟩, rfl⟩
theorem loneSurj (x:Order)(v:label x=false):
    ∃ i:Tone,lone i=x := by
  cases x with
  | mk k t w p q b x z=>
    cases k
    · exact ⟨⟨t,w,p,q,b,x,z⟩,rfl⟩
    exact (by contradiction : False).elim

noncomputable abbrev yield_(i:Order):mail:= ((g_sons i).map cure,restS i)
theorem yields (i) :
    send (yield_ i) = Tree.fork (Task.forest react (g_sons i)) (restT i) := by
  rw [send_prod]; congr 1
  unfold yield_
  rw [← Task.forest_send]
  simp [Task.forest_map]; rfl
theorem y_zero (i:Tone) :
    post (yield_ (lone i))=cure (lone i) := by
  change card i.x=_
  unfold cure; congr 1; funext v j
  -- prol k=0
  have W : refl_ v=v := by funext t; exact t.elim0
  change i.x v j =i.x (refl_ v) j
  rw [W]

theorem child_s (i:Lute)(u:B):pay (child i u)+pay (child i u) = pay (played i):=by
  unfold pay scale_ child played; dsimp only; rw [pow_succ]; ring
theorem child_p (i:Lute)(u:B):pay (child i u)≤pay (played i):= by have :=child_s i u; omega

noncomputable abbrev song (i:Order):=50*(i.k+1)*pay i
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Sheet
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Bureau Strip Code Param Halo Scale Brief Carry
open Morse Axon Grid Dusk
variable {I:Type}{A:I→Type}
variable (n len wid:I→ℕ)(s:(i:I)→Series (A i))
noncomputable abbrev stepN i := PhaseL (len i)
noncomputable abbrev tendN i:= Series.natural (wid i)
variable (x:(i:I)→A i→ Morse.Deck (len i) (wid i) (Scale.W (n i)))(b:(i:I)→ℕ→Grain (Scale.W (n i))) (q:I→ Bits.Word)
noncomputable abbrev scriptv (i:I) (a:A i)(j:Face (len i))(c:Fin (wid i)):Code.Tree:=send (Dusk.mark (x i a j c))

-- raw grouped triple= rows
noncomputable abbrev prim (i:I)(a:A i):=Morse.card (x i a)
theorem align :
    triple s (stepN len) (tendN wid) (scriptv n len wid x) = stackRun s (fun i a=> send (prim n len wid x i a)) := by
  unfold triple stackRun
  funext i; apply congrArg (stripe _); funext a
  change stripe (PhaseL _) (fun j=>stripe (Series.natural _) (fun c=>send (Dusk.mark (x i a j c))))=_
  have d(k)(f:Fin k→Dusk.Pair): Series.tab (Series.natural k) f=List.ofFn f:=by
    change List.map _ (List.finRange _)=_
    simp [List.finRange,Function.comp_def]
  simp_rw [stripe_eq',d]
  rfl
-- initial packet + geometry grouping
noncomputable abbrev dust := raw s (stepN len) (tendN wid) (scriptv n len wid x)
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Sage
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Bureau Strip Code Param Halo Scale Brief Carry
open Morse Axon Grid Dusk
variable {I:Type}{A:I→Type}
variable (n len wid:I→ℕ)
  (s:(i:I)→Series (A i))
variable (x:(i:I)→A i→ Morse.Deck (len i) (wid i) (Scale.W (n i)))
variable (b:(i:I)→ℕ→Grain (Scale.W (n i))) (q:I→Bits.Word)
theorem rim (n:ℕ): Scale.F n≤Scale.W n+1:=by unfold Scale.F Scale.W; omega
noncomputable abbrev pub (i:I):=Morse.scroll (Scale.F (n i)) (q i) (b i) (len i)
variable {u:I→Tree}

noncomputable section
noncomputable abbrev BOM (i:I)(a:A i):Morse.Order :=
  ⟨len i,wid i,Scale.W (n i),Scale.F (n i),q i,b i,x i a,rim _⟩
noncomputable abbrev certn (i:I)(a:A i):=study (BOM n len wid x b q i a) (x i a)

end
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Equipo
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Moira
open Param Halo Scale Brief Carry Strip Code Cap Echo Cone
open Morse Adic Dusk Axon Earth Grid Bureau Loom
variable {I:Type} (n:I→ℕ) (h:∀ i,Season (n i))
variable (b:(i:I)→ℕ→ Cone.G (n i))
variable (x:(i:I)→Farm (n i))
noncomputable section
noncomputable abbrev poets (i:I):=Psys (n i)
noncomputable abbrev horizon (i:I):=Floorplan (n i)
noncomputable abbrev aX (i:I)(p:primeV (n i))(y:Axon.Face (reach (n i)))(z:dayV (n i)): G (n i) :=
  x i (Halo.uX (h i) p (localE _ y) z)
noncomputable abbrev cX (i:I)(p:Halo.Floor (n i))(z:Axon.Face (ell (n i)))(_ : Fin 1): G (n i):=
  x i (Halo.uX (h i) p.1 p.2 (localE _ z))

noncomputable def art (k:ℕ): Adopt (PhaseL k) (Series.natural (2^k)) where
  cast:= localE k
  route f:= by rw [show (Series.natural _).tab f = List.ofFn f from ?_, ← phase_local]
               change List.map f (List.finRange _)=_
               simp [List.finRange,Function.comp_def]

include h
noncomputable def one_o : Unit≃Fin 1 where
  toFun _:=0
  invFun _:=()
  left_inv _:=rfl
  right_inv _:= Subsingleton.elim _ _
noncomputable def unit_a : Adopt Series.one (Series.natural 1) := ⟨one_o,fun _f=>rfl⟩

noncomputable abbrev toB (i:I):= Halo.Hs (h i) (b i) (x i)
noncomputable abbrev toC (i:I):= Halo.Hl (h i) (b i) (x i)
end
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Bureau_Tour
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Bureau
open Param Halo Scale Brief Strip Code Cap Echo Cone
open Moira Adic Dusk Axon Grid Phase Net
variable {I:Type} (n:I→ℕ) (h:∀ i,Season (n i))
variable (b:(i:I)→ℕ→ Cone.G (n i))
variable (x:(i:I)→Farm (n i))
variable {J A X : Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype A]
variable (v:Series A)

noncomputable def lite (u:Bool)(v:Dusk.Pair):Dusk.Pair:= bif u then (v.1,Dusk.shade v.2) else v
theorem lite_v (u): Easy (lite u) := by
  cases u <;> unfold lite <;> simp only [Bool.cond_true,Bool.cond_false]
  · exact Easy.identity
  have j:=Dusk.shade_easy; fun_prop
theorem lite_r {t : ℕ} (u)(x:G t) :
    lite u (Dusk.mark x)=Dusk.mark (Halo.clime u x):=by
  cases u
  · rfl
  unfold lite Halo.clime; simp only [Bool.cond_true]
  unfold Dusk.mark Halo.jolt
  exact Prod.ext rfl (Dusk.shaded _)
end Bureau

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Straw
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Cap
open Scale Staff Strip Code Carry Brief IntegerMultiplication.Fourier Param
-- use Signed.sums for Figure
variable {I:Type} {r:Regime I}
variable (n:I→ℕ) (u:Realizes r n)
variable (f:(i:I)→Fin (n i)→ℕ)
variable (h:Figure (signal n u) (fun i:Across n=>f i.1 i.2))
include h
theorem lists :
    Figure r (fun i=>∏ j,f i j) ∧ Figure r (fun i=> ∑ j,f i j) := by
  obtain ⟨H,P⟩:=Signed.sums (r:=r) n u (v:=fun i j=> ((f i j):ℤ)) (Signed.up h)
  have e1 (i:I) : (∏ j,((f i j):ℤ)).toNat=∏ j,f i j := by simp only [← Nat.cast_prod,Int.toNat_natCast]
  have e2 (i:I) : (∑ j,((f i j):ℤ)).toNat=∑ j,f i j := by simp only [← Nat.cast_sum,Int.toNat_natCast]
  exact ⟨by simpa only [e1] using P.toNat,by simpa only [e2] using H.toNat⟩
omit h
variable (q:Calendar r n)
variable (a:(i:I)→Direction (n i))
variable (p:Figure r (fun i=>(a i).val))
include q p

omit p in
theorem sur (i:I):
    let s j:= moduli (n i) ((j:Direction (n i)).val)
    Nice s := by
  constructor
  · intro j
    have t: 2 ≤ (budget (n i)) :=
      (lane2 (n i)).trans (Nat.le_self_pow (by decide) _)
    exact t.trans ((q.shines i).budget_ _ j.isLt)
  intro v x h
  exact axis_separation _ v.isLt x.isLt fun e=>h (Fin.ext e)

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Rivulet_Order
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Rivulet
open IntegerMultiplication.Fourier Finset
variable {s t:ℕ}(f:Fin t→ Fin s)
variable [NeZero t] [NeZero s] (h:s≤t)
noncomputable def river (x:Fin t) : Fin s:=⟨floorSample s t x, floor_lt s t x⟩
theorem stead : Monotone (river (s:=s) (t:=t)) :=
  fun _ _ h=> Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
include h
omit [NeZero t] in
theorem rise : StrictMono (pick s t h) := by
  intro i j g
  have e:2*s ≤ 2*t:= by omega
  let d:=2*s
  have p : 0<d := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (NeZero.ne _))
  let a:=2*t*i.val+s
  have t0:i.val+1≤j.val:=g
  have v:a+d≤2*t*j.val+s:= by
    unfold a d; nlinarith [Nat.mul_le_mul_left (2*t) t0]
  change a/d < (2*t*j.val+s)/d
  have W:=Nat.div_le_div_right (c:=d) v
  have b: (a+d)/d=a/d+1:=by
    rw [show a+d=a+d*1 by omega,Nat.add_mul_div_left _ _ p] -- add_mul_div_left a 1 d expects d*1
  omega

-- sets size of fibers via lists. If 3 copies => first third dist.
omit h in
theorem same (v:t≤2*s){x y:Fin t}(_z:x≤y)(e:river (s:=s) x=river y): y.val < x.val+2 := by
  by_contra! d
  let a:=s*x.val
  have u:a+t ≤ s*y.val:=by unfold a; nlinarith [Nat.mul_le_mul_left s d]
  have W:=Nat.div_le_div_right (c:=t) u
  have p:= Nat.pos_of_ne_zero (NeZero.ne t)
  have b : (a+t)/t=a/t+1:=by rw [show a+t=a+t*1 by omega,Nat.add_mul_div_left _ _ p]
  rw [b] at W
  have Z:= congrArg Fin.val e
  change a/t=s*y.val/t at Z
  omega

omit h in
theorem m_f (v:t≤2*s) (i:Fin s):
    many (river (s:=s) (t:=t)) i ≤2 := by
  let f:=river (s:=s) (t:=t)
  change many f i ≤ _
  rw [eN]
  let l := ((plate t).filter (fun j=> f j== i))
  have t0:(l).Pairwise (·<·):=along f i
  have e (x:Fin t)(g:x∈l):f x=i:=by simpa [l] using g
  by_contra! u
  change _<l.length at u
  have p0 : 0<l.length:=by omega
  have p1 : 1<l.length:=by omega
  have d:=List.pairwise_iff_getElem.mp t0
  let x:=l[0]; let y:=l[1]; let z:=l[2]
  have g : x<y:=d _ _ p0 p1 (by omega)
  have m : y<z:=d _ _ p1 u (by omega)
  have V:=same (t:=t) (s:=s) v (lt_trans g m).le (show f x=f z from
    (e x (List.getElem_mem (n:=0) p0)).trans (e z (List.getElem_mem (n:=2) u)).symm)
  have q : x.val<y.val:=g; have b:y.val<z.val:=m
  omega

omit [NeZero t] in
theorem m_p(i:Fin t):
    many (pick s t h) i ≤ 1 := by
  rw [eN]
  let f:=pick s t h
  let l := ((plate s).filter (fun j=> f j== i))
  have t0:(l).Pairwise (·<·):=along f i
  have e (x:Fin s)(g:x∈l):f x=i:=by simpa [l] using g
  by_contra! b
  change _<l.length at b
  have p:0<l.length:=by omega
  let x:=l[0]; let y:=l[1]
  have g:x<y:=List.pairwise_iff_getElem.mp t0 _ _ p b (by omega)
  exact ((rise h).injective.ne (ne_of_lt g)) ((e x (List.getElem_mem (n:=0) p)).trans (e y (List.getElem_mem (n:=1) b)).symm)

-- wrap split : own offset Fin.s. arithmetic lemma use Z.
end Rivulet

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Rivulet_Pass
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Rivulet
open IntegerMultiplication.Fourier Strip Code
variable {s t:ℕ}[NeZero s][NeZero t] (h:s≤t)
variable {X:Type}[Codec X]
-- generic monotonic driver, consume blocks stutter <=2
noncomputable abbrev uneven (s:Tally) (n:ℕ):Bool := Iter.small (s,tally n)
noncomputable def render (x:X×Tally): List X:=
  bif uneven x.2 1 then [] else bif uneven x.2 2 then [x.1] else [x.1,x.1]
@[fun_prop] theorem render_E:Easy (render (X:=X)):= by
  have a(v):Easy (fun s:X×Tally=> uneven s.2 v):= by unfold uneven; exact (Easy.snd.pair (Easy.const _)).compose (Iter.small_easy (X:=Unit) (Y:=Unit))
  have m : Easy (fun v:X×Tally=> [v.1,v.1]) := by fun_prop
  have k : Easy (fun v:X×Tally=> [v.1]) := by fun_prop
  let sel (c:X×Tally→Bool) (f g:X×Tally→List X)(h:Easy c)(y:Easy f)(e:Easy g): Easy (fun i=>bif c i then f i else g i):=(h.pair Easy.identity).compose (Easy.ifst e y)
  exact sel _ _ _ (a _) (Easy.const _) (sel _ _ _ (a _) k m)
omit [Codec X] in
theorem renders (x:X)(n:ℕ)(h:n≤2): render (x,tally n)=List.replicate n x:=by
  interval_cases n <;> rfl
variable (u:X)
noncomputable def narrate (x:List X×List Tally):List X:=(lock render u [] x).flatten
@[fun_prop] theorem narrate_E:Easy (narrate u):=(easy_lock _ render_E u []).compose Easy.flatten
variable (g:Fin t→Fin s)
noncomputable def plan :=List.ofFn (fun i=>tally (many g i))

-- movement
variable (x:Fin t→X) (a:ℤ)
omit [NeZero s] [NeZero t] [Codec X] in
theorem excerpt :
    (List.ofFn x).take s=List.ofFn (cropped h x) := by
  refine List.ext_getElem ?_ (fun i t z=>?_); simp [h]
  simp [cropped]

noncomputable abbrev aroundN (t:Tally)(x:List X) : List X :=
  let u:=cutLists (t,x)
  u.2++u.1
theorem aroundN_E : Easy (fun i:Tally×List X=>aroundN i.1 i.2):=
  let a:=easy_cut Easy.identity (X:=X)
  (a.compose Easy.exchange).compose Easy.append
noncomputable abbrev cy (x:Fin s→X)(v:Fin s) := x (wrap s (rep v+a))
omit [Codec X] in
theorem circ (x:Fin s→X) :
    aroundN (tally (wrap s a).val) (List.ofFn x) = List.ofFn (cy a x) := by
  have p:= (wrap s a).isLt
  have P : (wrap s a).val < (List.ofFn x).length := by simp [p]
  suffices H : (List.ofFn x).rotate ((wrap s a).val)= List.ofFn (cy a x) by
    unfold aroundN cutLists; dsimp only; simpa only [tally_length, List.rotate_eq_drop_append_take_mod,Nat.mod_eq_of_lt P] using H
  apply List.ext_getElem (by simp)
  intro i v w
  have q:i < s:=by simpa using w
  let z:Fin s:=⟨i,q⟩
  rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn]
  unfold cy
  congr 1
  apply Fin.ext
  have j (e): ((wrap s e).val:ℤ)=e%(s:ℤ):=rep_wrap _ _
  simp only [List.length_ofFn]
  change (i+(wrap s a).val)%s=(wrap s ((i:ℤ)+a)).val
  zify
  rw [j,j]; simp [Int.add_emod]
-- maps specs
noncomputable abbrev p0 (v:Fin t): Fin t := ⟨(nextSample v a:Spot s).val,(nextSample v a:Spot s).isLt.trans_le h⟩
noncomputable abbrev p1 (v:Fin t):Fin t :=
  if _e:v.val < s then pick s t h (wrap s ((v.val:ℤ)+a)) else v
-- Header per pass includes t', rep offset achieved raw.
noncomputable abbrev Menu:= Tally × Tally × List Tally
noncomputable abbrev menuA : Menu :=(tally s,tally (wrap s a).val,plan (river (s:=s) (t:=t)))
noncomputable abbrev menuB : Menu :=(tally s,tally (wrap s a).val,plan (pick s t h))
variable {a h}
noncomputable def ferryA (q:List X × Menu): List X :=
  let m:= cutLists (q.2.1,q.1)
  narrate u (aroundN q.2.2.1 m.1, q.2.2.2)
noncomputable def ferryB (q:List X × Menu):List X :=
  let m:=cutLists (q.2.1,q.1)
  aroundN q.2.2.1 (narrate u (q.1,q.2.2.2))++m.2
@[fun_prop] theorem ferryA_E : Easy (ferryA u):=by
  have q : Easy (fun i:Tally×List X=>aroundN i.1 i.2) := aroundN_E
  unfold ferryA; dsimp only
  exact ((((Easy.snd.compose Easy.snd).fstCompose.pair (easy_cut ((Easy.snd.compose Easy.fst).pair Easy.fst)).fstCompose).compose q|>.pair ((Easy.snd.compose Easy.snd).compose Easy.snd)).compose (narrate_E u))
@[fun_prop] theorem ferryB_E : Easy (ferryB u):=by
  have q : Easy (fun i:Tally×List X=>aroundN i.1 i.2) := aroundN_E
  unfold ferryB
  exact ((Easy.snd.sndCompose.fstCompose.pair ((Easy.fst.pair Easy.snd.sndCompose.sndCompose).compose (narrate_E u))).compose q |>.pair (easy_cut (Easy.snd.fstCompose.pair Easy.fst)).sndCompose).compose Easy.append
-- crop append theorem
variable (a h)
include u
include h
omit [NeZero s] [NeZero t] [Codec X] u in
theorem append' (y:Fin s→X) (x:Fin t→X):
    List.ofFn y ++ (List.ofFn x).drop s= List.ofFn (fun v:Fin t=> if e:v.val < s then y ⟨v.val,e⟩ else x v) := by
  refine List.ext_getElem ?_ ?_
  · simp; omega
  intro i hi hj
  by_cases v:i < s
  · simp [List.getElem_append_left,v]
  have w : ¬i<(List.ofFn y).length := by simpa using v
  rw [List.getElem_append_right (Nat.le_of_not_lt w),List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
  simp only [List.length_ofFn,dite_eq_right v]
  congr 2
  omega

end Rivulet

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Rivulet_Menu
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Rivulet
open Param Strip IntegerMultiplication.Fourier Scale Staff Code Brief Carry

-- poly compare variable tally against all gang.
noncomputable abbrev flags (x:Tally×List Tally) :=
    x.2.map (fun a=> decide (x.1.length=a.length))
@[fun_prop] theorem colors_r :
    Poly flags := by
  have Z := Poly.push ([]:Tally) ([]:Tally) (Iter.linked (X:=Unit) (Y:=Unit)).poly
  exact Z

-- count height of true
noncomputable abbrev lik (x:Tally×List Tally):Tally:=
  ruler ((flags x).filter id)
@[fun_prop] theorem lik_r: Poly lik := by
  have M := (colors_r.compose (Poly.filter id Poly.identity)).compose (Easy.ruler Easy.identity).poly
  exact M
theorem priced (x: List ℕ) (i):
    lik (tally i,x.map tally) = tally (List.count i x) := by
  unfold lik flags ruler
  have H: List.map (fun a:Tally=>decide (i=a.length)) (x.map tally)=List.map (fun a=>i==a) x:= by simp [Function.comp_def,← beq_iff_eq]
  -- simple induction
  simp only [tally_length,H]
  clear H
  induction x with
  | nil=>rfl
  | cons a l ih=>
    by_cases h:i=a
    · subst a
      simp only [List.map_cons, List.filter_cons, id, beq_self_eq_true,↓reduceIte,
        List.count_cons_self]; rw [tally_succ]; exact congrArg _ ih
    simp only [List.map_cons,List.filter_cons,id,beq_iff_eq, h, Ne.symm h,↓reduceIte,List.count_cons]
    simpa [h, Ne.symm h] using ih -- maybe
variable {I:Type} {r:Regime I} (s t:I→ℕ)
variable (S:Realizes r s)(T:Realizes r t)
include S T
theorem options (g:(i:I)→Fin (t i)→ Fin (s i))
    (G:Realizes (signal t T) (fun x:Across t=>(g x.1 x.2).val)):
    r.Has (fun i=>plan (g i)) := by
  let A(i:I)(j:Fin (t i)):= tally (g i j).val
  have E:r.Has (fun i=>List.ofFn (A i)):= harvest t T A G
  apply harvest s S
  have H:= sendRoof s S (fun i=>send (List.ofFn (A i))) E
  have U := floor_ s S
  have Y:= Regime.Has.pair (r:=signal s S) (g:=fun i=>tally i.2.val) (f:=fun i=>List.ofFn (A i.1)) U H
  have k (i:I) (j:Fin (s i)):
      lik (tally j.val,List.ofFn (A i))=tally (many (g i) j) := by
    let l:= (List.ofFn (g i))
    have N: List.ofFn (A i)=((l.map Fin.val).map tally):=by unfold A l; simp only [List.map_ofFn]; rfl
    rw [N,priced]
    apply congrArg _
    change List.count _ (l.map Fin.val)=List.count _ l
    induction l with
    | nil=>rfl
    | cons a t IH=>
      by_cases h:a=j
      · subst a; simp [IH]
      · have v:a.val≠j.val:=fun e=>h (Fin.ext e)
        rw [List.map_cons,List.count_cons_of_ne v,List.count_cons_of_ne h]; exact IH
  simp_rw [← k]
  exact Y.thenDo lik_r

variable (o:I→ℤ) [∀ i,NeZero (s i)][∀ i,NeZero (t i)]
    (O:Realizes r (fun i=>(wrap (s i) (o i)).val))(h:∀i,s i≤t i)
include O
theorem shippingA :
    r.Has (fun i=>menuA (s:=s i) (t:=t i) (o i)) := by
  let f i:=river (t:=t i) (s:=s i)
  let a (i:Across t):=i.1
  have Z (p:I→ℕ)(x:Realizes r p):=landing t T p x
  have E : r.Has (fun i=>plan (f i)) := options s t S T f
    (((Z s S).times (floor_ t T)).dividing (Z t T))
  exact Regime.Has.pair (g:=fun i=>tally (s i)) S (Regime.Has.pair (g:=fun i=> tally ((wrap (s i) (o i)).val)) O E)
include h
omit [∀ (i : I), NeZero (t i)] in
theorem shippingB :
    r.Has (fun i=>menuB (h i) (o i)) := by
  let f i:=pick (s i) (t i) (h i)
  have Z (p:I→ℕ)(x:Realizes r p):=landing s S p x
  have E : r.Has (fun i=>plan (f i)):= options t s T S f
    (((((Realizes.fix 2).times (Z t T)).times (floor_ s S)).plus (Z s S)).dividing
      ((Realizes.fix 2).times (Z s S)))
  exact Regime.Has.pair (g:=fun i=>tally (s i)) S (Regime.Has.pair (g:=fun i=> tally ((wrap (s i) (o i)).val)) O E)
end Rivulet

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Rivulet_Market
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Rivulet
open Strip Code Dusk Grid Axon Net Net.Walsh
variable {I:Type}{T:I→Type}(z:(i:I)→Series (T i))(w p:I→ℕ)
variable (x:(i:I)→T i→Grain (w i))(b:(i:I)→ Grain (w i))
noncomputable section
noncomputable abbrev Note := Morse.Seat × Orb
noncomputable abbrev ins (i:I):Note:=((z i).tab (fun v=>Dusk.mark (x i v)),tally (p i),Dusk.mark (b i))
noncomputable abbrev reading (i:I):ℝ:= ((z i).count+1:ℝ)* Grid.cost w i
noncomputable abbrev flavor (i:I):Orb:=(tally (p i),Dusk.mark (b i))
noncomputable abbrev fine (i:I)(a:T i):Grain (w i):=launch (x i a,flavor w p b i)
theorem rated (i) :1 ≤reading z w i:=
  one_le_mul_of_one_le_of_one_le (by simp) (cost_pos ..)
end
end Rivulet

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Larch_Stroke
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Larch
open Param Scale Halo Strip Dims Loom Phase Echo Cap IntegerMultiplication.Fourier
variable {n:ℕ} (h:Season n)
noncomputable abbrev D:= Rack [wall n] (Focn n)
noncomputable abbrev Belt (n:ℕ) := Loom.park (Series.natural (wall n)) [wall n] (t_s _) (Focn n)
noncomputable abbrev CapS :=
  (((Slot.sole (Series.natural (Param.room n))).enter (Belt n)).exit (t_s (wall n))).arrive (cult h)
noncomputable abbrev CapE :=
  ((Slot.sole (Peace n)).enter (((Belt n).split (t_s _)).thenDo (unite (D (n:=n)) [Param.room n]))).arrive (cult h)
variable (x:primeV n)(y:sucV n)(z:dayV n)
theorem near_ne (a:Scouts n):
    near h≠rook a:=fun e=>by have q:=congrArg (@Fin.val (lanes n)) e; change Focn n=a.val at q; have := a.isLt; omega
theorem rear_ne (a:Scouts n):
    rear h≠rook a:=fun e=>by have q:=congrArg (@Fin.val (lanes n)) e; change Focn n+1=a.val at q; have := a.isLt; omega
theorem near_e:near h≠rear h:=fun e=>by have q:=congrArg (@Fin.val (lanes n)) e; change Focn n=Focn n+1 at q; omega

theorem near_j (t:Fin (S (near h))):
    uX h x (Fin.cast (near_s h) t) z= Echo.alter (uX h x y z) (near h) t := by
  refine funext (Halo.cases_ h (fun a=>uX h x _ z a=Echo.alter (uX h x y z) (near h) t a) ?_ ?_ ?_)
  · intro v
    rw [Echo.alter,Function.update_of_ne (near_ne h _).symm]
    apply Fin.ext; change numeral h _ _=numeral h _ _; simp
  · rw [Echo.alter,Function.update_self]
    apply Fin.ext; exact numeralS h _
  rw [Echo.alter,Function.update_of_ne (near_e h).symm]; apply Fin.ext
  change numeral h _ _=numeral h _ _; simp
theorem rear_j (t:Fin (S (rear h))):
    uX h x y (Fin.cast (rear_f h) t)= Echo.alter (uX h x y z) (rear h) t := by
  refine funext (Halo.cases_ h (fun a=>uX h x y _ a=Echo.alter (uX h x y z) (rear h) t a) ?_ ?_ ?_)
  · intro v
    rw [Echo.alter,Function.update_of_ne (rear_ne h _).symm]
    apply Fin.ext; change numeral h _ _=numeral h _ _; simp
  · rw [Echo.alter,Function.update_of_ne (near_e h)]; apply Fin.ext
    change numeral h _ _=numeral h _ _; simp
  rw [Echo.alter,Function.update_self]
  apply Fin.ext; exact numeralR h _

noncomputable def narrow:Vista h (near h) where
  p:=D++[]
  q:= []++[wall n]
  cam:= rail (near_s h).symm (CapS h)
  sees v:=by
    obtain ⟨⟨⟨x,y⟩,z⟩,rfl⟩:= (culture h).surjective v
    rw [lookrail,CapS,Slot.pull]
    rw [show (culture h) ((x,y),z)=uX h x y z from rfl,cult_r]
    rw [Slot.exit_read,Slot.enter_read,Slot.sole_check]
    apply Fin.ext; exact (numeralS h (x,y,z)).symm
  gives v a:=by
    obtain ⟨⟨⟨x,y⟩,z⟩,rfl⟩:= (culture h).surjective v
    rw [feel,CapS]
    apply (cult h).cast.injective
    rw [show culture h ((x,y),z)=uX h x y z from rfl, ← near_j,Slot.endorse,cult_r,cult_r,Slot.exit_alter,Slot.enter_alter,Slot.sole_exchange]
  span_:=by rw [List.append_nil,sizeR]; simp [Dims.room,Halo.near]

noncomputable def last_:Vista h (rear h) where
  p:= (D++[Param.room n])++[]
  q:=[]
  cam:=rail (rear_f h).symm (CapE h)
  sees v:=by
    obtain ⟨⟨⟨x,y⟩,z⟩,rfl⟩:= (culture h).surjective v
    rw [lookrail,CapE,Slot.pull]
    rw [show (culture h) ((x,y),z)=uX h x y z from rfl,cult_r,Slot.enter_read,Slot.sole_check]
    apply Fin.ext; exact (numeralR h (x,y,z)).symm
  gives v a:=by
    obtain ⟨⟨⟨x,y⟩,z⟩,rfl⟩:= (culture h).surjective v
    rw [feel,CapE]
    apply (cult h).cast.injective
    rw [show culture h ((x,y),z)=uX h x y z from rfl, ← rear_j,Slot.endorse,cult_r,cult_r,Slot.enter_alter,Slot.sole_exchange]
  span_:=by rw [List.append_nil,room_cat,sizeR]; simp [Dims.room,Halo.rear]

noncomputable def frame (a:Direction n): Vista h a := Classical.choice
  (Halo.cases_ h (fun a=>Nonempty (Vista h a)) (fun i=>⟨front h i⟩) ⟨narrow h⟩ ⟨last_ h⟩ a)

end Larch

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Well_Mist
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Well
open Bureau Scale Brief Strip Code Param Staff Carry
variable {I:Type}
variable (n:I→ℕ)
variable (r:Regime I)

variable {n r}
  {p q a:I→Tree}
variable {f:I→ℝ}(v:∀ i,1≤f i)
include v
omit v

section sweep
-- pull arbitrary labels
variable {X:Type} (u:X→I)
theorem fetch (h:r.Small p):(r.pull u).Small (p ∘ u) :=
  Task.BT.map h u
end sweep
end Well

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Well_Along
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Well
open Halo Param Scale Brief Strip Code Dims Larch Cap Echo Loom
open Moira Bureau Staff Carry
variable {I:Type}
variable (n:I→ℕ)
variable {r: Regime I}
  (h:(i:I)→Season (n i))
variable (a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
noncomputable section
noncomputable abbrev vv (i:I):=frame (h i) (a i)
noncomputable abbrev prefixL(i:I):= Dims.layout (vv n h a i).p
noncomputable abbrev suffixL(i:I):=Dims.layout (vv n h a i).q
noncomputable abbrev axio(i:I):= Larch.S (a i)
noncomputable abbrev mid_(i:I):= Series.natural (axio n a i)
noncomputable def shine (i:I): Adopt (Halo.walk (h i)) (((prefixL n h a i).cart (mid_ n a i)).cart (suffixL n h a i)) :=
  ((vv n h a i).cam.view).thenDo (Adopt.rotate _ _ _).back

noncomputable abbrev fctor (f:(i:I)→Tri (n i)→Tree)(i:I)(x:Pin (vv n h a i).p)(y:Fin (axio n a i))(z:Pin (vv n h a i).q):Tree:=
  f i ((shine n h a i).cast.symm ((x,y),z))
noncomputable abbrev text (f:(i:I)→Tri (n i)→Tree):= fun i=>stripe (Halo.walk (h i)) (f i)

-- axis license
noncomputable abbrev preC:=ct (prefixL n h a)
noncomputable abbrev endC:=ct (suffixL n h a)
end
end Well

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Well_Stretch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Well
open Halo Param Scale Brief Strip Code Dims Larch Cap Echo Loom
open Moira Bureau Staff Carry
variable {I:Type}{J K:I→Type}
open IntegerMultiplication.Fourier
variable (n:I→ℕ)
variable {r:Regime I}

variable (h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
noncomputable section
noncomputable abbrev bearing (x:(i:I)→Tri (n i)→Tree) :=
  Moira.triple (prefixL n h a) (mid_ n a) (suffixL n h a) (fctor n h a x)
include A
omit A
variable {f:I→ℝ} {p:I→Tree}
-- lookup change proof
noncomputable abbrev keyP(i:I):=Pin (vv n h a i).p
noncomputable abbrev keyQ(i:I):=Pin (vv n h a i).q
noncomputable abbrev memo (i:I)(l:keyP n h a i)(j:Spot (axio n a i))(p:keyQ n h a i):=
  (shine n h a i).cast.symm ((l,j),p)

theorem consistent i x y z:
    memo n h a i x y z (a i)=y:=by
  let f:= vv n h a i
  change _=y
  have m:= f.sees (memo n h a i x y z)
  rw [← m]
  unfold Slot.read
  change (f.cam.view.cast (f.cam.view.cast.symm (x,y,z))).2.1=_
  rw [Equiv.apply_symm_apply]
theorem covering i x y y' z :
    Echo.alter (memo n h a i x y z) (a i) y'=memo n h a i x y' z:=by
  let f:=vv n h a i
  rw [← f.gives]
  apply f.cam.view.cast.injective
  rw [Slot.changed]
  change ((f.cam.view.cast (f.cam.view.cast.symm (x,y,z))).1,y',
    (f.cam.view.cast (f.cam.view.cast.symm (x,y,z))).2.2)=
     f.cam.view.cast (f.cam.view.cast.symm (x,y',z))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end
end Well

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Static
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Dims Code
open Rivulet Dusk Grid Echo Cone Cap Brief Staff
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
  (h:(i:I)→Season (n i))
  (a:(i:I)→Direction (n i))
  (A:Realizes r (fun i=> (a i).val))
variable (σ:(i:I)→Fin (axio n a i)→Fin (axio n a i))
variable (b:(i:I)→Fin (axio n a i)→ Cone.G (n i))
noncomputable abbrev Cue:= Grid.Orb
noncomputable abbrev Menu0:= Rivulet.Menu × List Cue
noncomputable abbrev Story:= List Morse.Seat × Menu0
noncomputable abbrev coupon (i:I)(j:Fin (axio n a i)):Cue:= (tally (Scale.F (n i)),Dusk.mark (b i j))
structure Standards (n:I→ℕ) (a:(i:I)→Direction (n i))
    (σ:(i:I)→Fin (axio n a i)→Fin (axio n a i))(b:(i:I)→Fin (axio n a i)→ Cone.G (n i))
    (m:I→ Rivulet.Menu)(f: List Morse.Seat × Rivulet.Menu→ List Morse.Seat) (r:Regime I):Prop where
  permit : r.Has (fun i=>(m i,List.ofFn (coupon n a b i)))
  room i: Code.size (m i) ≤ 50*(axio n a i)
  proc : Easy f
  tells i (x:Fin (axio n a i)→Morse.Seat):
    f (List.ofFn x,m i)=List.ofFn (x ∘ σ i)

noncomputable section
variable (m:I→Rivulet.Menu) (f:List Morse.Seat × Rivulet.Menu→ List Morse.Seat)
variable (C:Standards n a σ b m f r)
noncomputable abbrev wages i:=(m i,List.ofFn (coupon n a b i))
noncomputable abbrev leftG:=prefixL n h a
noncomputable abbrev rightG:=suffixL n h a
noncomputable abbrev turnG:=mid_ n a
noncomputable abbrev L i:=Pin (vv n h a i).p
noncomputable abbrev U i:=Pin (vv n h a i).q
noncomputable abbrev M i:=Fin (axio n a i)
noncomputable abbrev boundG i := (tax (Scale.W (n i)):ℝ)
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Header
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code
open Rivulet Dusk Grid Echo Cone Cap Brief Staff IntegerMultiplication.Fourier Carry
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
variable (a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (P:Faculty n)(B:P.release n r)
noncomputable abbrev modN(i:I):=modulus (n i) (a i)

-- repeated index access utility
theorem acquire {Y:Type}[Codec Y] (y:Y){k:I→ℕ}(f:(i:I)→Fin (k i)→Y)
    (i:(x:I)→Fin (k x))(t:r.Has fun x=>List.ofFn (f x))(v:Realizes r (fun x=>(i x).val)):
    r.Has (fun x=> f x (i x)) := by
  have h := (Regime.Has.pair t (g:=fun x=>List.ofFn (f x)) (f:=fun x=>Code.tally (i x).val) v).ez (Iter.facile y)
  simpa only [Iter.entry] using h

include A B
theorem startA (x:(i:I)→Spot (axio n a i))(y:(i:I)→Spot (modN n a i))
    (u:Realizes r (fun i=>(x i).val))(v:Realizes r (fun i=>(y i).val)):
    r.Has (fun i=>mark (P.widen i (a i) (x i) (y i))) := by
  have R:= acquire [] (fun i(a:Direction (n i))=>List.ofFn fun j: Spot (criterion (n i) a)=>
    List.ofFn fun k:Spot (modulus (n i) a)=> Dusk.mark (P.widen i a j k)) a B.A A
  exact acquire ([],[]) _ y
    (acquire [] (fun i j=>List.ofFn fun k:Spot (modN n a i)=>mark (P.widen i (a i) j k)) x R u) v

theorem startB (e:Bool)(x y:(i:I)→Spot (modN n a i))
    (u:Realizes r (fun i=>(x i).val))(v:Realizes r (fun i=>(y i).val)):
    r.Has (fun i=>mark (P.narrow e i (a i) (x i) (y i))) :=
  let R:= acquire [] (fun i(a:Direction (n i))=>List.ofFn fun j:Spot (modulus (n i) a)=>List.ofFn
    fun k:Spot (modulus (n i) a)=>mark (P.narrow e i a j k)) a (B.B e) A
  acquire ([],[]) _ y (acquire [] (fun i j=>List.ofFn (fun k=>mark (P.narrow e i (a i) j k)))
    x R u) v
-- lift Faculty naturally
omit A
variable {J:Type} {f:J→I} {r':Regime J}
variable {Y:Type}
noncomputable abbrev daughter (f:J→I) : Faculty (n ∘ f):=
  { widen:=fun j=>P.widen (f j)
    narrow:=fun i j=>P.narrow i (f j)
    bank:=fun j=>P.bank (f j) }
theorem babies (a:∀ p:I→Tree,r.Small p→ r'.Small (p ∘ f)):
    (daughter n P f).release (n ∘ f) r':=
  ⟨a _ B.A,fun i=>a _ (B.B i),a _ B.C⟩
variable (o:I→ℤ)(H:Realizes r (fun i=>(wrap (modN n a i) (o i)).val))
noncomputable abbrev yo (i:I)(k:Fin (modN n a i)):=wrap (modN n a i) (rep k+o i)

omit B in
theorem jump (H:Realizes r (fun i=>(wrap (modN n a i) (o i)).val))
    (D:Realizes r (modN n a))(x:(i:I)→Fin (modN n a i))(v:Realizes r (fun i=>(x i).val)):
    Realizes r (fun i=>(yo n a o i (x i)).val):= by
  have g := (v.plus H).rem D
  have M(i:I):((x i).val+(wrap (modN n a i) (o i)).val)% (modN n a i) =
      (yo n a o i (x i)).val:=by
    zify
    change (rep (x i)+ rep (wrap _ _))%_=rep (wrap _ _)
    rw [rep_wrap,rep_wrap]
    simp [Int.add_emod]
  simp_rw [M] at g; exact g
noncomputable abbrev plane(i:I)(x:Fin (axio n a i)) := yo n a o i (river (s:=modN n a i) x)
noncomputable abbrev strokeA(i:I)(x:Fin (axio n a i)):= P.widen i (a i) x (plane n a o i x)
-- strokeB pad
noncomputable abbrev strokeB(e:Bool)(i:I)(x:Fin (axio n a i)) : G (n i):=
  Echo.hair (s:=modN n a i) (fun v:Fin (modN n a i)=> P.narrow e i (a i) v (yo n a o i v)) x

include A H
noncomputable abbrev rigA i:= List.ofFn (coupon n a (strokeA n a P o) i)
noncomputable abbrev rigB (e:Bool)(i:I):=List.ofFn (coupon n a (strokeB n a P o e) i)
omit H A B
theorem zero (i:I→ℕ)(g:Realizes r i):
    r.Has (fun x=> mark (0:Grain (i x))) := by
  let Z (x):Bits.Word:= Bits.phrase (i x+1) 0
  have t : r.Has Z:= (Figure.natural 0).phrase_ (g.plus (Realizes.fix 1)) (fun _=>by positivity)
  have j (x:I): (Z x,Z x)=Dusk.mark (0:Grain (i x)) := by simp [Z,Dusk.mark,Dusk.trip] -- simp?
  simp_rw [← j]; exact t.pair t
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Step
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

set_option maxHeartbeats 400000
namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Dims Code
open Rivulet Dusk Grid Echo Cone Cap Brief Staff
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
  (h:(i:I)→Season (n i))
  (a:(i:I)→Direction (n i))
  (A:Realizes r (fun i=> (a i).val))
variable (σ:(i:I)→Fin (axio n a i)→Fin (axio n a i))
variable (b:(i:I)→Fin (axio n a i)→ Cone.G (n i))
variable (m:I→Rivulet.Menu) (f:List Morse.Seat × Rivulet.Menu→ List Morse.Seat)
variable (C:Standards n a σ b m f r)

noncomputable section
-- registered packet format correspondence
variable (x:(i:I)→Farm (n i))
noncomputable abbrev loc_ i l y z :=
  x i (memo n h a i l y z)
noncomputable abbrev bill i l j := (rightG n h a i).tab (fun v=>Dusk.mark (loc_ n h a x i l j v))
noncomputable abbrev play i l:= send ((List.ofFn (bill n h a x i l)))
noncomputable abbrev charter (x:(i:I)→Farm (n i))(i:I):= send ∘ Halo.coda (n i) (x i)
theorem spine: bearing n h a (charter n x) = stackRun (leftG n h a) (play n h a x) := by
  unfold stackRun bearing triple play
  funext i; apply congrArg (stripe (leftG n h a i)); funext z
  let t:=turnG n a i
  let q:=rightG n h a i
  let L:= bill n h a x i z
  change stripe t (fun j=>stripe q (fun p=>send (Dusk.mark (loc_ n h a x i z j p)))) = send (List.ofFn L)
  have e(j:M n a i):
      stripe q (fun p=> send (Dusk.mark (loc_ n h a x i z j p)))=send (L j):=stripe_eq' ..
  simp_rw [e,stripe_eq']
  change send (List.map L (List.finRange _))=_
  simp [List.finRange,Function.comp_def]

-- term specification
noncomputable abbrev give (i:I)(g:Fin (axio n a i)→ Cone.G (n i)) (j):=
  Cone.punch (g (σ i j)) (b i j)
noncomputable abbrev grow (i:I) := Echo.street (a i) (give n a σ b i) (x i)
theorem grow_r (i:I)(l)(j:M n a i)(p):
    loc_ n h a (grow n a σ b x) i l j p=
      punch (loc_ n h a x i l (σ i j) p) (b i j):= by
  change give n a σ b i (fun t=> x i (Echo.alter (memo n h a i l j p) (a i) t)) ((memo n h a i l j p) (a i)) = _
  rw [consistent,give,covering]

end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Pawn
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
variable (a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (P:Faculty n)(B:P.release n r)
variable (o:I→ℤ)(H:Realizes r (fun i=>(wrap (modN n a i) (o i)).val))

theorem planCost {s t:ℕ} (x:Fin t→Fin s)(h:∀ i,many x i≤2):
    size (plan x)≤ s*6+1:= by
  let q:=fun i=>Code.tally (many x i)
  have e: List.ofFn q=(Series.natural s).tab q:= by change List.ofFn q=List.map _ (List.finRange _); simp [List.finRange,Function.comp_def]
  unfold Rivulet.plan
  rw [e]
  change (send _).count≤_; rw [← stripe_eq']
  exact (stripe_size _ _ 5 (fun i=>by change size (q _)≤_; unfold q; rw [size_tally,Code.tally_length]; specialize h i; omega)).trans (le_of_eq (by rw [Series.count_natural]))

noncomputable section
variable (h:∀i,Season (n i))
noncomputable abbrev menu0 i:= menuA (s:=modN n a i) (t:=axio n a i) (o i)
include h
theorem health (i:I): axio n a i≤ 2*modN n a i:=
  Param.Margin.far ((h i).margin _ (a i).isLt) (lanes_pos _)
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Grove
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code
open Rivulet Dusk Grid Echo Cone Cap Brief Staff IntegerMultiplication.Fourier
open Finset
variable (L:ℕ)
theorem forge : Finset.image (shift L) univ=rad L:=by
  ext v
  rw [mem_rad,mem_image]; simp only [mem_univ,true_and]
  constructor
  · intro ⟨x,h⟩; have i:=x.isLt; unfold shift Radius at *; omega
  intro ⟨h,q⟩
  refine ⟨⟨(v+L).toNat,?_⟩,?_⟩
  · unfold Radius; omega
  change ((v+L).toNat:ℤ)-(L:ℤ)=v; omega
theorem project {X:Type}[AddCommMonoid X](f:ℤ→X):
    ∑ i∈rad L,f i=∑ i:Fin (Radius L),f (shift L i):=by rw [← forge,sum_image (Function.Injective.injOn (opportunity L))]

variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
variable (a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (w:Faculty n)
variable (h:∀i,Season (n i))
noncomputable section
theorem empty_r (k:ℕ): Grid.aspect (0:Grain k)=0 := by unfold Grid.aspect; ext <;> simp [Grid.lift]
theorem empty_p {n} (x:G n): punch x 0=0:= by
  have g: divA (Scale.F n) (Grid.aspect x * Grid.aspect (0:G n))=0:= by
    rw [empty_r,mul_zero]
    unfold divA; unfold slash; ext <;> simp
  have e:= faithful (Scale.F n) x 0 (show focus (Scale.W n) _ from by rw [g]; unfold focus Grid.tiny; simp)
  change Grid.aspect (punch x 0)=_ at e
  rw [← back (punch x 0),e,g,map_zero]
variable (x:(i:I)→Farm (n i))
noncomputable abbrev briefL (n:ℕ):= (Scale.K n)*(Scale.J n)
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Roses
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier
open Finset
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
variable (h:∀ i,Season (n i))(x y:(i:I)→Farm (n i))
noncomputable abbrev ξ:=LandN n h
noncomputable section
noncomputable abbrev pet (i:I):= (Halo.walk (h i)).tab (coda (n i) (x i))
theorem med(i:I): LandN n h x i=send (pet n h x i):=stripe_eq' ..
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Roll
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier
open Finset
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
variable (h:∀i,Season (n i))
variable (N:I→ℕ)(a:Realizes r N) (f:I→ℝ)(hf:∀ i,1≤f i)
-- orbit over histories, preserve x as separate. generic term
noncomputable abbrev Fx i:= Farm (n i)
noncomputable abbrev Tr i:= Fx n i × Fx n i
noncomputable section
variable (o:(i:I)→Fin (N i)→Fx n i→Fx n i)
noncomputable abbrev Rz i (v:Tr n i):Tree := Tree.fork (flat (h i) v.1) (flat (h i) v.2)
noncomputable abbrev Score (i:I)(j:Fin (N i))(x:Tr n i):Tr n i:= (x.1,o i j x.1+x.2)
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier
open Finset
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
variable (h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (P:Faculty n)(B:P.release n r)
noncomputable section
noncomputable abbrev θA (i:I):= Radius (Scale.L (n i))
noncomputable abbrev θB (i:I):= Radius (briefL (n i))

include A B

noncomputable abbrev costS (i:I):= boundG n i*((θA n i:ℝ)+1)
noncomputable abbrev costB (i:I):=boundG n i*((θB n i:ℝ)+1)
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Compass_Screen
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Compass
open Scale Param Strip Dims Code Halo Olive Echo Brief Bureau Grid Cone Phase Net Dusk
open Well
variable {I:Type}(n:I→ℕ)
variable (h:∀ i,Season (n i))(x y:(i:I)→Farm (n i))
noncomputable abbrev V:=LandN n h
noncomputable section
noncomputable abbrev tip (i:I):Farm (n i):= fun j=>punch (x i j) (y i j)
end
end Compass

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Market
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier
open Finset
variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
variable (h:∀ i,Season (n i))
variable (P:Faculty n)(B:P.release n r)
noncomputable section
noncomputable abbrev g (n:ℕ):ℕ:=4*(lanes n^29+1)
noncomputable abbrev fern(i:I):ℝ:= (g (n i))*Grid.tax (W (n i))
theorem fernP(i): 1≤fern n i:=by
  unfold fern
  have E:1≤ 4*(lanes (n i)^29+1):=by omega
  exact one_le_mul_of_one_le_of_one_le (by unfold g; exact_mod_cast E) (by exact_mod_cast tax_pos ..)
noncomputable abbrev dues i:=fern n i*((lanes (n i):ℝ)+1)
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Compass_Idle
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Compass
open Scale Param Strip Code Halo Olive Echo Brief Bureau Cone Phase Net Dusk
open Well
variable {I:Type}(n:I→ℕ)
variable (h:∀ i,Season (n i))
variable (z:Faculty n)
variable {J A X :Type}
  [Fintype J]
  [DecidableEq J]
  [Fintype A]
  (v:Series A)
variable (x y:(i:I)→Farm (n i))
noncomputable section
noncomputable abbrev organ (i:I):=opera (h i) (z.bank i)
end
end Compass

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Dune_Mask
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Dune
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau Atoll Wave

variable {I:Type}
  (n:I→ℕ)
  {r:Regime I}
  (h:∀ i,Season (n i))
  (a:(i:I)→Direction (n i))
  (A:Realizes r (fun i=> (a i).val))
noncomputable abbrev markL (i:I):=Tri (n i)→Bool
end Dune

end IntegerMultiplication
end Computability
end OAI
end


