-- Prove2me | Definitions.hex_cc.hex_24.Def_OAIQ841OZ009
-- name    : OAIQ841OZ009
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T11:23:06.389947+00:00
-- url     : https://prove2.me/theorems/cc246857-c2c4-56aa-8676-fe08ae5ab845
-- title:
--   Definitions bundle OAIQ841OZ009 of the split of OpenAI, Algebraic independence of odd zeta values
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 330 declarations of OpenAI's Lean: 214 definitions, 18 inductive types or structures, 20 instances and 78 theorems. The definitions and types are `OAI.NumberTheory.Transcendence.Mobile.Layout.Band`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Big`, `OAI.NumberTheory.Transcendence.Mobile.Layout.BlockDeg`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ClockShift.Safe`, `OAI.NumberTheory.Transcendence.Mobile.Layout.CloseDown`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Coeff`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Down`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.Tame`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Lattice`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Lifts`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Lifts.point`, `OAI.NumberTheory.Transcendence.Mobile.Layout.M`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.Approx`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.OpBound`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.cross`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.nudge`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net.Colored`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net.Local`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net.chart`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net.flat`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net.hop`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net.liftPort`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net.move`, `OAI.NumberTheory.Transcendence.Mobile.Layout.PBlock`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.Correct`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.Ideal`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.Simulated`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.Tdr`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.dial`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.encoder`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.gain`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.guesses`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.memoryGain`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.move`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.output`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.perm`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.pick`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.place`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Paths.posLift` and 192 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `Transcendence_Deep_Comonad_Algebra`, `Transcendence_Deep_Comonad_Finite`, `Transcendence_Deep_Et_Loc`, `Transcendence_Deep_Lisse_Affine`, `Transcendence_Deep_Lisse_Basic`, `Transcendence_Deep_Lisse_Near`, `Transcendence_Deep_Lisse_Operations`, `Transcendence_Deep_Lisse_Paths`, `Transcendence_Geo_ModSh_Defs`, `Transcendence_Geo_ModSh_Sections`, `Transcendence_Geo_Topos_Assoc`, `Transcendence_Geo_Topos_Quotient`, `Transcendence_Mobile_Algebra`, `Transcendence_Mobile_Basic`, `Transcendence_Mobile_Carry`, `Transcendence_Mobile_Clock`, `Transcendence_Mobile_Costs`, `Transcendence_Mobile_Endpoint`, `Transcendence_Mobile_Graph`, `Transcendence_Mobile_Ideal`, `Transcendence_Mobile_Machine`, `Transcendence_Mobile_Polynomial`, `Transcendence_Mobile_Scales`, `Transcendence_Mobile_Trail`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_GrammarSpec`, `Transcendence_Tensor_Diagonal_HostCargo`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_Map`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_PhaseASpeed`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_PhaseBSlabs`, `Transcendence_Tensor_Diagonal_SocketCharge`.
--
--   **Imports.** It imports the bundles `OAIQ841OZ003`, `OAIQ841OZ004`, `OAIQ841OZ005` and `OAIQ841OZ006` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ841OZ012`, `OAIQ841OZ013` and `OAIQ841OZ015`; the statements `OAI_NumberTheory_Transcendence_Mobile_Layout_Down_trail_after`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Down.trail_after_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_M_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.M_quota_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_Approx_symm`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.Approx.symm_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_approx`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.approx_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Trail_approx`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Trail.approx_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Trail_wear`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Trail.wear_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Tray_localized_nudge`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Tray.localized_nudge_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Y_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Y_quota_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_alphabet_cost`, `OAI.NumberTheory.Transcendence.Mobile.Layout.alphabet_cost_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_bit_size`, `OAI.NumberTheory.Transcendence.Mobile.Layout.bit_size_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_bits_le_quota`, `OAI_NumberTheory_Transcendence_Mobile_Layout_charge_floor`, `OAI.NumberTheory.Transcendence.Mobile.Layout.charge_floor_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_demo_obstruction`, `OAI.NumberTheory.Transcendence.Mobile.Layout.demo_obstruction_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_2041_1_1778`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1778_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_2041_1_1809`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1809_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_5177_1_935`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_8209_1_2142`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_18`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_18_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_9416_1_28`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_9416_1_28_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_format_Y`, `OAI_NumberTheory_Transcendence_Mobile_Layout_format_aux`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_aux_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_format_sector`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_sector_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_format_volume`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_volume_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_gas_le`, `OAI.NumberTheory.Transcendence.Mobile.Layout.gas_le_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ideal_obstruction`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ideal_obstruction_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_idle_size`, `OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_large`, `OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_one_le_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.one_le_quota_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_prec_nonneg`, `OAI.NumberTheory.Transcendence.Mobile.Layout.prec_nonneg_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_precision_room`, `OAI.NumberTheory.Transcendence.Mobile.Layout.precision_room_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_sectors_quota`, `OAI.NumberTheory.Transcendence.Mobile.Layout.sectors_quota_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_setup_valid`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Small_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_digits_sign`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.digits_sign_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_verifier_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier_fast_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Loom_exists_soup`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.exists_soup_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_PatchImpliesCompression_assembled`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assembled_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_Stage_obtain_stage` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage_s841`; the proofs of `OAI_NumberTheory_Transcendence_Curves_Cover_FrameSheets_assembled`, `OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheets.assembled_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Down_trail_after`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Down.trail_after_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_Approx_symm`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.Approx.symm_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_approx`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.approx_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Trail_approx`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Trail.approx_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Trail_wear`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Trail.wear_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_Tray_localized_nudge`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Tray.localized_nudge_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_2041_1_1778`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1778_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ec99905_2041_1_1809`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ec99905_2041_1_1809_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale`, `OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_format_Y`, `OAI_NumberTheory_Transcendence_Mobile_Layout_format_aux`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_aux_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_format_volume`, `OAI.NumberTheory.Transcendence.Mobile.Layout.format_volume_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_idle_size`, `OAI.NumberTheory.Transcendence.Mobile.Layout.idle_size_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_large`, `OAI.NumberTheory.Transcendence.Mobile.Layout.large_s841`, `OAI_NumberTheory_Transcendence_Mobile_Layout_setup_valid`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Bus_Small_fast`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_CrossingImpliesPatch_assembled`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CrossingImpliesPatch.assembled_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_Cargo_test`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_digits_sign`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.digits_sign_s841`, `OAI_NumberTheory_Transcendence_Tensor_Diagonal_Loom_exists_soup` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Loom.exists_soup_s841`.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Fin
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Elements
import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TotallySplit
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Definitions.hex_cb.hex_d3.Def_OAIQ841OZ003
import Definitions.hex_e4.hex_e9.Def_OAIQ841OZ004
import Definitions.hex_b6.hex_5f.Def_OAIQ841OZ005
import Definitions.hex_a2.hex_a3.Def_OAIQ841OZ006

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Comonad_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra structures on Godement germs

The Godement comonad operates on algebraic structures. This file gives
instances for rings, modules and some related structures.

Only *germ scalars* get module instances. For constant scalars one may
restrict along the map into germ scalars (not an instance: these can
overlap when constant scalars happen to be a germ type themselves).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Site.G

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {R : S.pt → Type*}
variable {U : S.Obj} {p : S.pt}

instance instMonoidWithZero [∀ q, MonoidWithZero (A q)] : MonoidWithZero (G A p) where

instance instNonUnitalSemiring [∀ q, NonUnitalSemiring (A q)] : NonUnitalSemiring (G A p) where

instance instSemiring [∀ q, Semiring (A q)] : Semiring (G A p) where

instance instNonUnitalNonAssocRing [∀ q, NonUnitalNonAssocRing (A q)] : NonUnitalNonAssocRing (G A p) where

instance instNonUnitalRing [∀ q, NonUnitalRing (A q)] : NonUnitalRing (G A p) where

instance instCommMonoidWithZero [∀ q, CommMonoidWithZero (A q)] : CommMonoidWithZero (G A p) where

instance instCommSemiring [∀ q, CommSemiring (A q)] : CommSemiring (G A p) where

/-! ## Maps -/

/-! ## Additive sheaves -/

end OAI.NumberTheory.Transcendence.Site.G
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Comonad_Finite
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.refl_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trAdd_toEquiv _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_symm _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite products and predicates
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets
open Site (G)
open CategoryTheory

variable {S : Site} {A : S.pt → Type*} {B : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B}
variable {P Q : ∀ p, A p → Prop}

/-- A predicate on the stalks defines a subsheaf. -/
def Open (a : Sheets A) (P : ∀ p, A p → Prop) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s : S.Fam A U⦄, a.Good s → ∀ ⦃p : S.pt⦄ (x : S.ptOver U p),
    P p (s p x) → ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U),
      S.map i p y = x ∧ ∀ q z, P q (s q (S.map i q z))

theorem Open.congr (hp : a.Open P) (e : ∀ p x, P p x ↔ Q p x) : a.Open Q :=
  show a.Open Q from (show P = Q from funext fun p => funext fun x => propext (e p x)) ▸ hp

/-- Sheaf induced on a family by an injection with open range. -/
def induceOpen (a : Sheets A) (i : ∀ p, B p → A p)
    (hi : ∀ p, Function.Injective (i p))
    (ho : a.Open (fun p y => ∃ x, i p x = y)) : Sheets B where
  Good s := a.Good (fun p x => i p (s p x))
  res f _ hs := a.res f hs
  locality h := a.locality h
  exists_good := by
    intro p x
    obtain ⟨U, u, s, hs, e⟩ := a.exists_good (i p x)
    obtain ⟨V, v, j, rfl, h⟩ := ho hs u ⟨x, e.symm⟩
    obtain ⟨t, ht⟩ := Classical.axiom_of_choice (fun q => Classical.axiom_of_choice (h q))
    refine ⟨V, v, t, ?_, hi p ((ht ..).trans e)⟩
    exact (hs.res j).congr (fun q y => (ht q y).symm)
  local_eq hs ht p x h := by
    obtain ⟨V, v, j, e, f⟩ := a.local_eq hs ht x (congrArg (i p) h)
    exact ⟨V, v, j, e, fun q y => hi q (f q y)⟩

def Open.sub (hp : a.Open P) : Sheets (fun p => Subtype (P p)) :=
  a.induceOpen (fun _ => Subtype.val) (fun _ => Subtype.val_injective)
    (hp.congr (by simp))

end OAI.NumberTheory.Transcendence.Sheets
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Et_Loc
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.OverPoint.instEtaleTransBasis _root_.OAI.NumberTheory.Transcendence.OverPoint.instFlatLocMap _root_.OAI.NumberTheory.Transcendence.OverPoint.instFlatProj _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Strict localization at a geometric point

For `x : X.GeomPt`:

* `x.O` is a strictly henselian ring, with local map
  `x.val : x.O →+* x.Ω`.
* `x.locMap : x.loc ⟶ X` is the structure morphism, where
  `x.loc` is an abbreviation for `Sp x.O`.
* `x.locPt : x.loc.GeomPt` is the canonical lift of x
  (see also `x.locLift`).
* `x.mapLoc f : x.loc ⟶ (x.push f).loc` for scheme maps f;
  an isomorphism if f is étale.
* `t.span : x.loc ⟶ Y` extends any lift t of x along an
  étale morphism `Y ⟶ X`.

See `factor_loc` and `loc_ext` for the universal property
of the strict localization; see also `cone_exists` and
`proj_ext` (limit of the neighborhood tower).
-/

noncomputable section
open CategoryTheory Limits AlgebraicGeometry

section
namespace OAI.NumberTheory.Transcendence

variable {X Y Z T : Scheme.{0}} {K : Type} [Field K]

namespace OverPoint

variable (x : X.GeomPt)

variable (f : X ⟶ Y)

variable {x f}

variable (x f)

instance instIsLocalHomOPushSchemeEtFieldRingHomMapO : IsLocalHom (x.mapO f) where
  map_nonunit a h := IsUnit.of_map (x.push f).val _ (by rw [← x.val_mapO]; exact h.map _)

end OverPoint
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local systems and the finite path groupoid

In the concrete points-and-sheets model of sheaves,
* `Sheets.IsLocal` says that a sheaf is a local system, i.e. locally constant.
* `Sheets.Lisse` requires in addition that the fibers are finite.
* `Site.FPath` uses these finite local systems, giving the profinite fundamental groupoid.

These notions are used both for topological spaces and for small étale sites,
e.g. in the étale–Betti comparison for suitable families over a curve
(moving the reader/writer data in paper 1).
-/

section

noncomputable section

universe u

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site.{u}} {A : S.pt → Type*} {B : S.pt → Type*}
  {a : Sheets A} {b : Sheets B}

namespace Site

/-- Clopen predicate on a site's points. -/
def Clopen (S : Site) (P : S.pt → Prop) : Prop :=
  ∀ p, ∃ (U : S.Obj) (_ : S.ptOver U p), ∀ q, S.ptOver U q → (P p ↔ P q)

/-- Site with no nontrivial clopens. -/
def Preconnected (S : Site) : Prop :=
  ∀ ⦃P⦄, S.Clopen P → ∀ p q, (P p ↔ P q)

end Site

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Near
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.refl_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.symm_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trAdd_toEquiv _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.tr_trans _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trans_symm _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite refinements and products

Refinement lemmas for concrete sites, including working "near" a chart point.
Finite products of sheaves in the concrete model.
-/

section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

namespace Site

theorem refine_family (S : Site) {ι : Type*} [Finite ι] {U : ι → S.Obj} {p : S.pt}
    (x : ∀ i, S.ptOver (U i) p) :
    ∃ V y, ∃ f : ∀ i, V ⟶ U i, ∀ i, S.map (f i) p y = x i := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ t : Finset ι, ∃ V y, ∀ i ∈ t, ∃ f : V ⟶ U i, S.map f p y = x i by
    obtain ⟨V, y, h⟩ := h Finset.univ
    exact ⟨V, y, Classical.skolem.mp (fun i => h i (Finset.mem_univ i))⟩
  intro t
  induction t using Finset.induction with
  | empty => simpa using S.inhabited p
  | @insert i _ _ ih =>
    obtain ⟨V, y, h⟩ := ih
    obtain ⟨W, z, g, f, hg, rfl⟩ := S.refine_pair (x i) y
    refine ⟨W, z, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨g, hg⟩
    obtain ⟨k, hk⟩ := h j hj
    exact ⟨f ≫ k, by simpa⟩

variable {S : Site} {p : S.pt} {U V : S.Obj}

namespace Near

variable {x : S.ptOver U p} {P Q : ∀ q, S.ptOver U q → Prop}

theorem of_forall (h : ∀ q z, P q z) : Near x P :=
  ⟨U, x, 𝟙 _, by simp, fun _ _ => h ..⟩

theorem all {ι : Type*} [Finite ι] {P : ι → ∀ q, S.ptOver U q → Prop}
    (hp : ∀ i, Near x (P i)) : Near x (fun q z => ∀ i, P i q z) := by
  classical
  cases nonempty_fintype ι
  suffices h : ∀ s : Finset ι, Near x (fun q z => ∀ i ∈ s, P i q z) by simpa using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact of_forall (by simp)
  | @insert i _ _ ih => simpa using (hp i).and ih

end Near
end Site
namespace Sheets

variable {S : Site} {U : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}
  {C : S.pt → Type*} {c : Sheets C}

instance instAdditiveProdProd [∀ p, AddCommGroup (A p)] [∀ p, AddCommGroup (B p)] [a.Additive] [b.Additive] :
    (a.prod b).Additive where
  zero _ := ⟨a.good_zero _, b.good_zero _⟩
  add _ _ _ h g := ⟨h.1.add g.1, h.2.add g.2⟩
  neg _ _ h := ⟨h.1.neg, h.2.neg⟩

variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*}

/-- Finite product. -/
def pi (d : ∀ i, Sheets (D i)) : Sheets (fun p => ∀ i, D i p) where
  Good s := ∀ i, (d i).Good (fun p x => s p x i)
  res f _ h i := (h i).res f
  locality h i := (d i).locality fun p x => by
    obtain ⟨_, _, _, e, g⟩ := h p x
    exact ⟨_, _, _, e, g i⟩
  exists_good {p} v := by
    choose U x s hs e using fun i => (d i).exists_good (v i)
    obtain ⟨V, y, f, h⟩ := S.refine_family x
    exact ⟨V, y, fun q z i => s i q (S.map (f i) q z), fun i => (hs i).res _,
      funext fun i => by simp only [h, e]⟩
  local_eq hs ht _ _ e :=
    Site.Near.mono (Site.Near.all fun i => (hs i).near_eq (ht i) (congr_fun e i))
      fun _ _ h => funext h

instance instAdditiveForallPi {d : ∀ i, Sheets (D i)} [∀ i p, AddCommGroup (D i p)] [∀ i, (d i).Additive] :
    (pi d).Additive where
  zero _ i := (d i).good_zero _
  add _ _ _ h g i := (h i).add (g i)
  neg _ _ h i := (h i).neg

end Sheets

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Operations
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.PathAction.act_ofSheaf _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverSite.map_pt _root_.OAI.NumberTheory.Transcendence.OverSite.square_app _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.IsLocal.trAdd_toEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.IsLocal.tr_refl _root_.OAI.NumberTheory.Transcendence.Sheets.IsLocal.tr_symm _root_.OAI.NumberTheory.Transcendence.Sheets.IsLocal.tr_trans _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.coactAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.coact_add _root_.OAI.NumberTheory.Transcendence.Sheets.coact_const _root_.OAI.NumberTheory.Transcendence.Sheets.coact_neg _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoact _root_.OAI.NumberTheory.Transcendence.Sheets.coact_ofCoalgebra _root_.OAI.NumberTheory.Transcendence.Sheets.coact_sub _root_.OAI.NumberTheory.Transcendence.Sheets.coact_zero _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.extract_coact _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Site.G.coact_sheets _root_.OAI.NumberTheory.Transcendence.Site.G.dupRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.dup_germ _root_.OAI.NumberTheory.Transcendence.Site.G.dup_global _root_.OAI.NumberTheory.Transcendence.Site.G.dup_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.dup_smul _root_.OAI.NumberTheory.Transcendence.Site.G.extractRingHom_apply _root_.OAI.NumberTheory.Transcendence.Site.G.extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.extract_germ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_global _root_.OAI.NumberTheory.Transcendence.Site.G.extract_intCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map _root_.OAI.NumberTheory.Transcendence.Site.G.extract_map₂ _root_.OAI.NumberTheory.Transcendence.Site.G.extract_natCast _root_.OAI.NumberTheory.Transcendence.Site.G.extract_smul _root_.OAI.NumberTheory.Transcendence.Site.G.lift_germ _root_.OAI.NumberTheory.Transcendence.Site.G.mapRingHom_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_extract_dup _root_.OAI.NumberTheory.Transcendence.Site.G.map_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map_global _root_.OAI.NumberTheory.Transcendence.Site.G.map_id _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_germ _root_.OAI.NumberTheory.Transcendence.Site.G.map₂_global _root_.OAI.NumberTheory.Transcendence.Site.G.pair_germ _root_.OAI.NumberTheory.Transcendence.Site.G.skyEquiv_apply _root_.OAI.NumberTheory.Transcendence.Site.coact_chart _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local systems: operations and functoriality

Products, pullbacks, and the induced operations on finite paths.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

variable {S : Site} {U V : S.Obj}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
  {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {ι : Type*} [Finite ι] {D : ι → S.pt → Type*} {d : ∀ i, Sheets (D i)}
variable {I : Type*} {J : Type*}
variable {R : Site}

namespace Sheets

theorem isLocal_const (S : Site) (I : Type*) : (const S I).IsLocal := by
  intro p
  obtain ⟨U, x⟩ := S.inhabited p
  exact ⟨U, x.some, fun _ _ => .refl I, fun i => global_const S i U⟩

theorem lisse_const (S : Site) (I : Type*) [Finite I] : (const S I).Lisse :=
  ⟨isLocal_const _ _, fun _ => inferInstance⟩

def Frame.pi {M : ι → Type*} (e : ∀ i, (d i).Frame U (M i)) :
    (pi d).Frame U (∀ i, M i) where
  equiv p x := Equiv.piCongrRight fun i => e i p x
  good m i := (e i).good (m i)

theorem family_frame (hd : ∀ i, (d i).IsLocal) (p : S.pt) :
    ∃ (U : S.Obj) (x : S.ptOver U p) (e : ∀ i, (d i).Frame U (D i p)),
      ∀ i, e i p x = .refl _ := by
  choose V y e he using fun i => (hd i).frame p
  obtain ⟨U, x, f, h⟩ := S.refine_family y
  exact ⟨U, x, fun i => (e i).res (f i), fun i => by simp [Frame.res, h, he]⟩

theorem IsLocal.pi (hd : ∀ i, (d i).IsLocal) : (pi d).IsLocal :=
  of_frames fun p => let ⟨_, x, e, _⟩ := family_frame hd p; ⟨_, x, _, ⟨.pi e⟩⟩

theorem Lisse.pi (hd : ∀ i, (d i).Lisse) : (pi d).Lisse where
  isLocal := IsLocal.pi fun i => (hd i).isLocal
  finite p := have := fun i => (hd i).finite p; inferInstance

def Frame.pull (e : a.Frame U I) (f : Geom R S) {V : R.Obj} (u : (f.over U).Sec V) :
    (f.pullSheets a).Frame V I where
  equiv p x := e (f p) (u p x)
  good i := f.pull_good u.good (e.good i)

end Sheets

end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Topos_Quotient
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quotient sheaves

Descent of morphisms/operations along surjections. Construction of a quotient
sheaf, given stalkwise quotient maps whose kernel pairs are open.
-/

section

namespace OAI.NumberTheory.Transcendence.Sheets

open CategoryTheory

variable {S : Site}
variable {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
variable {A' : S.pt → Type*} {B' : S.pt → Type*}
variable {a : Sheets A} {b : Sheets B} {c : Sheets C}
variable {a' : Sheets A'} {b' : Sheets B'}
variable {f : ∀ p, A p → B p}

/-- Kernel pair open: sections agreeing at one point under `f` agree locally under `f`. -/
def KernelPairOpen (a : Sheets A) (f : ∀ p, A p → B p) : Prop :=
  ∀ ⦃U : S.Obj⦄ ⦃s t : S.Fam A U⦄, a.Good s → a.Good t →
    ∀ ⦃p : S.pt⦄ (x : S.ptOver U p), f p (s p x) = f p (t p x) →
      ∃ (V : S.Obj) (y : S.ptOver V p) (i : V ⟶ U), S.map i p y = x ∧
        ∀ q z, f q (s q (S.map i q z)) = f q (t q (S.map i q z))

def quotientBasis (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) :
    Basis B where
  Basic {U} s := ∃ t : S.Fam A U, a.Good t ∧ s = fun p x => f p (t p x)
  res := by
    rintro _ _ i _ ⟨_, ht, rfl⟩
    exact ⟨_, ht.res i, rfl⟩
  exists_basic {p} v := by
    obtain ⟨w, rfl⟩ := hsurj p v
    obtain ⟨U, x, t, ht, rfl⟩ := a.exists_good w
    exact ⟨U, x, _, ⟨_, ht, rfl⟩, rfl⟩
  local_eq := by rintro _ _ _ ⟨_, hs, rfl⟩ ⟨_, ht, rfl⟩; exact fun x => hf hs ht x

/-- Give a stalkwise quotient its sheaf structure. -/
def quotient (a : Sheets A) (f : ∀ p, A p → B p)
    (hf : a.KernelPairOpen f) (hsurj : ∀ p, Function.Surjective (f p)) : Sheets B :=
  (a.quotientBasis f hf hsurj).generate

end OAI.NumberTheory.Transcendence.Sheets
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Paths
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instDiscreteTopologyTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of finite paths; local realization on frames

Finite paths are choices of equivalences on finite local systems,
subject to naturality constraints. We give them their profinite topology.
The key existence lemma is that frames on sufficiently fine charts can
be realized simultaneously on any finite set of tests by actual paths.
For simplicity we prove the version for a preconnected site.

Hence Galois theory on a preconnected site:
* finite paths exist (`nonempty`);
* monodromy fully faithful (`exists_map`, `map_unique`);
* every continuous finite action realized (`realize`, `realize_tr`);
* separation of closed subgroups by fixed vectors (`mem_closure_of_fixed`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Topology

variable {S : Site} {p q r : S.pt}

namespace Site

namespace FPath

attribute [local instance] OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpaceEquivFin
attribute [local instance] OAI.NumberTheory.Transcendence.Site.FPath.instDiscreteTopologyEquivFin
instance instCompactSpace : CompactSpace (S.FPath p q) := closedEmbedding_test.compactSpace
instance instT2Space : T2Space (S.FPath p q) := closedEmbedding_test.isEmbedding.t2Space

open Sheets


/-- A family of paths around p. -/
structure Web (p : S.pt) where
  U : S.Obj
  x : S.ptOver U p
  path (q : S.pt) (y : S.ptOver U q) : S.FPath p q
  here : path p x = .refl p

variable {A : S.pt → Type*} {B : S.pt → Type*} {a : Sheets A} {b : Sheets B}

def Web.Frames (w : Web p) (ha : a.Lisse) :=
  ∀ i, a.Good (fun q y => (w.path q y).tr ha i)

end FPath
end Site
end OAI.NumberTheory.Transcendence
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Deep_Lisse_Affine
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instMonoHomOsPtOs _root_.OAI.NumberTheory.Transcendence.Curves.ArithmeticBridge.Pair.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.instIsCofiltered _root_.OAI.NumberTheory.Transcendence.OverPoint.SmallAtlas.Nbhd.instSmallCategory _root_.OAI.NumberTheory.Transcendence.OverPoint.instCommRingO _root_.OAI.NumberTheory.Transcendence.OverPoint.instEtaleTransBasis _root_.OAI.NumberTheory.Transcendence.OverPoint.instFlatLocMap _root_.OAI.NumberTheory.Transcendence.OverPoint.instFlatProj _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsIsoSchemeMapLoc _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsIsoSchemeMapLocTo _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOPushSchemeEtFieldRingHomMapO _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOsCenterORingHomOfOs _root_.OAI.NumberTheory.Transcendence.OverPoint.instIsLocalHomOΩRingHomVal _root_.OAI.NumberTheory.Transcendence.OverPoint.instNonemptyAffineBasis _root_.OAI.NumberTheory.Transcendence.OverPoint.instStrictHenselianO _root_.OAI.NumberTheory.Transcendence.OverPoint.instStrictUniqueLiftLocMap _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Sol.instPlotsComplex _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat _root_.OAI.NumberTheory.Transcendence.OverPoint.instDirectedSystemIdxBasisRingCoeRingHomStageMap
attribute [-simp] _root_.AlgebraicGeometry.Scheme.Hom.eval_spCoord _root_.AlgebraicGeometry.Scheme.pt.evalΓ_adj _root_.AlgebraicGeometry.Scheme.pt.evalΓ_global _root_.AlgebraicGeometry.Sp.adj_comp_map _root_.AlgebraicGeometry.Sp.adj_id _root_.AlgebraicGeometry.Sp.adj_map _root_.AlgebraicGeometry.Sp.adj_symm_appTop _root_.AlgebraicGeometry.Sp.adj_toSpecΓ _root_.AlgebraicGeometry.Sp.appTop_map_global _root_.AlgebraicGeometry.Sp.eval_raw _root_.AlgebraicGeometry.Sp.global_symm_appTop_map _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arc.Family.pullFiber_label _root_.OAI.NumberTheory.Transcendence.Arc.Family.tag_label _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.label_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.pullFiber_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.FrameSheet.tag_label_symm _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSolEq_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_apply _root_.OAI.NumberTheory.Transcendence.Curves.Cover.fiberOfSol_symm_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.point_apply _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_refl _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_symm _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.tr_trans _root_.OAI.NumberTheory.Transcendence.Curves.HdR.formIntegral_apply _root_.OAI.NumberTheory.Transcendence.Curves.HdR.integral_classOf _root_.OAI.NumberTheory.Transcendence.Curves.Line.baseEval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.coe_solEquiv _root_.OAI.NumberTheory.Transcendence.Curves.Line.eval_t _root_.OAI.NumberTheory.Transcendence.Curves.Line.subst_t _root_.OAI.NumberTheory.Transcendence.Curves.Projection.z_restrict _root_.OAI.NumberTheory.Transcendence.Curves.holMat_cast _root_.OAI.NumberTheory.Transcendence.Curves.holMat_refl _root_.OAI.NumberTheory.Transcendence.Curves.holMat_symm _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.cast _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.nil _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.single_d _root_.OAI.NumberTheory.Transcendence.Curves.regularWord.slot_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.add_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.neg_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.nsmul_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.sub_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zero_app _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.zsmul_app _root_.OAI.NumberTheory.Transcendence.EtO.globalEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtO.secEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtRoot.lift_root _root_.OAI.NumberTheory.Transcendence.EtSite.chartEquiv_apply _root_.OAI.NumberTheory.Transcendence.EtSite.ev_apply _root_.OAI.NumberTheory.Transcendence.EtSite.map_pt _root_.OAI.NumberTheory.Transcendence.EtSite.res_apply _root_.OAI.NumberTheory.Transcendence.EtSite.tensor_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_apply _root_.OAI.NumberTheory.Transcendence.IsChange.sol_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.add_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.neg_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.sub_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.zero_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.id_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.postcomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.precomp_stalk _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.ModSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.ModSh.eval_apply _root_.OAI.NumberTheory.Transcendence.ModSh.pre_apply _root_.OAI.NumberTheory.Transcendence.ModSh.res_apply _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.downO_germ _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.germ_appTop _root_.OAI.NumberTheory.Transcendence.OverPoint.Lift.support_spanPt _root_.OAI.NumberTheory.Transcendence.OverPoint.center_locPt _root_.OAI.NumberTheory.Transcendence.OverPoint.mapLocTo_id _root_.OAI.NumberTheory.Transcendence.OverPoint.ofStage_stageMap _root_.OAI.NumberTheory.Transcendence.OverPoint.push_locPt _root_.OAI.NumberTheory.Transcendence.OverPoint.push_mapLoc _root_.OAI.NumberTheory.Transcendence.OverPoint.push_mapLocTo _root_.OAI.NumberTheory.Transcendence.OverPoint.spMap_mapO _root_.OAI.NumberTheory.Transcendence.OverPoint.spMap_stageMap _root_.OAI.NumberTheory.Transcendence.OverPoint.span_locLift _root_.OAI.NumberTheory.Transcendence.OverPoint.span_proj _root_.OAI.NumberTheory.Transcendence.OverPoint.support_locPoint _root_.OAI.NumberTheory.Transcendence.OverPoint.val_mapO _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.over_symm_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.refl_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.symm_symm _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.toHom_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Equiv.trans_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_id _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.comp_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_comp _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.id_stalk _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.comp_rawMap_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.id_rawMap _root_.OAI.NumberTheory.Transcendence.RingSh.Map.over_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sec_apply _root_.OAI.NumberTheory.Transcendence.RingSh.Map.sections_apply _root_.OAI.NumberTheory.Transcendence.RingSh.eval_apply _root_.OAI.NumberTheory.Transcendence.RingSh.pre_apply _root_.OAI.NumberTheory.Transcendence.RingSh.res_apply _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_add _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_of_mem _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.extend_zero _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.intCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.mul_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.natCast_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.one_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pow_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.pullOpen_app _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.smul_app _root_.OAI.NumberTheory.Transcendence.Sheets.RegOn.sec_app _root_.OAI.NumberTheory.Transcendence.Sheets.extendAddHom_apply _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_app _root_.OAI.NumberTheory.Transcendence.Sheets.secEquivOnSet_symm_app _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_refl _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_symm _root_.OAI.NumberTheory.Transcendence.Site.FPath.trSol_trans _root_.OAI.NumberTheory.Transcendence.Sol.Conj.conj _root_.OAI.NumberTheory.Transcendence.Sol.IsSplitting.basis_apply _root_.OAI.NumberTheory.Transcendence.Sol.coe_restrictC _root_.OAI.NumberTheory.Transcendence.Sol.conj_apply _root_.OAI.NumberTheory.Transcendence.Sol.evalMap_apply _root_.OAI.NumberTheory.Transcendence.Sol.extend_apply _root_.OAI.NumberTheory.Transcendence.Sol.liftAway_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_apply _root_.OAI.NumberTheory.Transcendence.Sol.ofPt_pt _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialEquiv_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_apply _root_.OAI.NumberTheory.Transcendence.Sol.polynomialHomeo_symm_apply _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_apply_val _root_.OAI.NumberTheory.Transcendence.Sol.ptHomeo_symm_apply_apply _root_.OAI.NumberTheory.Transcendence.Sol.pt_map _root_.OAI.NumberTheory.Transcendence.Sol.pt_ofPt _root_.OAI.NumberTheory.Transcendence.Sol.pt_ptHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_apply _root_.OAI.NumberTheory.Transcendence.Sol.restrict_awayHomeo_symm _root_.OAI.NumberTheory.Transcendence.Sol.restrict_liftAway _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_left _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_comp_right _root_.OAI.NumberTheory.Transcendence.Sol.tensorLift_tmul _root_.OAI.NumberTheory.Transcendence.Sol.toRingHom_pt _root_.OAI.NumberTheory.Transcendence.Sol.val_awayHomeo _root_.OAI.NumberTheory.Transcendence.TopSite.map_pt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Lisse sheaves on the small étale site

Here we represent finite local systems over a connected affine scheme by
finite étale algebras (`Sheets.Lisse.represent`); conversely every finite
étale algebra gives a finite local system (`EtSite.lisse_sol`). We develop
the notation for affine charts (`EtSite.affine`) and frames thereon.

For the related full faithfulness / Yoneda statements see also the APIs
on the étale site (`OAI.NumberTheory.Transcendence.Deep.Et`).

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry TensorProduct

variable {X : Scheme.{0}}
variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]

open OverPoint

variable {I : Type} [Finite I] {D : I → Type} [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]

namespace Sheets

open EtSite
attribute [local instance] sp_etale

variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}
variable [Algebra R S] [Algebra.Etale R S] [Algebra R A] [Algebra.Etale R A]

variable {s t : ∀ x : (Sp R).GeomPt, Sol x.rv S → M x}

variable [∀ i, Algebra.Etale R (D i)]

theorem AffGood.pi {v : ∀ x : (Sp R).GeomPt, Sol x.rv (∀ i, D i) → M x}
    (h : ∀ i, a.AffGood (fun x u => v x (u.comp (Pi.evalAlgHom R D i)))) :
    a.AffGood v := by
  apply a.locality
  intro x w
  obtain ⟨⟨i, u⟩, eq⟩ := Sol.pi_bijective.surjective (x.liftSol w)
  obtain ⟨y, rfl⟩ := x.liftSol.surjective u
  refine ⟨_, y, affineMap (Pi.evalAlgHom R D i), x.liftSol.injective
    ((liftSol_res _ _).trans eq), ?_⟩
  exact Good.congr (h i) fun p z => congrArg (v p) (liftSol_res _ _).symm

variable {J : Type*}

def Frame.affine (f : a.Frame (EtSite.affine R S) J) : a.AffFrame S J where
  equiv x u := f x (x.liftSol.symm u)
  good i := (f.good i).congr (fun _ _ => by simp)

def AffFrame.pi (f : ∀ i, a.AffFrame (D i) J) : a.AffFrame (∀ i, D i) J where
  equiv x u := (f (Sol.ofPi.symm u).1) x (Sol.ofPi.symm u).2
  good j := AffGood.pi (fun i => Good.congr ((f i).good j) fun x t => by
    dsimp; rw [Sol.ofPi_symm_eval])

end Sheets

end OAI.NumberTheory.Transcendence
end
end

/-!
### Descending the representing algebra

Look at the étale equivalence relation on a single affine chart D
presenting the sheaf. Represent it by the diagonal idempotent
E ∈ D ⊗ D. The descended algebra is the equalizer B ⊆ D.

Compute after base change to an affine frame S (faithfully flat).
This gives a finite family of maps dᵢ : D → S; restrict to B and
show this splits B after extending scalars to S. Indeed we get
point mass functions by evaluating E at these sections in the first
slot. These lie in S ⊗ B because flat tensor preserves equalizers.

See `Lisse.represent` for the resulting theorem.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Sheets

open AlgebraicGeometry TensorProduct EtSite
open scoped Classical

variable {R S D : Type} [CommRing R] [CommRing S] [CommRing D]
variable [Algebra R S] [Algebra R D]
variable {M : (EtSite (Sp R)).pt → Type*} {a : Sheets M}

namespace Descend

open Algebra.TensorProduct (includeLeft includeRight)

variable {τ : ∀ x : (Sp R).GeomPt, Sol x.rv D → M x}

namespace Witness

variable (W : Witness τ)

abbrev B := W.p.equalizer W.q

def diag (d : D →ₐ[R] S) : S ⊗[R] D :=
  Algebra.TensorProduct.map d (AlgHom.id R D) W.E

def inc : S ⊗[R] W.B →ₐ[R] S ⊗[R] D :=
  Algebra.TensorProduct.map (AlgHom.id R S) W.B.val

def eval (d : D →ₐ[R] S) : S ⊗[R] D →ₐ[S] S :=
  Algebra.TensorProduct.lift (AlgHom.id S S) d fun _ _ => Commute.all ..

variable {I : Type} [Finite I]

def splitMap (d : I → D →ₐ[R] S) : S ⊗[R] W.B →ₐ[S] (I → S) :=
  AlgHom.pi (fun i => (eval (d i)).comp (Algebra.TensorProduct.map (AlgHom.id S S) W.B.val))

end Witness

end Descend

end OAI.NumberTheory.Transcendence.Sheets
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_ModSh_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instSub _root_.OAI.NumberTheory.Transcendence.Sheets.Hom.instZero _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheaves of rings and modules

On a site presented by points, we model sheaves concretely with `Sheets`.
Consequently sheaves of rings can be implemented as pointwise rings with compatible
`Sheets` data, etc. Here are the bundled structures `RingSh` and `ModSh`. Their
compatibility axioms are expressed using pointwise algebraic operations on `Site.Fam`.

Here `RingSh` is for **commutative** rings.
-/

section

namespace OAI.NumberTheory.Transcendence

universe u v w
variable {S : Site}

variable {R : RingSh S}

namespace ModSh.Hom

variable {M : ModSh R} {N : ModSh R}

instance instSMulNat : SMul ℕ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).nsmul_mem f.good n⟩⟩

instance instSMulInt : SMul ℤ (M.Hom N) :=
  ⟨fun n f ↦ ⟨n • f.stalk, (subgroup M N).zsmul_mem f.good n⟩⟩

instance instAddCommGroup : AddCommGroup (M.Hom N) :=
  Function.Injective.addCommGroup stalk (fun _ _ ↦ Hom.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end ModSh.Hom

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_ModSh_Sections
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Rings and modules of sections

`A.Sec U` denotes sections over a chart, `A.Sections` global sections,
`A.Over a` sections over an arbitrary sheaf of sets (= spread).
Sections can be evaluated like a function: `s p x`, where `x` is the lift of
the point `p`; for global sections use `s p ()`.

Implementation note: define bundled sheaves with `def` (preferably
`@[implicit_reducible]`), not `abbrev` which could break typeclass synthesis
for e.g. `A.sheets.Additive`. This applies also to `AbSh`.
-/

section

namespace OAI.NumberTheory.Transcendence

variable {S : Site}

variable {D : S.pt → Type*} {d : Sheets D}

namespace Sheets

variable {A : S.pt → Type*} {B : S.pt → Type*}

instance instHasSMulOfHasMul [∀ p, MulOneClass (A p)] {a : Sheets A} [h : a.HasMul] : a.HasSMul a :=
  ⟨h.mul⟩

end Sheets

open CategoryTheory

end OAI.NumberTheory.Transcendence
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Geo_Topos_Assoc
attribute [-instance] _root_.AlgebraicGeometry.Scheme.instCategoryEtChart _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.CxSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.EtO.instAdditiveOEtOSheets _root_.OAI.NumberTheory.Transcendence.EtO.instHasMulOEtOSheets _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAdd _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instAddCommGroup _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instCoeFunForallLinearMapStalkIdStalk _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instNeg _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulInt _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSMulNat _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instSub _root_.OAI.NumberTheory.Transcendence.ModSh.Hom.instZero _root_.OAI.NumberTheory.Transcendence.ModSh.Map.instCoeFunForallLinearMapStalkPtStalkStalk _root_.OAI.NumberTheory.Transcendence.ModSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.RingSh.Hom.instCoeFunForallRingHomStalk _root_.OAI.NumberTheory.Transcendence.RingSh.Map.instCoeFunForallRingHomStalkPt _root_.OAI.NumberTheory.Transcendence.RingSh.instAdditiveStalkSheets _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveForallPi _root_.OAI.NumberTheory.Transcendence.Sheets.instAdditiveProdProd _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunAffFrameForallForallSolEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCoeFunFrameForallForallPtOverEquiv _root_.OAI.NumberTheory.Transcendence.Sheets.instCommRingHom _root_.OAI.NumberTheory.Transcendence.Sheets.instHasSMulOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instIntCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instModuleHom _root_.OAI.NumberTheory.Transcendence.Sheets.instMulHom _root_.OAI.NumberTheory.Transcendence.Sheets.instNatCastHom _root_.OAI.NumberTheory.Transcendence.Sheets.instOneHom _root_.OAI.NumberTheory.Transcendence.Sheets.instPowHomNatOfHasMul _root_.OAI.NumberTheory.Transcendence.Sheets.instSMulHom _root_.OAI.NumberTheory.Transcendence.Site.FPath.instCompactSpace _root_.OAI.NumberTheory.Transcendence.Site.FPath.instGroup _root_.OAI.NumberTheory.Transcendence.Site.FPath.instT2Space _root_.OAI.NumberTheory.Transcendence.Site.FPath.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Site.G.Rep.instSetoid _root_.OAI.NumberTheory.Transcendence.Site.G.instAddCommMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instAddMonoidWithOne _root_.OAI.NumberTheory.Transcendence.Site.G.instCommGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instCommMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instCommSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instDistrib _root_.OAI.NumberTheory.Transcendence.Site.G.instDiv _root_.OAI.NumberTheory.Transcendence.Site.G.instDivInvMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instGroup _root_.OAI.NumberTheory.Transcendence.Site.G.instIntCast _root_.OAI.NumberTheory.Transcendence.Site.G.instInv _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoid _root_.OAI.NumberTheory.Transcendence.Site.G.instMonoidWithZero _root_.OAI.NumberTheory.Transcendence.Site.G.instMul _root_.OAI.NumberTheory.Transcendence.Site.G.instMulOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroClass _root_.OAI.NumberTheory.Transcendence.Site.G.instMulZeroOneClass _root_.OAI.NumberTheory.Transcendence.Site.G.instNPow _root_.OAI.NumberTheory.Transcendence.Site.G.instNatCast _root_.OAI.NumberTheory.Transcendence.Site.G.instNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalNonAssocSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalRing _root_.OAI.NumberTheory.Transcendence.Site.G.instNonUnitalSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instOne _root_.OAI.NumberTheory.Transcendence.Site.G.instSMul _root_.OAI.NumberTheory.Transcendence.Site.G.instSemigroup _root_.OAI.NumberTheory.Transcendence.Site.G.instSemiring _root_.OAI.NumberTheory.Transcendence.Site.G.instZPow _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallLinearEquivStalkIdStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunEquivForallRingEquivStalk _root_.OAI.NumberTheory.Transcendence.instCoeFunModShForallPtType _root_.OAI.NumberTheory.Transcendence.instCoeFunRingShForallPtType _root_.OAI.NumberTheory.Transcendence.instHasMulStalkSheets _root_.OAI.NumberTheory.Transcendence.instHasSMulStalkStalkSheetsSheets _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sheafification

For a presheaf of sets or abelian groups, its associated concrete sheaf.
Stalks are the filtered colimits over pointed neighborhoods as usual.
Unrestricted universe levels.

Use the section-to-stalk maps and the explicit equality criterion; one can
also lift compatible families of maps from presheaf sections to an arbitrary
target sheaf. This even works for a comparison over any geometric map, not
necessarily between charts (e.g., the site morphism from analytification
to the étale site).
-/

section

namespace OAI.NumberTheory.Transcendence.Site
open CategoryTheory Opposite

universe u v
variable (S : Site.{u})

@[implicit_reducible]
def fiber (p : S.pt) : S.Obj ⥤ Type where
  obj U := S.ptOver U p
  map f := ↾(S.map f p)
  map_id U := by ext; exact S.map_id ..
  map_comp f g := by ext; exact S.map_comp ..

instance instIsCofilteredElementsObjFiber (p : S.pt) : IsCofiltered (S.fiber p).Elements where
  nonempty := by
    obtain ⟨U, y⟩ := S.inhabited p
    exact ⟨(S.fiber p).elementsMk U y.some⟩
  cone_objs X Y := by
    obtain ⟨W, z, f, g, h, k⟩ := S.refine_pair X.2 Y.2
    exact ⟨(S.fiber p).elementsMk W z, ⟨f,h⟩, ⟨g,k⟩, trivial⟩
  cone_maps X Y f g := by
    obtain ⟨W, z, i, h, k⟩ := S.refine_eq f.1 g.1 X.2 (f.2.trans g.2.symm)
    exact ⟨(S.fiber p).elementsMk W z, ⟨i,h⟩, CategoryOfElements.ext _ _ _ k⟩

end OAI.NumberTheory.Transcendence.Site
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The mobile sensor

This development centers on a finite obstruction, `MobilePrinciple`, for arithmetic
matrices implementing operations along short paths. It is an abstraction
and variant of parts of the sensor constructions in the manuscripts.
Instead of a sheaf with many readers and a class of allowed loops or
extensions, it talks about matrices simulating the transportation of a
single "mobile" register to and from a probe where a reading can be made.

* There are two vertices, base (`false`) and probe (`true`). `B` is a
  basis index for a local system, same at both vertices.
* A `World` contains complex comparison matrices `P` (Betti → de Rham),
  and arithmetic "moves" in both directions, one per index in `B`.
  Moves should be thought of as linear combinations of the operations
  on a register induced by parallel transport along paths; outgoing
  ideal paths should give a basis of readings on combining with the
  coordinate reader at the probe.
* `Samples` provides the inputs to be detected using the register. It
  contains torsion labels `λ` at a level `n`, and de Rham vectors `η`
  polynomial in parameters. At an archimedean place the quantity we
  care about is `W=P^{-1}η+λ`, with some lift to characteristic zero.
* Good behavior consists of having sufficiently many distinct values of
  `W`, and being able to simulate the ideal paths. Both require a control
  on precision.
* `Collapse` is a strategy ending with labels occupying few parallel
  hyperplanes. There are two ways to descend: by tiny shifts of labels
  after archimedean Galois transfer, or by p-adic identification of worlds.
  The archimedean steps, including the last, require the ability to localize
  the moves.
* The principle says that, with appropriate sizes, good behavior is
  incompatible with such a strategy.

Norm bounds are entrywise, using natural logs. "Unit" bounds on parameters
mean norm ≤ 1, not necessarily units of the local ring.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open Arith
open PolyAction
open MatrixApprox

variable {B : Type} [Fintype B] [DecidableEq B] {c : Config} {J : Type}

/-! ### Conventions -/

/-! ### Good behavior -/

def Samples.Good (z : Samples B c) (P : GL B ℂ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : Matrix B B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp c.s) ∧
    MatSmall c.ℓ M ∧
    (∀ s i, (M *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-c.ℓ) ≤ ‖grid i j - grid i j'‖)

/-! ### Localization

Near any move we ask for a matrix supported on short transports. For
simplicity they are differences of local frames, chosen one per position;
thus a block of the matrix is supported on *one* path action. We need
no bound on the scalars multiplying these path substitutions.
-/

/-! ### Finite-system identifications -/

/-! ### Sample transitions -/

/-! ### Nonarchimedean transitions -/

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Machine
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix
open Real (exp)
open PolyAction

namespace Layout

variable (e : Layout)

variable {e} {R : Type}

variable (e)

variable {e}

variable [CommRing R]

/-! ### Instantiation and polynomial presentation -/

variable (e)

variable {e}

section

variable (w : e.WorldData) (z : e.SampleData)

def polyMachine : e.Machine (MvPolynomial (Param w z) qbar) :=
  family w z MvPolynomial.C MvPolynomial.X

end

/-! ### Some basic API -/

end Layout
end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Algebra
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Algebra for mobile sensors

This file provides:
* blocks of matrices with pair indices; composition of matrices
  routed along a permutation on the first index
* the action of our instruction blocks on evaluation vectors
* functoriality of arithmetic programs under change of ring
* the gauge group and its action on programs
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction

variable {R K : Type}

variable {e : Layout} [CommRing R]

/-! ## Change of rings -/

section Map
variable [CommRing K] (φ : R →+* K)

variable (w : e.WorldData) (z : e.SampleData)

/-- Combine all parameters into one. -/
def pack (u : w.Param → K) (v : z.Param → K) (ctl : e.Control K) :
    Param w z → K
  | .move a => u a
  | .sample a => v a
  | .speed b a i => ctl.speed b a i
  | .pen i j => ctl.pen i j

end Map

/-! ## Gauge group

Permutations of sectors with affine changes on the mobile register.
-/

/-! ## Remarks

Exact reindexing along a match of handles, optionally with a change of
de Rham gauge. Used also as the first step of approximate comparisons.
-/

def pushMove (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (v : Bool)
    (A : e.MoveMat R) : e.MoveMat R :=
  reindexed p⁻¹ v (moveGauge (D (!v)) * A * moveGauge (D v)⁻¹)

def remarked (w : e.WorldData) (z : e.SampleData) (σ : GQ) (g : GL e.B e.Z)
    (u : w.Param → ℂ) (v : z.Param → ℂ) (ctl : e.Control ℂ) : e.Machine ℂ :=
  { load w z (conjHom σ) u v ctl with
    tagLabel := fun s => g.val *ᵥ z.label s
    move := w.atPlace refHom u }

def Machine.cross (m : e.Machine R) (w' : e.WorldData)
    (p : Bool → Equiv.Perm e.J) (D : Bool → GL e.B R) (g : GL e.B e.Z) : e.Machine R where
  tagLabel s := g.val *ᵥ m.tagLabel s
  handle := w'.handle
  r := w'.r
  η s := (D false).val *ᵥ m.η s
  move v i := pushMove p D v (m.move v i)
  ctl := m.ctl.push (D false)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instGroup _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instInv _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instMul _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.instOne _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

lemma VecSmall.gsmul {K : Type} [NormedField K] [Fintype B] [DecidableEq B] {x : B → K}
    (hx : VecSmall r x) {g : GL B K} (hg : GLBound s g) :
    VecSmall (s + r + log (Fintype.card B)) (g • x) :=
  hx.mulVec hg.mat

namespace Layout

variable {n : ℕ}

variable [NeZero n]

variable {e : Layout}

def tileEmb (e : Layout) (r) :
    e.Tile r ↪ ((e.B × e.B) ⊕ e.B → Box r) × e.Carry where
  toFun t := (Sum.elim (fun ij => box (t.frame_bnd.mat ij.1 ij.2))
    (fun i => box (t.carry_bnd i)), t.guess)
  inj' _ _ h :=
    Tile.ext (Units.ext (Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inl (i,j)))))
    (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inr i)))
    (congrArg Prod.snd h)

instance instFintypeTile : Fintype (e.Tile r) := Fintype.ofInjective _ (tileEmb e r).injective

end Layout

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Clock
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox

variable {e : Layout}

lemma one_le_s (e : Layout) : 1 ≤ (e.s : ℝ) := by
  exact_mod_cast (Nat.succ_le_of_lt e.valid.b_pos).trans e.valid.b_le

lemma log_cardB (e : Layout) : log (Fintype.card e.B) ≤ e.s :=
  (Real.log_le_self (by positivity)).trans (by exact_mod_cast e.valid.b_le)

variable {w : e.WorldData} {R : ℝ}

namespace Net
variable (f : Net w R)

/-- Comparison map for the flat frame. -/
def chart (v : Bool) (j : e.J) : GL e.B ℂ :=
  w.P v * glCast ℂ (f.F v j)

/-- Compare two charts. -/
def hop (v : Bool) (i j : e.J) : GL e.B ℂ :=
  f.chart (!v) i * (f.chart v j)⁻¹

def move (v : Bool) (a : e.B) : e.MoveMat ℂ :=
  w.fromFrames v f.F (f.U v a)

structure Local (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  step : m.move = f.move

end Net

/-- Add a sample increment. -/
def Machine.nudge (m : e.Machine ℂ) (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) :
    e.Machine ℂ :=
  { m with tagLabel := fun i => m.tagLabel i + reduce e.n (d i)
           η := fun i => m.η i - P • frac e.n (d i) }

namespace ClockShift
variable (f : Net w R) (d : e.SampleIdx → e.B → ℤ)

variable {m : e.Machine ℂ} (hm : f.Local m)

def Safe (m : e.Machine ℂ) (a : e.Inst) (t : e.Sector) : Prop :=
  MatchAt (dress f d a.dst) (dress f d a.src)
    (m.op a) ((m.nudge (w.P false) d).op a) t

end ClockShift

/-- A two-sided bound on the affine changes in a gauge. -/
structure Gauge.Tame {K : Type} [NormedField K] (g : e.Gauge K) (r : ℝ) : Prop where
  linear (s) : GLBound r (g.aff s).lin
  offset (s) : VecSmall r (g.aff s).offset
  offsetInv (s) : VecSmall r (g.aff s)⁻¹.offset

/-! ## Flat coordinates (for terminal play)

With localized moves and a given lift of each sample label, make a
different change of gauge using the net. Move blocks become scalar,
and the remaining blocks are described using frames, carries,
guesses, and the sum points.
-/

/-- A lift for every label. -/
structure Lifts (m : e.Machine ℂ) (R : ℝ) where
  x : e.SampleIdx → e.B → ℤ
  lifts : ∀ i, reduce e.n (x i) = m.tagLabel i
  bounded : ∀ i, VecSmall R (frac e.n (x i))

def Lifts.point {m : e.Machine ℂ} (l : Lifts m R) (P : GL e.B ℂ)
    (i : e.SampleIdx) : e.B → ℂ :=
  SumPoint P e.n (m.η i) (l.x i)

/-- Dependence of a flat pulse on the sum point. -/
def Tile.addend {r} (t : e.Tile r) (b : Bool) (W : e.B → ℂ) : e.B → ℂ :=
  (glCast ℂ t.frame)⁻¹ • signed b W + fun i => (t.carry i : ℂ)

/-- A finite palette of blocks after passing to the flat gauge. -/
def flatBlock (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (W : e.B → ℂ) :
    e.Inst → Matrix e.MonIdx e.MonIdx ℂ
  | .step .. => 1
  | .write => writeMat ((P * glCast ℂ t.frame)⁻¹.val * m.ctl.pen)
  | .pulse b => shiftMat (t.addend b W)
  | .scan b a => readMat (m.scanM b a * (glCast ℂ t.frame).val)
      ((e.n * ((t.carry m.r : ℂ) - t.guess.val)) • m.ctl.speed b a)

namespace Net
variable (f : Net w R)

def liftPort (v : Bool) (s : e.Sector) : e.B → ℤ :=
  vals (f.port v s.2 • s.1.u)

/-- Gauge to flat coordinates. -/
def flat : e.Dress ℂ :=
  fun v => ⟨1, fun s => ⟨(f.chart v s.2)⁻¹, frac e.n (f.liftPort v s)⟩⟩

variable {m : e.Machine ℂ} (l : Lifts m R)

def Colored (a : e.Inst) : Prop :=
  ∀ s t, blk (m.op a) s t ≠ 0 → s.1.tag = t.1.tag ∧
    ∃ (τ : e.Tile (7 * R)) (c : ℂ), blk (worn f.flat m.op a) s t =
      c • flatBlock m (w.P false) τ (l.point (w.P false) t.1.tag) a

end Net
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

/-! ## Size -/

/-- Log scale covering the scan integer factors. -/
def padding (e : Layout) : ℝ := e.ℓ + 5*e.s + 2

/-- Log entry cost expression for instructions coming from affine actions. -/
def toll (e : Layout) (a δ : ℝ) : ℝ :=
  e.deg * (a + e.padding * δ + Fintype.card e.JointIdx * δ)

namespace Machine

def OpBound (m : e.Machine K) (a : ℝ) : Prop :=
  ∀ i, MatSmall a (m.op i)

end Machine

/-! ## Perturbations -/

namespace Machine

/-- Instructionwise approximation. -/
def Approx (r p : ℝ) (m m' : e.Machine K) : Prop :=
  ∀ i, Near r (-p) (m.op i) (m'.op i)

end Machine

/-- Base rank allowance in absolute units. -/
def dust (e : Layout) : ℝ := e.rankRatio * Fintype.card e.Full

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Ideal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal execution

In this file we execute the entire mobile recipe on the nose with
ideal path transportation. Read speeds are dialed by an inverse to
the system of transported readers. We work sector-by-sector with
correct guesses, using play of evaluation vectors. The result is
in the format needed to give demonstrations in the compiler, up
to endpoint projections for degree purposes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)

variable {e : Layout}

/-- Ideal paths. -/
structure Paths (w : e.WorldData) where
  T : e.B → GL e.B ℤ
  p : e.B → Equiv.Perm e.J
  L : Matrix e.B e.B ℂ
  bound_T : ∀ a, GLBound e.s (T a)
  bound_L : MatSmall e.s L
  reads_ok : L * reads w.r T = 1
  transport (a j) : w.handle true (p a j) = glCast e.Z (T a) * w.handle false j
  valid : w.Valid

namespace Paths
variable {w : e.WorldData} (f : Paths w)

def move : Bool → e.B → e.MoveMat ℂ
  | false, a => w.ideal false (f.T a) (f.p a)
  | true, a => w.ideal true (f.T a)⁻¹ (f.p a).symm

def Simulated (u : w.Param → ℂ) : Prop :=
  ∀ v a, Near (e.moveRank e.B e.J) (-e.goodPrec) (w.atPlace refHom u v a) (f.move v a)

/-- de Rham transport. -/
def Tdr (a : e.B) := w.action false (f.T a)

/-- Corresponding sector permutation. -/
def perm (a : e.B) : Equiv.Perm e.Sector :=
  Equiv.prodCongr (Equiv.refl _) (f.p a)

variable (M : Matrix e.B e.B ℂ)

def memoryGain : Bool → Matrix e.Memory e.B ℂ
  | false => Matrix.fromRows M (-1)
  | true => Matrix.fromRows (-M) 0

/-- Specify the controls, using only M and the ideal paths. -/
def dial : e.Control ℂ where
  speed b a i := (memoryGain M b * f.L) i a / e.n
  pen := (w.P false).val

/-- Reading a transported vector, contribution of a scan. -/
def gain (b : Bool) (Z : e.B → ℂ) (a : e.B) : e.Memory → ℂ :=
  ((e.n : ℂ) * (glCast ℂ (f.T a) • Z) w.r) • (f.dial M).speed b a

structure Ideal (m : e.Machine ℂ) : Prop where
  handle : m.handle = w.handle
  r : m.r = w.r
  move : m.move = f.move
  ctl : m.ctl = f.dial M

/-- The sweep at sector `s` will use the indicated lift and correct guesses. -/
structure Correct (m : e.Machine ℂ) (s : e.Sector) (b : Bool) (x : e.B → ℤ) : Prop where
  lift : reduce e.n x = m.position false s
  guess (a) : (s.1.guess b a).val = excess e.n (f.T a • x) w.r

/-- Encoding of a sum point at an active sector with a chosen lift. -/
def place (w : e.WorldData) (x : e.B → ℤ) (Z : e.B → ℂ) : e.B → ℂ :=
  w.P false • (Z - frac e.n x)

end Paths

def sectorEquiv (e : Layout) : e.Sector ≃ e.SampleIdx × e.Aux where
  toFun s := (s.1.tag, aux s)
  invFun p := form p.1 p.2

namespace Paths

/-- Lift for an endpoint position. -/
def posLift (w : e.WorldData) (i : e.Idle) : e.B → ℤ :=
  vals (w.handle false i.2.2 • i.1)

/-- The list of guesses that will work in both sweeps from the given sector. -/
def guesses {w : e.WorldData} (f : Paths w) (i : e.Idle) (y : e.B → ℤ)
    (hy : VecSmall e.s (frac e.n y)) :
    {g : e.Guess // ∀ b a, (g b a).val =
      excess e.n (f.T a • (if b then posLift w i + y else posLift w i)) w.r} := by
  let u (b : Bool) := if b then posLift w i + y else posLift w i
  suffices h : ∀ b a, ‖excess e.n (f.T a • u b) w.r‖ ≤ exp (5 * e.s) from
    ⟨fun b a => mkCarry e (h b a), fun _ _ => rfl⟩
  have hs := e.one_le_s
  intro b a
  have hp : VecSmall 0 (frac e.n (posLift w i)) := vals_bound _
  have hu : VecSmall ((e.s : ℝ) + 1) (frac e.n (u b)) := by
    cases b
    · exact hp.mono (by positivity)
    · unfold u; rw [ite_eq_left rfl, frac_add]
      exact (hp.add hy).mono (by rw [max_eq_right (by positivity : (0:ℝ) ≤ e.s)])
  have hv : VecSmall (4*e.s) (frac e.n (f.T a • u b)) := by
    rw [frac_gsmul]
    exact (hu.gsmul (f.bound_T a).complex).mono (by linarith [e.log_cardB])
  exact (excess_bound hv).mono (by rw [← max_add_add_right]; apply max_le <;> linarith) w.r

def output (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨(w.P false)⁻¹, frac e.n (posLift w (idle s))⟩

def encoder (w : e.WorldData) : e.Gauge ℂ where
  perm := 1
  aff s := ⟨-w.P false, -(w.P false • frac e.n (posLift w (idle s)))⟩

variable {w : e.WorldData} {m : e.Machine ℂ} (f : Paths w)

def pick (l : Lifts m e.s) : (e.Idle × e.SampleIdx) ↪ e.Sector where
  toFun u := form u.2 (u.1, (f.guesses u.1 (l.x u.2) (l.bounded u.2)).val)
  inj' _ _ h := Prod.ext (congrArg idle h) (congrArg (fun s : e.Sector => s.1.tag) h)

end Paths

/-! ## Mixing and masking samples

We may use only a subset of samples as the output of an amplification step.
It is convenient to zero the columns outside that subset.
-/

def mask (T : Finset e.SampleIdx) : e.FullMat ℂ :=
  diagonal (fun i => if i.1.1.tag ∈ T then 1 else 0)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Polynomial
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomiality after localization

This file handles two uses of low degree.

* In flat gauges, produce the expansion used for terminal behavior.
* For amplification of good behavior, show polynomial dependence
  of an entire sample-sliced recipe on the sample grid coordinates
  after labels have been made zero (at a fine localization). Here
  degree relative to row degree matters, for resampling with a
  prescribed number of samples.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction
open Compiler (Kernel Expands)
open MvPolynomial (totalDegree eval C)

variable {e : Layout}

abbrev Coeff (e : Layout) := MvPolynomial e.B ℂ
abbrev PBlock (e : Layout) := Matrix e.MonIdx e.MonIdx e.Coeff

/-- A block of degree factor ≤ `k`. -/
structure BlockDeg (k : ℕ) (A : e.PBlock) : Prop where
  triangular : ∀ m n, A m n ≠ 0 → n.val.degree ≤ m.val.degree
  row : ∀ m n, (A m n).totalDegree ≤ m.val.degree * k

/-- Polynomial model for a shift by a signed linear function plus constant. -/
def shiftPoly (A : Matrix e.B e.B ℂ) (b : Bool) (c : e.B → ℂ) : e.PBlock :=
  shiftMat (affine (signed b A) c)

/-! ## Flat block expansion -/

/-! ## Zero-label family and slicing by sample -/

abbrev Points (e : Layout) := e.SampleIdx → e.B → ℂ

instance k_pos : NeZero e.k := by
  have : (0:ℝ) < e.k := (Real.exp_pos _).trans_le e.valid.k_ge
  exact ⟨by exact_mod_cast this.ne'⟩

instance deg_pos : NeZero (e.D e.B) := by
  constructor
  have hb := e.valid.b_pos
  have hk := NeZero.pos e.k
  unfold Config.D
  positivity

/-! ## Resampling the clean slices -/

open MatrixApprox

/-- Smaller degree, also the number of useful grid points per axis. -/
def edge (e : Layout) : ℕ := 20 * Fintype.card e.B * e.k

lemma deg_eq (e : Layout) : e.deg = 10 * e.edge := by unfold deg Config.D edge; ring

abbrev SubSamples (e : Layout) := e.B → Fin e.edge

def front1 (e : Layout) : Fin e.edge ↪ Fin e.deg :=
  Fin.castLEEmb (by rw [e.deg_eq]; omega)

def front (e : Layout) : e.SubSamples ↪ e.SampleIdx where
  toFun i := e.front1 ∘ i
  inj' _ _ h := funext (fun _ => e.front1.injective (congrFun h _))

def keep (e : Layout) : Finset e.SampleIdx := Finset.univ.map e.front

/-- Grid points at log-scale `h`. -/
def Lattice (h : ℝ) (W : e.Points) : Prop :=
  ∃ z : e.B → Fin e.deg → ℂ, (∀ b, Grid.Tame h (z b)) ∧ W = fun i b => z b (i b)

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

abbrev Y (d) := Mon e.B d
abbrev M (d) := Mon e.Memory d
abbrev State (d) := e.Sector × e.Y d
abbrev Port (d) := e.Y d × e.M d
abbrev Band (d) := e.Sector × e.Port d

lemma edge2_le : e.edge + e.edge ≤ e.deg := by rw [e.deg_eq]; omega

variable (R : Type) [CommRing R]

def head : Matrix e.MonIdx (e.Port e.deg) R :=
  select R Rect.split

def tail : Matrix (e.Port e.edge) e.MonIdx R :=
  select R (fuse e.edge2_le)

def entry : Matrix e.Full (e.Band e.deg) R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.head R

def exit : Matrix (e.Band e.edge) e.Full R :=
  (1 : Matrix e.Sector e.Sector R) ⊗ₖ e.tail R

def beginIdx : e.Full ↪ e.Band e.deg :=
  (Function.Embedding.refl _).prodMap Rect.split

def endIdx : e.Band e.edge ↪ e.Full :=
  (Function.Embedding.refl _).prodMap (fuse e.edge2_le)

abbrev ports : Ports := ⟨e.State e.edge, e.M e.edge, e.State e.deg, e.M e.deg⟩

variable {e R}

def rectified (A : e.FullMat R) : Matrix (e.Band e.edge) (e.Band e.deg) R :=
  e.exit R * A * e.entry R

def formatted (A : e.FullMat R) : Gate e.ports R :=
  layout (rectified A)ᵀ

variable {K : Type} {r a : ℝ}

/-! ## Endpoint transformations -/

/-- Acts as identity on rectangular memory coordinates. -/
def Vertical {d} (X : Matrix (e.Band d) (e.Band d) R) : Prop :=
  ∃ L, layout X = L ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)

/-- Descends to both rectangular degrees by actions trivial on memory. -/
def Slides (X : e.FullMat R) : Prop :=
  (∃ H, Vertical H ∧ X * e.entry R = e.entry R * H) ∧
  (∃ T, Vertical T ∧ e.exit R * X = T * e.exit R)

def regPort (d) (f : AGL e.B R) : Matrix (e.Port d) (e.Port d) R :=
  (AGL.sym d f).val ⊗ₖ (1 : Matrix (e.M d) (e.M d) R)

/-! ## Defeat predicate -/

def setup (e : Layout) : Setup where
  B := e.B
  H := e.B
  I := e.Idle
  k := e.k
  Λ := (e.s : ℝ) ^ 3
  L := (e.k : ℝ) ^ 10 * e.ℓ

section

variable [Field K] [CharZero K] {G : Strategy e.setup} {t : ℝ} {A : e.FullMat K}

def Down (G : Strategy e.setup) (t r : ℝ) (A : e.FullMat K) : Prop :=
  G.toGame.lost t r (formatted A)

end

variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}

def CloseDown (G : Strategy e.setup) (t r p : ℝ) (A : e.FullMat K) : Prop :=
  ∃ B, Down G t r B ∧ MatSmall (-p) (A - B)

def bits (e : Layout) : ℝ := Real.log e.volume

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Graph
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instCoeConfig _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNeZeroNatN _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Hyperplane samples

A family of sample data for the mobile sensor. At each label we want to
allow the full range of de Rham inputs in a hyperplane kernel. The
hyperplane can itself be parametrized, but by common parameters across
all samples (useful in the p-adic application).

`graph` is the simpler case of a single hyperplane. The main result
`exists_good_graph` says good sample behavior follows from having enough
torsion labels transverse (in an archimedean sense) to this hyperplane.
The proof transports a grid by elementary linear algebra. All size
assumptions are explicit.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

open Matrix MatrixApprox
open MvPolynomial (C X eval₂Hom)
open Real (exp log)

variable {B : Type} [Fintype B]

variable {τ : Type} [Fintype τ]

variable {c : Config} {l : Labels B c}

/-- Singleton hyperplane series. -/
abbrev graph (c : Config) (f : B → qbar) : Labels B c → Samples B c :=
  family c (replicateRow Unit f)

variable {f : B → qbar}

variable [DecidableEq B]

/-- Good grid condition with invertible well-conditioned coordinates.
The parameters `r U` control lift size and grid separation. -/
def Samples.GridAligned (z : Samples B c) (P : GL B ℂ) (r U : ℝ) : Prop :=
  ∃ (u : z.Param → ℂ) (x : Sample B c → B → ℤ) (M : GL B ℂ)
      (grid : B → Fin (c.D B) → ℂ),
    (∀ s i, ‖z.atPlace refHom u s i‖ ≤ exp c.ℓ) ∧
    (∀ s, reduce c.n (x s) = z.label s) ∧
    (∀ s i, ‖frac c.n (x s) i‖ ≤ exp r) ∧
    GLBound c.ℓ M ∧
    (∀ s i, (M.val *ᵥ SumPoint P c.n (z.atPlace refHom u s) (x s)) i = grid i (s i)) ∧
    (∀ i j, ‖grid i j‖ ≤ exp c.ℓ) ∧
    (∀ i j j', j ≠ j' → exp (-U) ≤ ‖grid i j - grid i j'‖)

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Trail
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

/-- Precision cost for a gauge change. -/
def dye (e : Layout) (a : ℝ) :=
  2 * e.toll a 1 + 2 * e.bits

/-- Precision cost for the product. -/
def gas (e : Layout) (a : ℝ) :=
  e.recipe.length * (a + e.bits + 2)

variable [CharZero K]

/-- Nearby instructions ending in a down gate. -/
def Trail (G : Strategy e.setup) (t R r p : ℝ) (m : e.Machine K) : Prop :=
  ∃ ops : e.Inst → e.FullMat K,
    (∀ i, Near r (-p) (m.op i) (ops i)) ∧ Down G t R (e.recipe.map ops).prod

/-! ## Whole gate operations -/

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

/-- Specialized samples, keeping world fixed and moves variable. -/
structure Tray (e : Layout) where
  label : e.SampleIdx → e.B → e.Z
  η : e.Points

namespace Tray

variable (v : e.Tray)

def mkMachine (w : e.WorldData) (ctl : e.Control ℂ)
    (move : Bool → e.B → e.MoveMat ℂ) : e.Machine ℂ :=
  ⟨v.label, w.handle, w.r, v.η, move, ctl⟩

def actual (w : e.WorldData) (ctl : e.Control ℂ) (u : w.Param → ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl (w.atPlace refHom u)

def localized (f : Net w R) (ctl : e.Control ℂ) : e.Machine ℂ :=
  v.mkMachine w ctl f.move

def ideal (f : Paths w) (M : Matrix e.B e.B ℂ) : e.Machine ℂ :=
  v.mkMachine w (f.dial M) f.move

def nudge (P : GL e.B ℂ) (d : e.SampleIdx → e.B → ℤ) : e.Tray :=
  ⟨fun i => v.label i + reduce e.n (d i), fun i => v.η i - P • frac e.n (d i)⟩

/-- Lifts giving specified transformed sum points. -/
def Realizes (P : GL e.B ℂ) (M : Matrix e.B e.B ℂ) (X : e.Points) (a : ℝ) : Prop :=
  ∃ x : e.SampleIdx → e.B → ℤ, (∀ i, reduce e.n (x i) = v.label i) ∧
    (∀ i, VecSmall a (frac e.n (x i))) ∧
    ∀ i, M *ᵥ SumPoint P e.n (v.η i) (x i) = X i

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

/-- Throughout the estimates we assume s is this large. -/
class Big (e : Layout) : Prop where
  large : exp 100 ≤ e.s

/-! ## Rank losses -/

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_Map
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I V W α β : Type}

namespace Map

variable (G : Map V)

variable {G} {x y z : V}

theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip (G.flip (x, i))

theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskBasic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary disk calculus and joining port maps
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Signed area -/

section Area

variable (x y z : Plane)

variable (a b : List Plane)


theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]

end Area

/-! ## Flow identities -/

section Flow

variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}

variable [IsAddTorsionFree A]

theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)

end Flow

/-! ## Change of names -/

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_GrammarSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk compression for the crossing obstruction

This part adapts the framed-map compression and diagonal theorem in
*Exponential approximate stabilizer rank and Pauli tests for product states*.
Compare the earlier planar-map architecture under
`OAI/LinearAlgebra/SpectralBooks`. Two changes:
* The patch rule is modular here (numerics adapted from
  *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*).
* We use a grammar generating open disk maps via balanced multisets of finite local
  records. This gives a particularly simple interface on the computation side,
  without isomorphism classes or multiplicity factors.

This file states the compression theorem. It is a pointwise statement, for any tuple
of small disk maps ("slabs") and any setting of all their terminal bits, and for *one*
external dyadic factor on the whole tuple. It applies even if the tuple is assembled
from terms in some larger sum. The compressed data works for all such evaluations
(only a bound on the total number of terminals is fixed).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Grammar

end Grammar

/-- Assembly node. -/
def PatchImpliesCompression : Prop := PatchRule → HasCompression

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DSLGrid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

/-- Horizontal and vertical edges. -/
def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j

@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]

@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]

@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]

@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]

@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]

@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]

@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]

@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]

def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp

@[simp] theorem flip : (grid n m).flip = turn := rfl

theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')

/-! ### Disk calculation by sweeping rows -/

section

open Map

theorem cell_glue (u r d l : _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (closed : u + r + d + l = 0)
    (X : List _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]

theorem row_sweep (u r d l : Fin (m+1) → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs

theorem area_prefix {t : ℕ} (f : Fin t → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp

def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)

theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt

end

def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none

theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]

theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb

/-! ### Installing a loom -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}

/-- Carry column word on vertical edges, row bit on horizontal edges. -/
def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1

def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1

def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2

def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩

def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)

end LoomGrid

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

section Prefix

variable {n : ℕ}

theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs

theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this

end Prefix

variable {V : Type}

namespace Net

variable {b : ℕ} (n : Net V b)

theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val (n.t 0) = 0 := congrArg Prod.snd hc
  have h (d : Dart V) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun p => p.1.val.val d) hc)
  have hp' (v : V) : ∀ p : Port, c.val (v,p) = c.val (v,0) := by
    exact cycle_induction rfl (fun p ih => (h (v,p)).trans ih)
  have hp (d : Dart V) : c.val d = c.val (d.1,0) := hp' _ _
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← h₀, hp d, hp (n.t 0)]
  refine (n.conn _ _).const (fun v => c.val (v,0)) ?_
  intro d
  by_cases hd : d ∈ n.boundary
  · rw [n.fixed_of_mem d hd]
  · rw [← hp d, ← hp (n.g.flip d), ← n.cross c hd, h]

theorem range_single [NeZero b] (v : V) : ∃ z, n.B z = single v := by
  refine (n.conn (n.t 0).1 v).induct (P := fun w => ∃ z, n.B z = single w) ⟨_, n.B_endSpike _⟩ ?_
  rintro w p ⟨z,hz⟩
  exact ⟨z - n.spike (w,p), by rw [map_sub, hz, B_spike]; simp⟩

theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  refine ⟨∑ v, f v • z v, ?_⟩
  ext
  simp [map_sum, hz, single]

section Area

variable [Fintype V]

theorem totalFormula (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this

theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) :
    ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.map_ofFn, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem

theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i))
    (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz (n.boundarySum hy)

variable [NeZero b]

theorem exact_discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ)
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      (∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1) := by
  have k (y z : n.A) (e : n.B y = n.B z) :
      n.discrepancy a w y = n.discrepancy a w z := by
    rw [← sub_eq_zero, ← map_sub]; exact h _ (by simp [e])
  choose u hu using n.range_single
  refine ⟨fun v => n.discrepancy a w (u v), ?_, ?_⟩
  · intro i
    rw [← n.discrepancy_endSpike]; apply k
    rw [B_endSpike, hu]
  · intro d
    rw [← n.discrepancy_spike, ← map_sub]; apply k
    rw [B_spike, map_sub, hu, hu]

theorem integrate (h : n.g.Disk n.boundary) (x : Dart V → ℚ)
    (hx : n.g.Flow n.boundary x) (r : ℚ) :
    ∃ c : n.C, deriv c.val = x ∧ c.val (n.t 0) = r ∧ n.Follows c.val := by
  obtain ⟨c, hc⟩ : ∃ c, deriv c = x := by
    choose p hp using fun v => potential_exists _ (hx.sum v)
    exact ⟨fun d => p d.1 d.2, funext (fun d => hp _ _)⟩
  have hc' (d : Dart V) : c (rot d) - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists (fun i => x (n.t i)) (n.boundarySum hx)
  let a (d : Dart V) := 2*c d + x d
  let w (i : Fin b) := 2*z i + x (n.t i)
  have hd (y : n.A) (hy' : n.B y = 0) : n.discrepancy a w y = 0 := by
    have hy := (n.flow_iff y).mpr hy'
    let u (d : Dart V) := (x d, y.val d)
    have hu : n.g.Flow n.boundary u := by
      constructor
      · intro v
        ext <;> simp [u,Prod.fst_sum,Prod.snd_sum,hx.sum,hy.sum]
      · intro d dmem; exact Prod.ext (hx.neg d dmem) (hy.neg d dmem)
    exact sub_eq_zero.mpr <| (n.totalFormula _ _ _ hc hy).symm.trans <|
      (h u hu).trans (n.outerFormula _ _ _ hz hy)
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a w hd
  dsimp [a,w] at hs he
  let c' (d : Dart V) := c d - s d.1/2 + (r-z 0)
  have mem : c' ∈ n.C := by
    intro d hnot
    rw [face_apply]
    have hr (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [c', hr]
    linear_combination hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace (i : Fin b) : c' (n.t i) = z i + (r-z 0) := by
    dsimp [c']; linear_combination hs i / 2
  have gradient (d : Dart V) : c' (rot d) - c' d = x d := by
    simpa [c', rot_apply] using hc' d
  refine ⟨⟨c',mem⟩, funext gradient, ?_, ?_⟩
  · change c' (n.t 0) = r
    rw [trace]; ring
  · intro i
    rw [face_apply, n.fixed]
    change c' (rot (n.t i)) = c' (n.t (i+1))
    linear_combination gradient (n.t i) + trace i - trace (i+1) - hz i

theorem integrated_area (c : n.C) (hf : n.Follows c.val)
    (x y : Dart V → ℚ) (hx : deriv c.val = x) (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = area (n.boundary.map fun d => (x d,y d)) := by
  subst x
  let z (i : Fin b) := c.val (n.t i)
  have hz (i : Fin b) : z (i+1) - z i = deriv c.val (n.t i) := by
    simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [n.totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn (d : Dart V) (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d := by
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp only [f, hy.neg d hd, deriv, h, n.cross c hd]
    ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm

theorem disk_iff :
    n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  constructor
  · intro h
    have g (p : LinearMap.ker n.B × ℚ) : ∃ c, n.D c = p ∧ n.Follows c.val := by
      obtain ⟨c,h₁,h₂,h₃⟩ := n.integrate h _ ((n.flow_iff p.1.val).mpr p.1.property) p.2
      exact ⟨c, Prod.ext (Subtype.ext <| Subtype.ext h₁) h₂, h₃⟩
    refine ⟨fun p => ?_, fun c => ?_⟩
    · obtain ⟨c,hc,_⟩ := g p; exact ⟨c,hc⟩
    · obtain ⟨c',hc',hf⟩ := g (n.D c)
      rwa [← n.D_injective hc']
  · rintro ⟨hs,hf⟩ u hu
    have hx : n.g.Flow n.boundary (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : n.g.Flow n.boundary (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    obtain ⟨c,hc⟩ := hs (n.toFlow hx,0)
    exact n.integrated_area c (hf c) _ _ (congrArg (fun p => p.1.val.val) hc) hy

end Area

theorem criterion [NeZero b] [Fintype V] :
    n.g.Disk n.boundary ↔
      (finrank ℚ n.C + Nat.card V = finrank ℚ n.A + 1) ∧
      (∀ c : n.C, n.Follows c.val) := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff (U := n.C) (W := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr n.B_surjective, finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  omega

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

namespace Net

variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)

include mark

include perm

variable [NeZero b]

theorem criterion_runs [Fintype V] :
    n.g.Disk n.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1) ∧
      r.Ordered := by
  rw [criterion, n.finrank_C r perm mark, n.follows_iff r perm mark,
    n.finrank_A r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d))]
  simp [n.marked r mark]

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none

def key (n : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*n.val + p.val + (if mark t p = none then 4*M else 0), by
    have : p.val < 4 := p.isLt; split <;> omega⟩

def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,p⟩ ⟨w,q⟩ e
    have h := congrArg Fin.val e
    simp only [key] at h
    have : p.val < 4 := p.isLt
    have : q.val < 4 := q.isLt
    obtain ⟨h₁,h₂⟩ : name v = name w ∧ p.val = q.val := by split_ifs at h <;> omega
    exact Prod.ext (hi h₁) (Fin.ext h₂)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt; omega


section Criterion

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi

theorem mark_eq (v : V) (p : Port) (i : Fin b) :
    (R).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]

theorem each_iff (i : Fin b) :
    (∃! d, (R).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique, mark_eq]

def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

theorem criterion [NeZero b] [Fintype V] (hr : ∃! v, t v = some 0) (conn : G.Preconn) :
    G.Panel t ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧
      CountEq G R ∧ (R).Ordered := by
  have aux (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G R ∧ (R).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i, ← hf j, e])
    let n : Net V b := {
      g := G, conn := conn
      t i := (f i,0)
      inj := fun _ _ e => inj (congrArg Prod.fst e)
      fixed i := stub _ (by simp [hf])
    }
    apply n.criterion_runs R rfl
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨(each i).unique k (hf i),h⟩, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub, (aux h.each h.stub _ h.terminal_root).mp h.disk⟩
  · rintro ⟨stub,num,ord⟩
    have each (i) : ∃! v, t v = some i :=
      (each_iff G t name hi i).mp (ord.each ((each_iff ..).mpr hr) i)
    exact ⟨conn, each, stub, fun f hf => (aux each stub f hf).mpr ⟨num,ord⟩⟩

end Criterion

def count (P : Port → Prop) := Nat.card (Subtype P)

theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))

theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b

def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2

def nextLabel (e : Env (Data M b)) (p : Port) :=
  (e.nbr p).1.2.2 ((e.nbr p).2+1)

def Generate (e : Env (Data M b)) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) (nextLabel e p)

def left (e : Env (Data M b)) :=
  count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1

def right (e : Env (Data M b)) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)

def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  (∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1))

section Data

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

def view (c : V → Tags M b) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v

variable (hi : Injective name)
local notation "R" => runs G t name hi
local notation "E" => view G t name

include hi

theorem generate_iff (c : V → Tags M b) :
    (∀ v, Generate (E c v)) ↔ c = fun v p => (R).label (v,p) := by
  constructor
  · intro h
    exact funext fun v => funext fun p =>
      congrFun ((R).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)) (v,p)
  · rintro rfl v p; exact (R).valid (v,p)

theorem gen_unique : ∃! c, ∀ v, Generate (E c v) := by
  simp [generate_iff G t name hi]

theorem verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (conn : G.Preconn)
    (c : V → Tags M b) (hc : ∀ v, Generate (E c v)) :
    G.Panel t ↔
      (∀ v, Verify (E c v)) ∧
      ∑ v, left (E c v) = ∑ v, right (E c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := E (fun v p => (R).label (v,p))
  have test :
      (∀ v, Verify (e v)) ↔
        (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ (R).Ordered := by
    constructor
    · intro h
      exact ⟨fun v hv => (R).inj ((h v).1 hv), fun d => (h d.1).2 d.2⟩
    · rintro ⟨hs,ho⟩ v
      exact ⟨fun hv => congrArg (R).key (hs v hv), fun p => ho (v,p)⟩
  have cnt : (∑ v, left (e v) = ∑ v, right (e v) + 1) ↔ CountEq G R := by
    rw [CountEq, ← sum_count, ← sum_count]
    have L (v) : left (e v) = count (fun p => (R).root (v,p) = (v,p)) + 1 := by
      simp_rw [← (R).at_root]
      rfl
    simp only [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl
  rw [criterion G t name hi hr conn, test, cnt]
  tauto

end Data

variable (N : NameScheme M) (S : SumScheme M 5)

abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet

set_option exponentiation.threshold 1100 in
theorem card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option (Fin b)) = b+1 by simp [Nat.card_eq_fintype_card], Port]
  let u := M+b+2
  have hu : 2 ≤ u := by omega
  have h8 : 8*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (show 2^3 ≤ _ from Nat.pow_le_pow_left hu _)
  have hM : 8*M ≤ u^4 := by omega
  have hb : b+1 ≤ u^1 := by rw [pow_one]; omega
  have hN := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ u by omega) _)
  have hS := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ u^4 by omega) _)
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.mul_le_mul hM hb)) 4)
    (Nat.mul_le_mul hS hS))).trans
  simp only [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

variable [NeZero b]

local notation "Local" => Env (Option (Fin b) × alphabet N S b)

def project (e : Local) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)

structure Fill (e : Local) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))

def Accept (e : Local) :=
  Verify (project N S e) ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1

section Proof

variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)

def loc (c : V → alphabet N S b) (v : V) : Local :=
  G.env (fun x => (t x,c x)) v

include hr

local notation "L" => loc N S G t

theorem fill_unique (hm : Nat.card V ≤ M) (conn : G.Preconn) :
    ∃! c, ∀ v, Fill N S (L c v) := by
  have hu := root_unique t hr
  obtain ⟨n, hn, un⟩ := N.valid G _ hm hu conn
  let name := N.name ∘ n
  have hi : Injective name := (N.sound G _ hu n hn).2.1
  obtain ⟨p, hp, up⟩ := gen_unique G t name hi
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := S.valid G _ hm hu conn (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨b', hb, ub⟩ := S.valid G _ hm hu conn (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (n v,p v,a v,b' v), fun v => ⟨hn v,hp v,ha v,hb v⟩, ?_⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  have ha' : (fun v => (c v).2.2.1) = a := ua _ fun v => (hc v).lhs
  have hb' : (fun v => (c v).2.2.2) = b' := ub _ fun v => (hc v).rhs
  rw [← ha', ← hb']

theorem fill_sound (c : V → alphabet N S b) (hc : ∀ v, Fill N S (L c v)) :
    (G.Panel t ↔ ∀ v, Accept N S (L c v)) ∧
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M := by
  have hu := root_unique t hr
  obtain ⟨conn,hi,hm⟩ := N.sound G _ hu (fun v => (c v).1) (fun v => (hc v).names)
  refine ⟨?_,hi,hm⟩
  let name v := N.name (c v).1
  let p v := (c v).2.1
  let e := view G t name p
  have ha := S.sound G _ hu (left ∘ e) (fun v => (c v).2.2.1) (fun v => (hc v).lhs)
  have hb := S.sound G _ hu (right ∘ e) (fun v => (c v).2.2.2) (fun v => (hc v).rhs)
  rw [verify G t name hi hr conn p (fun v => (hc v).tags)]
  change _ ↔ ∀ v, Verify (e v) ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty V := ⟨hr.exists.choose⟩
  simp only [ha,hb,comp_apply,forall_and,forall_const]
  rfl

end Proof

def cert : PanelCert M b where
  alphabet := alphabet N S b
  finite := inferInstance
  card := card N S
  name x := N.name x.1
  test e := Fill N S e ∧ Accept N S e
  valid := by
    intro V _ G t hm h
    let := Fintype.ofFinite V
    obtain ⟨c,hc,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    have k := (fill_sound N S G t (h.each 0) c hc).1.mp h
    exact ⟨c, fun v => ⟨hc v,k v⟩, fun q hq => u q (fun v => (hq v).1)⟩
  sound := by
    intro V _ G t hr c hc
    let := Fintype.ofFinite V
    obtain ⟨h,k⟩ := fill_sound N S G t hr c (fun v => (hc v).1)
    exact ⟨h.mpr (fun v => (hc v).2), k⟩
  rooted := by
    intro V _ G t c hc v
    have := N.rooted G (root ∘ t) (fun w => (c w).1) (fun w => (hc w).1.names) v
    simpa [root] using this

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}

/-- Bundle two scalar flows. -/
abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)

structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d

  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))


namespace Route

abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)

/-- A partial merger of vertices on `s`. The boundary list `l` still
includes both darts of any internal edges not used for merging. -/
structure Partial (G : Map V) (s : Finset V) (l : List (Dart V)) (R : Endo V) : Prop where
  nodup : l.Nodup
  inside (d) : d ∈ l → d.1 ∈ s
  used (d : Dart V) : d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree (x) (d : Dart V) : d.1 ∉ s ∨ d ∈ l → R x d = x d
  neg (x) (d) : x (G.flip d) = - x d → R x (G.flip d) = - R x d
  sum (x) : (l.map x).sum = 0 → ∀ v ∈ s, ∑ p, R x (v,p) = 0
  areas (x y) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    ∑ v ∈ s, vertexArea (pair (R x) (R y)) v = area (l.map (pair x y))


end Route

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {V I : Type}

def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostCargo
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

variable {s}

/-! ## Complexity -/

section

variable (s) (w : ℕ)

namespace Cargo

set_option maxRecDepth 4000000 in
theorem fast_bundle : (bundleCodec s).Fast w (s.B (10^614)) :=
  ((fast_letter s w).prod (fast_acc s w)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem fast_cert : (certCodec s).Fast w (s.B (peak-gap/30)) :=
  (((sortNet s).fast_trace (fast_letter s w)).prod
    ((fast_pi_fin _ (fast_acc s w)).prod ((shiftNet s).fast_trace (fast_bundle s w)))).mono (by
      rw [pow_ch]
      exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sortNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Bundle s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 13))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sortNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s
    (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Bundle s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 12)) (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sortNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Bundle s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 11) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sortNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1)
    (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sortNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter s)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sortNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4)) (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sortNet s)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.b s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sort_depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.b s) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000) (nat_lit 0) (nat_lit 15)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Bundle s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat
    (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 10)) (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Bundle s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat
    (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 9) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
    (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 613) (instOfNatNat (nat_lit 613))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Bundle s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Bundle s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Net.depth (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.Bundle s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.shiftNet s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.b s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.sh_depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.L s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 1000000) (instOfNatNat (nat_lit 1000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.ch s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat
    (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 614) (instOfNatNat (nat_lit 614))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000)
    (nat_lit 0) (nat_lit 13))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat
    (nat_lit 30)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 13))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000) (nat_lit 0) (nat_lit 13)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 30) (instOfNatNat (nat_lit 30)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667))))))

end Cargo
end

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostPacket
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

set_option maxRecDepth 4000000 in
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))
    (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 700) (instOfNatNat (nat_lit 700))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 30000) (instOfNatNat (nat_lit 30000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 30000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat
    (nat_lit 15)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334))))))

variable {s}

/-! ## Casting admissibility (except sorting) as cargo -/

set_option maxRecDepth 4000000 in
def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.requests_le s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap
    (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

/-- The letters at one site. -/
def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)

def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)

def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d

/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

variable {s}

/-- Site compatibility. -/
def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

open Classical in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0

section
variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)

def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)

def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)

end

/-! ## Complexity of the local check -/

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

open Classical in
def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u

def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)

/-! ## Global cable compatibility -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_HostSimulate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable {s : Scale}

namespace Sim
variable {A : Soup s} (S : Sim A)

/-! ## Soup charges in notes -/

set_option maxRecDepth 4000000 in
def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by 
                                          exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))) c)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

set_option maxRecDepth 4000000 in
def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by 
                                            exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩)

end

/-! ## Legal payloads -/

set_option maxRecDepth 4000000 in
def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by 
                                                                               exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

set_option maxRecDepth 4000000 in
def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by 
                                        exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arity s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 600) (instOfNatNat (nat_lit 600))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

set_option maxRecDepth 4000000 in
def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by 
                               exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.peak (@HDiv.hDiv Nat Nat Nat (@instHDiv Nat Nat.instDiv) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

set_option maxRecDepth 4000000 in
def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by 
                              exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

open Recut

/-! ## Checking the count -/

variable (a : Tape A)

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

/-! ## Matching counts -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

end Session
end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grafting open networks

For building the tree-shaped pieces we use basic operations on open
networks, with lists for the ordered boundaries.

Here we give the grafting operation on the underlying maps, and
verify the disk and connectivity properties; we also define open
evaluation and show the evaluation formula for grafting.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

namespace Network

variable {V W : Type}

abbrev msg (A : Network V) : A.States → Dart V → Signal := LocalRule.messages A.rule

structure Legal (A : Network V) (l : List (Dart V)) (s : A.States)
    (x : List Signal) : Prop where
  flip (d) (hd : d ∉ l) : A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x

open Classical in
def eval (A : Network V) (l : List (Dart V)) (x : List Signal) : ℤ :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0

/-! ## Grafting -/

/-! ## Becoming a piece -/

variable (A : Network V)

def rename (e : V ≃ W) : Network W :=
  ⟨A.graph.rename e, A.rule ∘ e.symm⟩

end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {w s : ℕ}

variable {d : ℕ}

/-- A table with output index of bit width `d`, realized on a list of inputs. -/
def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧
    (∀ v, (A.rule v).Small (3*d + 2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧
    Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = M x i

/-! ## Cut compression -/

def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i

variable {τ : Bdy w s → ℤ}

def Piece.small (t : Piece s) (b : ℕ) : Prop := ∀ v, (t.rule v).Small b

def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x) : ℝ)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchStraighten
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straightening

Induct on energy / strand chunk size. Each uncrossing step
calls the crossing rule at a prescribed precision, then applies the
induction at higher precision chosen to absorb both term count and
height. This yields the pre-clipping approximation by narrow pieces,
without exponent bounds.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

/-! ## Precision calculus -/

open Filter

namespace Polygon

open Crossing

variable {N w s k C B : ℕ}

def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)

end Polygon
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finishing the patch argument

Clip exponents: for an accurate approximation containing narrow
terms with uncontrolled exponents, simply keep terms in a window.
The residual admits a split into two corrections, each supported on a
short exponent band at an edge of the window. Use wider disks and the
generic decoder lemma to write those corrections exactly. Finally,
extend from the bounded signal alphabet by zero.

This finishes the proof of `CrossingImpliesPatch`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

variable {K M L H w s : ℕ}

section mask
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

def Piece.masked (t : Piece s) : Piece s :=
  { t with rule := mask w t.rule t.leg }

end mask

end Patch

open Patch Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_SocketCharge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Socket balance by soup charges

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {K X : Type}

theorem sum_socketCharge (sock : X → Port → Socket K) (m : Multiset X) :
    (m.map (socketCharge sock)).sum = ((sockets sock m).map pulse).sum := by
  simp only [socketCharge, sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind,
    Multiset.sum_tab]
  rfl

theorem socketCharge_le_iff (sock : X → Port → Socket K) (m : Multiset X) :
    (∀ k, (m.map (socketCharge sock)).sum k ≤ 0) ↔ Bal sock m := by
  simp_rw [sum_socketCharge, sum_pulse, sub_nonpos, Int.ofNat_le]
  rw [Bal, inBal_count]
  exact ⟨fun h k => le_antisymm (by simpa using h k.swap) (h k), fun h k => (h k).ge⟩

/-! ## Sparsity across groups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.FinEt.instFiniteFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Curves.πpath.map_refl _root_.OAI.NumberTheory.Transcendence.Curves.πpath.symm_refl _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.exposes_tab _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

namespace Loom

variable {s : Scale} (L : Loom s) {V : Type}

def term (m : Multiset L.R) : ℝ :=
  (2 : ℝ) ^ (m.map L.exp).sum * (m.map L.weight).prod

def val (x : s.Input) : ℝ := ∑ᶠ m : L.Config x, L.term m.val

def Regular : Prop :=
  ∀ x m, L.Valid x m →
    ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
      Multiset.tab f = m ∧ L.Neat G f

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

namespace CutParams

variable {L} (P : CutParams L)

def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2

end CutParams
abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)

/-- One charge in each direction to enforce equality. -/
def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)

def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)

namespace CutParams

variable {L} (P : CutParams L)

abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key

end CutParams

/-! ## Charges -/

theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket]

theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]

theorem money_le_iff (x : s.Input) (m : Multiset L.R) :
    (∀ r, (m.map L.money).sum r + ∑ p, ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have ext (r : Receipt s) :
      ∑ p, ticket (-1) (p,x p) r =
        ((Multiset.tab fun p => (p,x p)).map (ticket (-1))).sum r := by
    rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, sum_ticket, Inputs]
  constructor
  · intro h
    exact Multiset.ext.mpr fun a => by
      have h₁ := h true a.1 a.2
      have h₂ := h false a.1 a.2
      simp at h₁ h₂
      omega
  · rintro h (_|_) a <;> rw [h] <;> simp

namespace CutParams

variable {L} (P : CutParams L)

theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl

theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl

theorem soup_valid_iff (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x (m.map P.base) ∧ Bal P.sock m := by
  have c :
      (∀ a, P.soup.charges m a + ∑ p, P.soup.extCharge p (x p) a ≤
        (P.soup.threshold a).toNat) ↔
      L.Inputs x (m.map P.base) ∧
        (∀ d, ((m.map P.base).map L.charge).sum d ≤ 0) ∧ Bal P.sock m := by
    rw [P.soup_charges]
    simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
      socketCharge_le_iff]
  constructor
  · rintro ⟨size, lo, hi, charge⟩
    rw [P.soup_exponent] at lo hi
    obtain ⟨i,u,b⟩ := c.mp charge
    exact ⟨⟨i, u, by rw [Multiset.card_map]; exact size, lo, hi⟩, b⟩
  · rintro ⟨⟨i,u,size,lo,hi⟩,b⟩
    rw [Multiset.card_map] at size
    rw [← P.soup_exponent] at lo hi
    exact ⟨size, lo, hi, c.mpr ⟨i,u,b⟩⟩

/-! ## Correspondence of configurations -/

variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}

theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩

variable {x : s.Input}

theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) :
    L.Valid x (m.map P.base) := by
  obtain ⟨W,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := (P.soup_valid_iff ..).mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, W, _, _, H, (Multiset.map_tab ..).symm, (of_match hH (fun _ => rfl)).2.1⟩

def flatten (P : CutParams L) (m : P.soup.Config x) : L.Config x :=
  ⟨m.val.map P.base, flatten_valid m.property⟩

end CutParams

/-! ## Sparsity -/

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseASpeed
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

set_option exponentiation.threshold 6000

abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom

variable {s : Scale}

local notation "w" => s.mesoWidth
local notation "k" => s.loomBudget

structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast w k
  test : Test w row.env.src k L.test
  mark : Bit w row.src k L.mark
  label : (Soup.inputCodec s).Easy w row.src k L.label
  weight : Digits w row.src k L.weight
  exp : Digits w row.src k L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^k
  charge (d) : Digits w row.src k (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^k

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

set_option exponentiation.threshold 6000

abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)

variable {slab : Slab s.arity} (c : Comp slab)

abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate

def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

namespace Sparse

variable {C : Type} {n b : ℕ}

/-- Summary of a packet list. -/
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val

variable [LinearOrder C]

def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)

namespace Sorted

variable {f : Fin n → C × Signed b}

theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)

end Sorted

end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)

structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)

namespace Starter

variable {s} (A : Starter s)

abbrev Public := A.Coord ⊕ Extra

def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))

def hot : A.Public := .inr (some true)

abbrev publicSum := Jobs.total A.publicRow

/-! ## Profiles -/

abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job

def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot

abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option

abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev Vec := Fin (block s) → Option A.Row

def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v

def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k

def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j

abbrev State (j : A.Job) := {v // A.Pass j v}

def emit (j : A.Job) (v : A.State j) := contents v.val

/-! ## Factorization of the starting value -/

def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)

end Starter

/-! ## Encoding budget and profile entropy -/

variable {s}

namespace Starter

variable (A : Starter s)

set_option maxRecDepth 4000000 in
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 5))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 9)) (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 8) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 220) (instOfNatNat (nat_lit 220))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 230) (instOfNatNat (nat_lit 230))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

/-- Serialize the key again for each packet, padding with zeros. -/
def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)

def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBSlabs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

/-! ## The compressed stage -/

structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev kit (n : Index s) := E.C.kit n
abbrev gate := E.C.costGate

/-! ## Exposing the grammar executions inward of bundle value -/

abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)

def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows

def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

/-- Anchor position in every slot. -/
def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev Tile := Σ n, (E.kit n).R

def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm

def position (t : E.Tile) := (E.label t).map Prod.snd

/-! ## Reading fields off terminal records -/

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

/-! ## Checking the knitting, on padded colors -/

/-! ## Combining local checks -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end


