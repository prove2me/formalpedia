-- Prove2me | Definitions.hex_42.hex_36.Def_OAIQ684N012
-- name    : OAIQ684N012
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-04T04:27:10.656496+00:00
-- url     : https://prove2.me/theorems/4236380e-0c63-5b60-8b90-9fec4198d6ac
-- title:
--   Definitions bundle OAIQ684N012 of the split of OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379)
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 222 declarations of OpenAI's Lean: 73 definitions, 3 inductive types or structures and 146 theorems. The definitions and types are `OAI.Computability.IntegerMultiplication.Compass.red`, `OAI.Computability.IntegerMultiplication.Compass.stream`, `OAI.Computability.IntegerMultiplication.Cone.close_`, `OAI.Computability.IntegerMultiplication.Cone.enlarged`, `OAI.Computability.IntegerMultiplication.Cone.extend_`, `OAI.Computability.IntegerMultiplication.Cone.glint`, `OAI.Computability.IntegerMultiplication.Cone.ray`, `OAI.Computability.IntegerMultiplication.Cone.settled`, `OAI.Computability.IntegerMultiplication.Domain`, `OAI.Computability.IntegerMultiplication.Dune.Mask`, `OAI.Computability.IntegerMultiplication.Dune.assess`, `OAI.Computability.IntegerMultiplication.Echo.Closing`, `OAI.Computability.IntegerMultiplication.Echo.Growing`, `OAI.Computability.IntegerMultiplication.Echo.desired`, `OAI.Computability.IntegerMultiplication.Echo.pitch`, `OAI.Computability.IntegerMultiplication.Halo.Kz`, `OAI.Computability.IntegerMultiplication.Halo.boat`, `OAI.Computability.IntegerMultiplication.Halo.clause`, `OAI.Computability.IntegerMultiplication.Halo.core`, `OAI.Computability.IntegerMultiplication.Halo.dimensions`, `OAI.Computability.IntegerMultiplication.Halo.harness`, `OAI.Computability.IntegerMultiplication.Halo.skirt0`, `OAI.Computability.IntegerMultiplication.Halo.tilt`, `OAI.Computability.IntegerMultiplication.Halo.transform`, `OAI.Computability.IntegerMultiplication.Hook.input`, `OAI.Computability.IntegerMultiplication.Hook.output`, `OAI.Computability.IntegerMultiplication.Lea.Rod`, `OAI.Computability.IntegerMultiplication.Lea.Trigger`, `OAI.Computability.IntegerMultiplication.Lea.harvest`, `OAI.Computability.IntegerMultiplication.Lea.pan`, `OAI.Computability.IntegerMultiplication.Lea.pedal`, `OAI.Computability.IntegerMultiplication.Lea.saw`, `OAI.Computability.IntegerMultiplication.Moira.Atlas`, `OAI.Computability.IntegerMultiplication.Olive.FigR`, `OAI.Computability.IntegerMultiplication.Olive.callA`, `OAI.Computability.IntegerMultiplication.Olive.callB`, `OAI.Computability.IntegerMultiplication.Olive.end_`, `OAI.Computability.IntegerMultiplication.Olive.hotN_`, `OAI.Computability.IntegerMultiplication.Olive.incA`, `OAI.Computability.IntegerMultiplication.Olive.incB` and 36 more.
--
--   **Sources.** They come from these modules of lean/OAI/Computability, lean/OAI/LinearAlgebra, lean/OAI/NumberTheory, in whole or in part: `IntegerMultiplication_Cap_Straw`, `IntegerMultiplication_Compass_Idle`, `IntegerMultiplication_Cone_Brigade`, `IntegerMultiplication_Cone_Emit`, `IntegerMultiplication_Cone_Pipe`, `IntegerMultiplication_Cone_Rows`, `IntegerMultiplication_Dune_Mask`, `IntegerMultiplication_Echo_Field`, `IntegerMultiplication_Echo_Global`, `IntegerMultiplication_Echo_Stability`, `IntegerMultiplication_Foundation`, `IntegerMultiplication_Fourier_Accuracy`, `IntegerMultiplication_Fourier_NumericalBound`, `IntegerMultiplication_Grid_Bond`, `IntegerMultiplication_Halo_Color`, `IntegerMultiplication_Halo_Diagram`, `IntegerMultiplication_Halo_Group`, `IntegerMultiplication_Halo_Lyric`, `IntegerMultiplication_Halo_Strand`, `IntegerMultiplication_Hook_Drive`, `IntegerMultiplication_Hook_Frequency`, `IntegerMultiplication_Hook_Gather`, `IntegerMultiplication_Hook_Gloss`, `IntegerMultiplication_Hook_Place`, `IntegerMultiplication_Hook_Plain`, `IntegerMultiplication_Hook_Pulse`, `IntegerMultiplication_Hook_Swap`, `IntegerMultiplication_Hook_Tell`, `IntegerMultiplication_Lea_Crops`, `IntegerMultiplication_Lea_Pose`, `IntegerMultiplication_Lea_Wintry`, `IntegerMultiplication_Moira_Cube`, `IntegerMultiplication_Moira_Equipo`, `IntegerMultiplication_Moira_Sage`, `IntegerMultiplication_Morse_Alex`, `IntegerMultiplication_Morse_Buckle`, `IntegerMultiplication_Morse_Club`, `IntegerMultiplication_Morse_Opus`, `IntegerMultiplication_Morse_Pilot`, `IntegerMultiplication_Olive_Axis`, `IntegerMultiplication_Olive_Grove`, `IntegerMultiplication_Olive_Header`, `IntegerMultiplication_Olive_Market`, `IntegerMultiplication_Olive_Pawn`, `IntegerMultiplication_Olive_Roll`, `IntegerMultiplication_Olive_Static`, `IntegerMultiplication_Param_Axis`, `IntegerMultiplication_Rivulet_Market`, `IntegerMultiplication_Rivulet_Pass`, `IntegerMultiplication_Scale_Deeds`, `IntegerMultiplication_Scale_Hoard`, `IntegerMultiplication_Scale_Season`, `IntegerMultiplication_Wave_Chart`, `IntegerMultiplication_Wave_Liner`, `IntegerMultiplication_Wave_Terminal`, `IntegerMultiplication_Well_Along`, `IntegerMultiplication_Well_Mist`.
--
--   **Imports.** It imports the published bundles `Def_OAIQ684E000`, `Def_OAIQ684E001`, `Def_OAIQ684E002` and `Def_OAIQ684E003`; the bundles `OAIQ684N005`, `OAIQ684N006` and `OAIQ684N007` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ684N017`, `OAIQ684N018`, `OAIQ684N020` and `OAIQ684N021`.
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
import Definitions.hex_dc.hex_68.Def_OAIQ684N005
import Definitions.hex_93.hex_de.Def_OAIQ684N006
import Definitions.hex_1e.hex_49.Def_OAIQ684N007

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_NumericalBound
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Fourier

/- Coarse exponent accounting for the three errors in line_est. -/

/-- Symbolic coefficients in line_est for our parameter choices. Bounds are
deliberately coarse and use exp to compare exponents; H controls requested error.
-/
theorem param_est {d s t : ℕ} [NeZero s] [NeZero t] {H : ℝ}
    (hH : 0 ≤ H)
    (hd : 64*(H+20)≤ (d:ℝ))
    (hs : paramPrec d ≤ s) (ht : t ≤ 2^paramPrec d)
    (hg : ((1:ℝ)+1/(8*d))*(s:ℕ)≤(t:ℝ)) :
    let P : ℝ := (paramPrec d : ℕ)
    let J := paramJ d
    let K := paramK d
    let L := paramL d
    let R := paramR d
    let D := paramD d s
    let q := Real.exp (-(d:ℝ)^15/32)
    let r := Real.exp (-(H+12)*P)
    let C := (2*D+1)*Real.exp (R:ℝ)
    (∀ i : Spot s, ∑ j ∈ nhood J, ratio t D (delta s t i) j≤q) ∧
    (∀ i : Spot s, ∑ j ∈ nhood (2*D) \ nhood J, ratio t D (delta s t i) j ≤ r) ∧
    (∀ i : Spot s, 1/(coef D (delta s t i)) ≤ C) ∧
    0≤q ∧ q≤1/2 ∧ 0 ≤ r ∧ 0≤C ∧ q^K ≤ r ∧
    Real.exp (-(4:ℝ)*D*L^2/s^2) ≤ r ∧
    C ≤ Real.exp (4*P) ∧ (s:ℝ)≤Real.exp P ∧ (t:ℝ)≤Real.exp P := by
  let P : ℝ := (paramPrec d : ℕ)
  let J := paramJ d
  let K := paramK d
  let L := paramL d
  let R := paramR d
  let D := paramD d s
  let q := Real.exp (-(d:ℝ)^15/32)
  let r := Real.exp (-(H+12)*P)
  let C := (2*(D:ℝ)+1)*Real.exp (R:ℝ)
  let X := (d:ℝ)
  change (∀ i : Spot s, ∑ j ∈ nhood J, ratio t D (delta s t i) j≤q) ∧
    (∀ i : Spot s, ∑ j ∈ nhood (2*D) \ nhood J, ratio t D (delta s t i) j ≤ r) ∧
    (∀ i : Spot s, 1/(coef D (delta s t i)) ≤ C) ∧
    0≤q ∧ q≤1/2 ∧ 0 ≤ r ∧ 0≤C ∧ q^K ≤ r ∧
    Real.exp _ ≤ r ∧ C ≤ Real.exp (4*P) ∧ (s:ℝ)≤Real.exp P ∧ (t:ℝ)≤Real.exp P
  have hu := huge hd hH
  change 64*(H+20)≤X at hd
  have hx : 64≤X := by linarith
  have hx' : 1≤X := by linarith
  have hxpos : 0<X := by linarith
  have hD := paramD_spec hu hs
  change R*D ≤ _ ∧ _ ≤ 2*R*D ∧ 4*s≤D at hD
  have hsposN := Nat.pos_of_ne_zero (NeZero.ne s)
  have hspos : 0<(s:ℝ) := by exact_mod_cast hsposN
  have he : (s:ℝ)≤t := by
    have h : 0≤1/(8*X)*s := by positivity
    change (1+1/(8*X))*s ≤ (t:ℝ) at hg
    nlinarith
  have hmax : (t:ℝ) ≤ Real.exp P := by
    have h₁ : (t:ℝ) ≤ (2:ℝ)^paramPrec d := by exact_mod_cast ht
    have h₂ : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    apply h₁.trans
    calc
      _ ≤ Real.exp 1^paramPrec d := pow_le_pow_left₀ (by positivity) h₂ _
      _ = Real.exp P := by rw [← Real.exp_nat_mul]; simp [P]
  have hDs : (D:ℝ) ≤ (s:ℝ)^2 := by
    have h : D ≤ s^2 := Nat.div_le_self _ _
    exact_mod_cast h
  have hDexp : (D:ℝ) ≤ Real.exp (2*P) :=
    calc
      _ ≤ (s:ℝ)^2 := hDs
      _ ≤ Real.exp P ^ 2 := pow_le_pow_left₀ (by positivity) (he.trans hmax) 2
      _ = Real.exp (2*P) := by rw [two_mul, Real.exp_add]; ring
  have hz : (2*D+1:ℝ) ≤ Real.exp (3*P) ∧ (4*D+1:ℝ) ≤ Real.exp (3*P) := by
    have ep : P=X^32 := by dsimp [P,X,paramPrec]; push_cast; rfl
    have hl : 4≤P := by
      rw [ep]
      exact le_trans (by linarith : 4≤X) (le_self_pow₀ hx' (by norm_num))
    have hmax' : 1 ≤ Real.exp (2*P) := Real.one_le_exp_iff.mpr (by linarith)
    have hss : 5≤ Real.exp P := le_trans (by linarith : 5≤P+1) (Real.add_one_le_exp _)
    rw [show 3*P=2*P+P by ring, Real.exp_add]
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hss (hmax'.trans' (by norm_num : (0:ℝ)≤1)), hDs, hmax', hDexp]
  have eR : (R:ℝ) = X^16 := by simp [paramR,R,X]
  have eP : P=X^32 := by simp [paramPrec,P,X]
  have eJ : (J:ℝ)=X^9 := by simp [paramJ,J,X]
  have eL : (L:ℝ)=X^26 := by simp [paramL,L,X]
  have eK : (K:ℝ)=X^18 := by simp [paramK,K,X]
  have ha (i : Spot s) : 4*|delta s t i| ≤ (D:ℤ) ∧ |((delta s t i : ℤ):ℝ)| ≤ (s:ℝ)/2 := by
    have hh := delta_small s t i
    have hw : 4 * (s:ℤ) ≤ D := by exact_mod_cast hD.2.2
    have e : 2*|(delta s t i:ℝ)| ≤ (s:ℝ) := by exact_mod_cast hh
    constructor <;> linarith
  have hz' i : delta s t i∈rad D := Finset.mem_Icc.mpr --? unfolds
    (abs_le.mp (show |delta s t i| ≤ (D:ℤ) by linarith [(ha i).1, abs_nonneg (delta s t i)]))
  have hWD : (R:ℝ)*D ≤ (s:ℝ)^2 := by exact_mod_cast hD.1
  have hWD' : (s:ℝ)^2 ≤ 2*(R:ℝ)*D := by exact_mod_cast hD.2.1
  have hn : 0<D := by omega
  have hbig : 1≤8*X := by linarith
  have hX15 : 64^2 ≤ X^15 :=
    calc
      _ ≤ X^2 := pow_le_pow_left₀ (by positivity) hx 2
      _ ≤ X^15 := pow_le_pow_right₀ hx' (by norm_num)
  constructor
  · intro i
    have hNear := near_ratio (D:=D) (J:=J) (nhood J) hbig (hz' i) hg (ha i).2
      (by positivity) hWD hn (Finset.erase_subset 0 _) (Finset.notMem_erase 0 _)
    rw [eJ,eR,show -((1/(8*X))*X^16)/2 = -(X^15/16) by field_simp; norm_num] at hNear
    have hcomp : 2*X^9+1 ≤ Real.exp (X^15/32) := by
      have hh : 64^2 ≤ X^6 := le_trans (pow_le_pow_left₀ (by positivity) hx 2) (pow_le_pow_right₀ hx' (by norm_num))
      have hm := mul_le_mul_of_nonneg_left hh (show 0≤X^9 by positivity)
      rw [← pow_add] at hm; norm_num1 at hm
      have hs : 2*X^9+1≤ X^15/32 + 1 := by linarith
      exact hs.trans (Real.add_one_le_exp _)
    apply hNear.trans
    apply (mul_le_mul_of_nonneg_right hcomp (Real.exp_pos _).le).trans
    rw [expo_merge, show X^15/32 + -(X^15/16) = -((d:ℝ)^15)/32 by change X^15/32+-(X^15/16) = -(X^15)/32; ring]
  constructor
  · intro i
    let G := nhood (2*D) \ nhood J
    let W := Real.exp (-(X^34)/4)
    have h (j : ℤ) (hj : j∈G) : ratio t D (delta s t i) j ≤ W := by
      obtain ⟨hk,hv⟩ := Finset.mem_sdiff.mp hj
      have hu := tail_ratio (hz' i) (show s≤t by exact_mod_cast he) (ha i).2
        (by positivity) hWD hn (show 1 ≤ J from Nat.one_le_pow _ _ (by omega))
        (fun hh => hv (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, hh⟩))
      convert hu using 2
      all_goals try with_reducible_and_instances rfl
      -- congr unfolded W already
      rw [eJ,eR]; ring
    have hh := Finset.sum_le_sum h
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    refine hh.trans ?_
    have hm : G.card ≤ 4*D+1 := by
      have h := Finset.card_le_card (Finset.Subset.trans (Finset.sdiff_subset) (Finset.erase_subset _ (rad (2*D))) : G ⊆ rad (2*D))
      rw [rad_card] at h
      omega
    apply (mul_le_mul_of_nonneg_right (show (G.card:ℝ)≤Real.exp (3*P) from
      le_trans (by exact_mod_cast hm : (G.card:ℝ)≤4*D+1) hz.2) (Real.exp_pos _).le).trans
    unfold r
    rw [expo_merge]
    apply Real.exp_le_exp.mpr
    rw [show X^34=P*X*X by rw [eP]; ring]
    have hi : 4*(H+15) ≤ X*X := by nlinarith
    have h := mul_le_mul_of_nonneg_left hi (show 0≤P by positivity)
    linarith
  constructor
  · intro i
    exact center_ratio_bound (ha i).1 (ha i).2 (by positivity) hWD' hn
  have hq : q ≤ 1/2 := by
    have ep : q = (Real.exp (X^15/32))⁻¹ := by unfold q; rw [neg_div, Real.exp_neg]
    rw [ep, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have e := Real.add_one_le_exp (X^15/32)
    norm_num
    linarith
  refine ⟨(Real.exp_pos _).le, hq, (Real.exp_pos _).le, ?_, ?_, ?_, ?_, he.trans hmax, hmax⟩
  · exact mul_nonneg (by positivity) (Real.exp_pos _).le
  · unfold q r
    rw [← Real.exp_nat_mul, eK, eP]
    apply Real.exp_le_exp.mpr
    have h : H+12 ≤ X/32 := by linarith
    change X^18 * (-(X^15)/32) ≤ -(H+12)*X^32
    calc
      _ = -(X/32)*X^32 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · unfold r
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (sq_pos_of_pos hspos)]
    have hr : (H+12)*P*(2*R) ≤ 4*(L:ℝ)^2 := by -- cast!
      have hz : H+12 ≤ X := by linarith
      rw [eP, eL]
      have h := mul_le_mul_of_nonneg_right hz (show 0≤ X^32*(2*(R:ℝ)) by positivity)
      rw [show (R:ℝ)=X^16 from eR] at *
      have hx2 : X^49 ≤ X^52 := pow_le_pow_right₀ hx' (by norm_num)
      calc
        _ ≤ X*(X^32*(2*X^16)) := by linarith
        _ = 2*X^49 := by ring
        _ ≤ 4*(X^26)^2 := by rw [← pow_mul]; change 2*X^49≤4*X^52; linarith only [hx2, show (0:ℝ)≤X^52 by positivity]
    have hh := mul_le_mul_of_nonneg_left hWD' (show 0≤(H+12)*P by dsimp [P] <;> positivity)
    have h := mul_le_mul_of_nonneg_right hr (show 0≤(D:ℝ) by positivity)
    linarith
  · have h : (R:ℝ)≤P := by rw [eP,eR]; exact pow_le_pow_right₀ hx' (by norm_num)
    unfold C
    rw [show 4*P=3*P+P by ring, Real.exp_add]
    gcongr
    exact hz.1

end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Fourier_Accuracy
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local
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

/-- The finite resampling maps approximate P_s F_s to any exponential target. This
completes the conditioning/identity part of the proposed variant for a single axis.
Nearest centers, K and B tables and sparsity for assembly are defined in companion modules
of this directory. -/
theorem accuracy {d s t : ℕ} [NeZero s] [NeZero t] {H : ℝ}
    (e : s≤t)
    (hH : 0 ≤ H)
    (hd : 64*(H+20)≤ (d:ℝ))
    (hs : paramPrec d ≤ s) (ht : t ≤ 2^paramPrec d)
    (hg : ((1:ℝ)+1/(8*d))*(s:ℕ)≤(t:ℝ))
    {B : ℝ} {f : Arr s ℂ} (h : Bound f B) (hb : 0≤B) :
    let P : ℝ := (paramPrec d : ℕ)
    let J := paramJ d
    let K := paramK d
    let L := paramL d
    let D := paramD d s
    Gap (restore e D J K (dft t (-(s:ℤ)) (sample s t D L f))) (dft s t f)
      (Real.exp (-H*P)*B) := by
  let P : ℝ := (paramPrec d : ℕ)
  let J := paramJ d
  let K := paramK d
  let L := paramL d
  let R := paramR d
  let D := paramD d s
  let q := Real.exp (-(d:ℝ)^15/32)
  let r := Real.exp (-(H+12)*P)
  let C := (2*(D:ℝ)+1)*Real.exp (R:ℝ)
  change Gap (restore e D J K _) _ (Real.exp (-H*P)*B)
  obtain ⟨hqB,hrB,hC,hq,hq',hr,hc,hk,hx,hx',hv,hu⟩ :=
    param_est hH hd hs ht hg
  change ∀ i, ∑ j ∈ nhood J, ratio t D _ j ≤ q at hqB
  change ∀ i, ∑ j ∈ _ \ nhood J, ratio t D _ j ≤ r at hrB
  change ∀ i, 1/_ ≤ C at hC  -- unknown type
  have ha : 2≤d := by
    by_contra! e
    have h : (d:ℝ)<2 := by exact_mod_cast e
    linarith
  obtain ⟨g₁,g₂,g₃,g₄⟩ := param_geom ha hs
  let cut := Real.exp (-(4:ℝ)*D*L^2/s^2)
  have he := line_est (k:=K) e g₁ g₄ g₃ hq hq' hc hr hC hqB hrB h hb
  refine he.mono ?_
  have hP : 4 ≤ P := by
    have hg : 4 ≤ paramPrec d :=
      calc
        _ ≤ d^2 := by nlinarith
        _ ≤ d^32 := pow_le_pow_right₀ (by omega) (by norm_num)
    dsimp [P]
    exact_mod_cast hg
  have hcomb := combine_errors H P C (t:ℝ) (s:ℝ) q (q^K) cut r
    hP hH hc (by positivity) (by positivity) hq (pow_nonneg hq _) (Real.exp_pos _).le hr
    hx' hu hv hq' hk hx (le_refl r)
  change 2*(C*((t:ℝ)*(s*cut*B)))+(q^K)*((q+r)*(s*B))+_ ≤ _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hcomb hb)
  ring
end Fourier

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Grid_Bond
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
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
theorem ferry {I:Type} (k:I→ℕ) (f:I→ Orb) (x:(i:I)→Grain (k i))
    (C:ℕ) (h : ∀ i,size (f i) ≤ C*(k i+1)) :
    Carries (cost k)
      (fun i=> send (Dusk.mark (x i),f i))
      (fun i=> send (Dusk.mark (launch (x i,f i)))) := by
  have D : ∃ K:ℕ,∀ i,size (Dusk.mark (x i),f i) ≤ K*(k i+1) := by
    refine ⟨8+C,fun i=>?_⟩
    rw [size_prod,Dusk.volume]; specialize h i; nlinarith
  obtain ⟨j,d⟩ := D
  have t := (Grid.Charming.slide _ adjust_p j d).bill
  simpa only [Function.comp_def,inject] using t

end Grid

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Place
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Code Adic Packed Net Net.Walsh Earth IntegerMultiplication.Fourier Curtain Staff Loom
open Finset
variable (f g k m : ℕ)
variable {f g k m}

variable (f g k m)

-- lift to Regime.Has
variable {I:Type} {r : Strip.Regime I} {x y l t : I→ℕ}
variable (h : Realizes r x) (q : Realizes r y) (v : Realizes r l) (s : Realizes r t)
include h q v s

theorem gatherMask :
    r.Has fun i=> Curtain.paint (gather (x i) (y i) (l i) (t i)) := by
  let Q i := Len (x i) (y i) (l i) (t i)
  let A := Across Q
  have R := realizes_n h q v s
  let w (i:A) := i.1
  have D := floor_ Q R
  apply harvest Q R
  have u (p:I→ℕ) (e : Realizes r p) := landing Q R p e
  simp_rw [formula]
  have X := u _ h
  have Y := u _ q
  have L := u _ v
  have T := u _ s
  -- use select
  have H := (Y.times L).plus T
  have C := D.dividing H
  have J := D.rem H
  exact Realizes.select (((J.dividing L).times (X.times L)|>.plus (C.times L)).plus (J.rem L))
    (((Y.times (X.times L)).plus (C.times T)).plus (J.minused (Y.times L))) (J.below (Y.times L))

theorem ungather :
    r.Has fun i=> Curtain.paint (gather (x i) (y i) (l i) (t i)).symm := by
  let Q i := Len (x i) (y i) (l i) (t i)
  have R := realizes_n h q v s
  have D := floor_ Q R
  apply harvest Q R
  have u (p:I→ℕ) (e : Realizes r p) := landing Q R p e
  simp_rw [formula']
  have X := u _ h
  have Y := u _ q
  have L := u _ v
  have T := u _ s
  have H := X.times L
  have C := D.dividing H
  have J := D.rem H
  have Q := D.minused (Y.times H)
  exact Realizes.select ((((J.dividing L).times ((Y.times L).plus T)).plus (C.times L)).plus (J.rem L))
    ((((Q.dividing T).times ((Y.times L).plus T)).plus (Y.times L)).plus (Q.rem T))
    (D.below (Y.times H))
end Hook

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

variable {f g k m}

theorem cup_bit (x : Fin g→Deck f k) (i : Fin g) (j : Fin f) (v : Fin k) :
    layBit _ ((cup f g k).cast x) (tok f g k (j,i,v))=layBit _ (x i j) v := by
  change layBit _ ((atoms ..).cast ((equate _ _).cast x)) (finProdFinEquiv (i,finProdFinEquiv (j,v)))=_
  rw [after,installs]; exact after ..

theorem renders (x : col f g k m) (i : Grind f g k m) :
    layBit (Len ..) ((valve f g k m).cast x) (packC f g k m i)=Enact x i := by
  rcases i with ⟨i,⟨a,b⟩|b⟩
  · change layBit _ ((castN _ _ _ _).cast ((splint ..).cast _)) ((finCongr (len_alt f g k m)) (rod _ (f*m) (.inl (tok f g k (i,a,b)))))=_
    rw [cast_bit]
    have t := congrFun (lightning_b ((cup f g k).cast x.1) ((atoms f m).cast x.2)) (.inl (tok f g k (i,a,b)))
    exact t.trans (cup_bit ..)
  change layBit _ ((castN _ _ _ _).cast ((splint ..).cast _)) ((finCongr (len_alt f g k m)) (rod (g*(f*k)) _ (.inr (finProdFinEquiv (i,b)))))=_
  rw [cast_bit]
  have t := congrFun (lightning_b ((cup f g k).cast x.1) ((atoms f m).cast x.2)) (.inr (finProdFinEquiv (i,b)))
  exact t.trans (after ..)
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
variable {I J W L : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W L Motif.sigma) (R₁ : Series W)
variable {r : Regime I} (p t : I→Tape) (N K e m w : I→ℕ)
variable (h : ArrayCards r p t w) (s : Slice r N K e m w)
variable {A : I→Type} (z : (i:I)→ Series (A i))
variable (U : I→ℕ) (u : ∀ i,(z i).count*(w i+1)≤U i)
include d R₁ h s u
-- orientation generic fast lifts any sparse permutation for which width & spectral meet.
omit s
variable (f g j y : I→ℕ) (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (data_ : Slice r (norm f g j y) K e m w)
noncomputable abbrev input (v : (i:I)→source p t f g j y i→A i→Grain (w i)) :=
  orchid (feild p t f g j y) z w fun i=> v i ∘ rowMap p t f g j y i
noncomputable abbrev output (v : (i:I)→source p t f g j y i→A i→Grain (w i)) :=
  orchid (zone p t f g j y) z w fun i=> v i ∘ colMap p t f g j y i
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Drive
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.field_replicate _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk
variable {I J W A : Type} [Fintype J] [DecidableEq J] [Fintype W] (d : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,(z i).count*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (x : (i:I)→ residue p t f g j y i→T i→Grain (w i))
noncomputable section
theorem rack_f {n k : I→ℕ} (p:Realizes r n) (q:Realizes r k) :
    Told r (fun i=> Loom.Rack (Adic.field 2 (n i)) (k i)) := by
  suffices e : ∀ n k,Loom.Rack (Adic.field 2 n) k = Adic.field 2 (k*n) by
    simp_rw [e]
    exact Told.carrier (by decide) _ (q.times p)
  intro n k
  induction k with
  | zero=> simp [Loom.Rack]; rfl
  | succ k ih=> rw [Loom.Rack,ih, ← field_add]; congr 1; ring

theorem sizes {P T : Tape} (f : ∀ i,i∈P ++ T→i≤Net.Shuttle.base) {D E: Tape}
    (j₁ : ∀ a,a∈D→a=2) (j₂ : ∀ a,a∈E→a=2) :
    ∀ i,i∈(P++D) ++ (E++T) → i≤Net.Shuttle.base := by
  intro i h
  simp only [List.mem_append] at h f
  rcases h with (q|q)|(q|q)
  · exact f _ (Or.inl q)
  · rw [j₁ i q]; exact Net.Shuttle.base_large.le
  · rw [j₂ i q]; exact Net.Shuttle.base_large.le
  exact f _ (Or.inr q)

end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Plain
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Hook
open Strip Dims Loom Adic Code Net Net.Walsh Haze Earth Phase Packed Axon Staff Dusk
variable {I J W A : Type} [Fintype J] [DecidableEq J] [Fintype W] (dl : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,(z i).count*(w i+1)≤U i)
variable (s:∀ i,Phase.safe (f i) (j i)) (q:∀ i,Phase.safe (f i) (y i)) (m:∀ i,f i≤w i+1)
variable (hn:∀ i,1≤f i)
variable (x : (i:I)→ residue p t f g j y i→T i→Grain (w i))
noncomputable section
include h F G J₁ Y

omit h F G J₁ Y
variable {k v n:ℕ}

variable (a:(i:I)→Fin (Ht (g i) (j i) (y i))) (b:Realizes r (fun i=> (a i).val))

theorem up (a₁ b c : I → ℕ) (g : ∀ i,a₁ i ≤ b i) (i:I) :
    expense a₁ c i ≤ expense b c i := by
  unfold expense
  gcongr
  exact g i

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
variable (p t:I→Tape) (f g j y w : I→ℕ) (h : ArrayCards r p t w)
    (F:Realizes r f) (G:Realizes r g) (J:Realizes r j) (Y:Realizes r y)
noncomputable section
include h F G J Y
omit h in
theorem register :
    let A i := Hook.colT (f i) (g i) (j i) (y i)
    Strip.Trace r A (fun _ a=> send (roster a)) := by
  let B i := col (f i) (g i) (j i) (y i)
  let A i := colT (f i) (g i) (j i) (y i)
  let d i : Adopt (A i) _ := valve (f i) (g i) (j i) (y i)
  let L := norm f g j y
  have lam := realizes_n F G J Y
  have C := Curtain.issues (r:=r) L lam
  have D := (Curtain.aims (s:=fun i=>line 2 (L i)) (fun i v=> least v) C List.reverse Easy.reverse.poly).via d
  let hat (i:I) (x:B i) := most ((d i).cast x)
  have χ : Strip.Trace r A (fun i a=> send (hat i a)) := by simpa only [Function.comp_def,least,List.reverse_reverse] using D
  apply χ.tune
  let Z := Sigma B
  let u : Z→I := Sigma.fst
  let R := onboard r (fun i a=>send (hat i a)) χ.meter
  have sm {X} [Codec X] (v : I→X) (s:r.Has v) : R.Has (v ∘ u) :=
    onboard_small _ χ.meter _ s
  let H := fun i=> Ht (g i) (j i) (y i)
  have f₁ := (sm _ F : Realizes R (f ∘ u))
  have E := ((G.times J).plus Y : Realizes r H)
  have e₁ := (sm _ E : Realizes R (H ∘ u))
  have h₁ : R.Has (fun i:Z=>hat i.1 i.2) := onboard_hat _ χ.meter
  have tic := sm _ (gatherMask F G J Y)
  -- first compose restructuring vector using q
  have v0 := (h₁.pair tic).thenDo
    (Poly.push ([]:Raw 2) ([]:Tally) (facile (0:Fin 2)).poly)
  let Q := π f g j y
  have y₁ (i:I) (v:B i) :
      Code.polyPush (Iter.pick (0:Fin 2)) (hat i v,Curtain.paint (Q i)) =
        Axon.alpha (layBit _ ((d i).cast v) ∘ Q i) := by
    unfold Code.polyPush Curtain.paint
    rw [List.map_ofFn]
    apply congrArg List.ofFn
    funext t
    exact Curtain.peek0 ((d i).cast v) ((Q i) t)
  let bits (i:I) (v:B i) := layBit _ ((d i).cast v) ∘ Q i
  have p₁ : R.Has (fun i:Z=> Axon.alpha (bits i.1 i.2)) := by
    exact (show R.Has _ from by
      convert v0 using 1
      all_goals try with_reducible_and_instances rfl
      funext i; exact (y₁ i.1 i.2).symm)
  -- then harvest twice i,v indexes
  let D1 := f ∘ u
  let d2 := H ∘ u
  let r₀ := signal D1 f₁
  let v₁ := at_ D1
  have h₂ := landing D1 f₁ _ e₁
  let D₂ := d2 ∘ v₁
  let r₁ := signal D₂ h₂
  let v₂ := at_ D₂
  have n₂ := landing D₂ h₂ _ (floor_ D1 f₁)
  have n₃ := floor_ D₂ h₂
  have v₂' := landing D₂ h₂ _ h₂
  have e0 := ((n₂.times v₂').plus n₃)
  -- e0 = c*Ht + spot index.
  let bitY : Across D₂ → Raw 2 := fun i=> Axon.alpha (bits (v₁ (v₂ i)).1 (v₁ (v₂ i)).2)
  have E1 : r₁.Has bitY := by
    exact sendRoof _ _ _ (sendRoof _ _ _ p₁)
  have j₀ := (E1.pair e0).ez (facile (0:Fin 2))
  -- rewrite
  have M (i:Z) (q:Fin (D1 i)) (s:Fin (d2 i)) :
      Iter.pick (0:Fin 2) (Axon.alpha (bits i.1 i.2), tally (q.val*d2 i + s.val))= (legend i.2 q s:Fin 2) := by
    let z : Fin (L i.1) := finProdFinEquiv (q,s)
    rw [show (q.val*d2 i+s.val)=z.val from ?_]
    have ePick : Iter.pick (0:Fin 2) (Axon.alpha (bits i.1 i.2), tally z.val) =
        (bits i.1 i.2 z : Fin 2) :=
      Iter.entry (fun a : Fin (L i.1) => (bits i.1 i.2 a : Fin 2)) z (0:Fin 2)
    calc
      _ = bits i.1 i.2 z := ePick
      _ = _ := by
        dsimp only [bits,Function.comp_apply]
        obtain ⟨a,e⟩ := (knot (g i.1) (j i.1) (y i.1)).surjective s
        unfold Q
        rw [show z=packR (f i.1) _ _ _ (q,a) by unfold z; rw [← e]; rfl,π,gather,
          Equiv.trans_apply, Equiv.symm_apply_apply]
        unfold d; rw [renders]; exact (wears i.2 (q,a) |>.symm.trans (by rw [e]))
    change _=s.val+d2 i*q.val
    ring
  let v (i:Z) (z:Fin (D1 i)) := Axon.alpha (legend i.2 z)
  apply harvest D1 f₁ v
  apply harvest (X:=Fin 2) D₂ h₂ (fun i (z:Local D₂ i)=> (legend i.1.2 i.2 z:Fin 2))
  have U (i:Across D₂) := M (v₁ (v₂ i)) (v₂ i).2 i.2
  -- simplify
  change @Regime.Has _ (Fin 2) r₁ Bits.finCodec
    (fun i : Across D₂ => (legend i.1.1.2 i.1.2 i.2 : Fin 2))
  change @Regime.Has _ (Fin 2) r₁ Bits.finCodec (fun i : Across D₂ =>
    Iter.pick (0:Fin 2) (Axon.alpha (bits (v₁ (v₂ i)).1 (v₁ (v₂ i)).2),
      tally ((v₂ i).2.val * d2 (v₁ (v₂ i)) + i.2.val))) at j₀
  simp_rw [U] at j₀
  exact j₀
theorem testimony :
    Strip.Trace r (zone p t f g j y) (fun _ a=> send (terms a)) := by
  have E := register f g j y F G J Y
  let v := (Trace.always h.prefix_.station (send false)).product
    (E.product (Trace.always h.trail.station (send false)))
  let u (_i:I) (x : Hook.group p t f g j y _i) := (false,terms x,false)
  exact Curtain.aims u v _ Easy.snd.fstCompose.poly
end
end Hook

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Hook_Gloss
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
variable (p t:I→Tape) (f g j y w : I→ℕ) (h : ArrayCards r p t w)
    (F:Realizes r f) (G:Realizes r g) (J:Realizes r j) (Y:Realizes r y)

noncomputable section
variable {n m : ℕ}
theorem paired_fn {v : ℕ}
    (x:Fin v→Word) (y:Fin v→ Raw 2) :
    lock id ([]:Word) ([]:Raw 2) (List.ofFn x,List.ofFn y)=
    List.ofFn (fun i => (x i,y i)) := by
  have e {A : Type} (x:Fin v→A) : (Strip.Series.natural v).tab x=List.ofFn x := by
    change List.map x (List.ofFn id)=_
    rw [List.map_ofFn]; rfl
  simp only [← @e Word,← @e (Raw 2),← @e (Word × Raw 2)]
  exact Code.paired id x y (Series.natural v) ([]:Word) ([]:Raw 2)
theorem wrap_val (i : Fin n) (q : Fin m → Word) (z : Scr (Fin m) n) :
    Bits.value (target_ i q z)= θ i (Bits.value ∘ q) z % 2^n := by
  unfold target_ wrap
  dsimp only
  change Bits.value (Bits.sized n _)=_
  rw [Bits.sized_low,shift_value, paired_fn]
  simp only [box,tally_length,sumN,Code.polyPush,List.map_ofFn]
  rw [(gain ..).2]
  simp only [Bits.value_nil,add_zero,List.map_ofFn,Function.comp_def,ordinary,List.sum_ofFn] -- ordinary expects box and eta exact?

variable (i:(a:I)→Fin (Ht (g a) (j a) (y a))) (q : (i:I)→Fin (f i)→Word)
variable (Q:r.Has (fun i=>List.ofFn (q i))) (Ih : Realizes r (fun a=> (i a).val))
include h F G J Y Ih Q
theorem offered :
    Strip.Trace r (zone p t f g j y) (fun x a=> send (focus p t f g j y i q x a)) := by
  have t₀ := testimony p t f g j y w h F G J Y
  let A i := baz (p i) (t i) (f i) (g i) (j i) (y i); let Z := Sigma A
  let hat (i:I) (x:A i) := terms x
  apply t₀.tune
  let S := onboard r (fun i x=> send (hat i x)) t₀.meter
  have E : S.Has fun i:Z=> hat i.1 i.2 := onboard_hat _ t₀.meter
  have sm {A} [Codec A] (v:I→A) (z:r.Has v) : S.Has (v ∘ Sigma.fst) :=
    onboard_small _ t₀.meter _ z
  exact (((sm _ Ih).pair (sm _ ((G.times J).plus Y))).pair ((sm _ Q).pair E)).thenDo polyWrap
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
variable {I J W A X: Type} [Codec X] (d₀:X) [Fintype J] [DecidableEq J] [Fintype W] (dl : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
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

-- note consumes allows program depending on i runtime but NO header w, A₀ algorithm must rely on mark & kernel alignment or include precision/scale as part of factor via X, e.g. Y₀ i b carries table width t₁ and common tags. output.
variable (d : Register g j y w U X₀ A₀ Y₀ L g₁)
-- tasks estimates. Input r.h × (bank × rain).
noncomputable section

variable (P0:I→Tree) (z₀ : Drive r (listB p t f g j y) U (P0) (send ∘ X₀))
include h F G J₁ Y O d b u z₀ d₀

omit u in
theorem control :
    let Z := zone p t f g j y
    let Pd := together r.header P0
    Rip r (listB p t f g j y) U Pd
      (stackRun Z fun i a_=> send (zenith f g j y a o Y₀ i (browser (p:=p i) (t:=t i) a_).2)) := by
  let Z := zone p t f g j y
  let N := listB p t f g j y
  let Pd := together r.header P0
  let W (i:I) := focus p t f g j y a o i
  have k : Strip.Trace r Z (fun i a=> send (W i a)) := offered p t f g j y w h F G J₁ Y a o O b
  obtain ⟨C,c⟩ := d.fare
  have C1 : ∃ D:ℕ,∀i (x:baz (p i) (t i) (f i) (g i) (j i) (y i)),((X₀ i).length+1)*size (W i x) ≤ D*(U i+1) := by
    refine ⟨2*C,fun i x=>?_⟩
    rw [size_word,show (W i x).length=Ht _ _ _ from wrap_len ..]; specialize c i
    nlinarith
  have A := Ask.deal Z X₀ W (show Rip r N U Pd (fun i=> send (X₀ i)) from z₀)
    (Drive.fetch k.valid.1 z₀.used) k d.volume C1 d₀
  have j (i e) :
      Ask.label d₀ (W i e) (X₀ i)=zenith f g j y a o Y₀ i (browser (p:=p i) (t:=t i) e).2 := by
    have v : Bits.value (W i e)< 2^(Ht (g i) (j i) (y i)) := by
      have q := Bits.value_lt (W i e)
      rw [show (W i e).length=Ht (g i) (j i) (y i) from wrap_len ..] at q
      exact q
    rw [Ask.Table.value d₀ (Y₀ i) _ _ (d.correct i) (d.full i _ v)]; unfold W focus; rw [wrap_val]
    rfl
  simp_rw [j] at A
  exact A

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
variable {I J W A X: Type} [Codec X] (d₀:X) [Fintype J] [DecidableEq J] [Fintype W] (dl : Guild J W A Motif.sigma) (R₁ : Series W)
variable (p t : I→Tape) (f g j y w U : I→ℕ) {T:I→Type} (z:(i:I)→Series (T i)) {r:Regime I}
variable (h : ArrayCards r p t w)
variable (F: Realizes r f) (G:Realizes r g) (J₁:Realizes r j) (Y:Realizes r y)
variable (u:∀ i,((z i).count+1)*(w i+1)≤U i)
variable (K e m : I→ℕ) (data_ : Slice r (norm f g j y) K e m w)

include F G J₁ Y
theorem refl_told :
    r.Has fun i=> Curtain.paint (@refl (f i) (Ht (g i) (j i) (y i))) := by
  let n i := Ht (g i) (j i) (y i)
  let E := norm f g j y
  have fE := realizes_n F G J₁ Y
  have v := landing E fE n ((G.times J₁).plus Y)
  have j0 := floor_ E fE
  unfold Curtain.paint
  simp_rw [code_]
  exact harvest E fE _ (((j0.dividing v).times v).plus (v.minused ((j0.rem v).plus (Realizes.fix 1))))
include h dl R₁ u data_

omit h dl R₁ u data_ F G J₁ Y in
theorem m_r {f v:ℕ} (x : Fin f→Block 2 v) (i a) :
    let z := atoms f v
    let w := (layBit _).symm ((layBit _ (z.cast x)) ∘ refl)
    (layBit v) (z.cast.symm w i) a = Axon.refl_ ((layBit v) (x i)) a := by
  dsimp only
  let z := atoms f v
  rw [← after ((atoms f v).cast.symm _) i a,Equiv.apply_symm_apply,Equiv.apply_symm_apply,Function.comp_apply,radiant i a,after]; rfl

end
end Hook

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

theorem side_le (n i) :
    room n ≤ side n i ∧ side n i ≤ wall n := by
  rw [sides]; split <;> have h:=room_le n <;> omega

end Param

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Season
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Halo.numeralP _root_.OAI.Computability.IntegerMultiplication.Halo.numeralR _root_.OAI.Computability.IntegerMultiplication.Halo.numeralS _root_.OAI.Computability.IntegerMultiplication.Halo.originP _root_.OAI.Computability.IntegerMultiplication.Halo.originR _root_.OAI.Computability.IntegerMultiplication.Halo.originS _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Scale
open IntegerMultiplication.Fourier Param Filter

namespace Season
variable {n:ℕ} (h:Season n)
include h
theorem upper (i:Direction n):
    moduli n i.val ≤ side n i.val ∧ side n i.val ≤ 2^paramPrec (lanes n) :=
  ⟨((h.margin i i.isLt).strict (posSide i) (lanes_pos _)).le,
    (side_le n i).2.trans (upright _)⟩
theorem enoughBits :
    2*amount n ≤ modSize n := by
  have t := load_above n
  have p := h.enough
  omega

theorem error (i:Direction n)
    (d : moduli n i≤ side n i)
    {B:ℝ} {f : Arr (moduli n i) ℂ} (p:Bound f B) (e:0≤B) :
    Gap (restore d (D n i) (J n) (K n)
      (dft (side n i) (-(moduli n i:ℤ))
        (sample (moduli n i) (side n i) (D n i) (L n) f)))
      (dft (moduli n i) (side n i) f) (err n*B) := by
  have A:= Fourier.accuracy d (H:=(H0:ℕ)) (by positivity) (d:= lanes n) (by exact_mod_cast h.scatter)
    (h.budget_ i i.isLt) (h.upper i).2 (h.ratio i)
    p e
  apply A.mono
  gcongr
  have V : -(H0:ℝ)*(paramPrec (lanes n):ℝ)=-((H0*P n:ℕ):ℝ) := by unfold P budget paramPrec; push_cast <;> ring
  rw [V]
  refine (tiny (H0*P n)).trans ?_
  unfold err
  gcongr
  all_goals norm_num [H0]
end Season
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Scale_Hoard
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Halo.numeralP _root_.OAI.Computability.IntegerMultiplication.Halo.numeralR _root_.OAI.Computability.IntegerMultiplication.Halo.numeralS _root_.OAI.Computability.IntegerMultiplication.Halo.originP _root_.OAI.Computability.IntegerMultiplication.Halo.originR _root_.OAI.Computability.IntegerMultiplication.Halo.originS _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local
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

variable (h:Season n)
include h
theorem resonances (i: Direction n):
    ∀ a b:Spot (moduli n i),
    |mixTable (side n i) (D n i) (nhood (J n)) (K n) a b| ≤ (2:ℝ)^(4*(ell n+R n+1)) := by
  let d:=lanes n
  let s:= moduli n i
  let t:= side n i
  let D0:= D n i
  obtain ⟨Q,T,M,_,p,-⟩:= Fourier.param_est (s:=s) (t:=t) (d:=d) (H:=(H0:ℝ)) (by positivity)
    (by exact_mod_cast h.scatter) (h.budget_ i i.isLt) (h.upper i).2 (h.ratio i)
  intro a b
  have e:= Fourier.table_bound (l:=nhood (J n)) (K n) a b M
    (by
      apply mul_nonneg (by positivity) (Real.exp_pos _).le)
    (fun i=> (Q i).trans p)
  apply e.trans
  change (2:ℝ)*((2*D0+1)*Real.exp ((R n:ℕ):ℝ)) ≤ _
  have A : D0 ≤ (wall n)^2 := (Nat.div_le_self ..).trans (Nat.pow_le_pow_left
    ((h.upper i).1.trans (side_le n i).2) _)
  have z : (1:ℝ)≤ (2:ℝ)^ell n := one_le_pow₀ (by norm_num)
  have E : ((R n:ℕ):ℝ)=((R n:ℕ):ℝ)*1 := by ring
  have V : Real.exp ((R n:ℕ):ℝ) ≤ (2:ℝ)^(2*R n) := by
    rw [E,Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [exp4]) _
  have P : (D0:ℝ)≤ ((2:ℝ)^ell n)^2 := by exact_mod_cast A
  calc
    _ ≤ (2:ℝ)^3 * (((2:ℝ)^ell n)^2 * (2:ℝ)^(2*R n)) := by
      have B : (2* (2*(D0:ℝ)+1))≤ (2:ℝ)^(3:ℕ)*((2:ℝ)^ell n)^2 := by nlinarith
      nlinarith [mul_le_mul B V (Real.exp_pos ((R n:ℕ):ℝ)).le (by positivity)]
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      apply pow_le_pow_right₀ (by norm_num)
      omega

omit h

include h
theorem careA (i:Direction n) :
    (2*L n+1:ℝ) ≤ wash n := by
  apply le_trans _ (well _)
  have i:= (h.grass i).1.trans_le ((h.upper i).1.trans (side_le n i).2)
  exact_mod_cast (show 2*L n+1 ≤wall n from i)

theorem careB (i:Direction n) :
    (2*(K n*J n)+1:ℝ) ≤ wash n := by
  apply le_trans _ (well _)
  have i:= (h.grass i).2.1.trans_le ((h.upper i).1.trans (side_le n i).2)
  exact_mod_cast (show 2*(K n*J n)+1 ≤wall n from i)
theorem careWeights (i:Direction n) (u:Bool)(a b:Spot (moduli n i)):
    ‖Garden.climate u (mixTable (side n i) (D n i) (nhood (J n)) (K n) a b) (moduli n i)‖ ≤ wash n := by
  have M : (1:ℝ) ≤ moduli n i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (moduli n i))
  cases u with
  | false=>simpa only [wash,Garden.climate,Bool.cond_false,Complex.norm_real,Real.norm_eq_abs] using (resonances h i a b)
  | true=>
    unfold Garden.climate
    rw [Bool.cond_true,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (show 0 ≤ (moduli n i:ℝ) by positivity)]
    exact (div_le_self (abs_nonneg _) M).trans (resonances h i a b)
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
variable {n}
variable (i:(j:I)→Direction (n j))
namespace RoomLine
variable (Q:RoomLine r n i)
include Q
theorem targetSize : Realizes r (t i) := by
  apply (Q.guide.length_ n Q.aux_).pay
  exact (diameter _ Q.localRoom).mono (fun j=> (side_le ..).2)
theorem sourceSize : Realizes r (s i) := by
  apply (Q.guide.size_ n Q.aux_).pay
  exact (diameter _ (targetSize i Q)).mono (fun j=> ((Q.shines j).upper (i j)).1)

open IntegerMultiplication.Fourier
end RoomLine
end Scale

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cap_Straw
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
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
omit h
variable (q:Calendar r n)
variable (a:(i:I)→Direction (n i))
variable (p:Figure r (fun i=>(a i).val))
include q p
theorem calibration :
    Figure r (fun i=>inverse (moduli (n i) (a i)) (base (fun j:Direction (n i)=>moduli (n i) j.val) (a i))) := by
  let d:= lanes ∘ n
  let F i (j:Fin (d i)):=moduli (n i) j
  let D:=q.royalty n
  have t : Realizes r (fun i=>(a i).val) := p.pay
    ((diameter d D).mono (fun i=> (a i).isLt.le))
  let V : RoomLine r n a :=⟨q,t⟩
  let l:=fun i=>F i (a i)
  let M:Realizes r l:= V.sourceSize a
  let L i:=base (F i) (a i)
  have Z:Figure r L := by
    unfold L base
    refine (lists _ D _ ?_).1
    have g:= floor_ d D
    have H:= (q.levels n d D).guide.size_ (n ∘ (Sigma.fst: Across d→I)) g
    have e (i:Across d) : (if i.2< a i.1 then F i.1 i.2 else 1) =
        if i.2.val<(a i.1).val then F i.1 i.2 else 1 := by rfl
    -- simp with e (DecPred defeq)
    have x:= H.variant (.natural 1) ((Figure.of_spoken g).compare_ (Garden.ferryF d D p))
    exact x -- definitional Fin LT?
  unfold inverse
  refine (lists _ M _ ?_).2
  let P:= Garden.ferryF l M Z
  let S: Figure (signal l M) (fun i:Across l=>l i.1):=(Figure.of_spoken (landing l M l M))
  let X:=Figure.of_spoken (floor_ l M)
  exact X.variant (.natural 0) (Garden.ident ((P.multiplied X).modded S) (.natural 1))

omit p
-- recover small length
theorem angles_read (i:I) (a:Direction (n i)):
    Bits.value (Bits.short (P (n i)) (coefficient (d:=lanes (n i)) (fun j:Direction (n i)=>moduli (n i) j.val) a))
      = coefficient (fun j:Direction (n i)=>moduli (n i) j.val) a := by
  let s j:=moduli (n i) ((j:Direction (n i)))
  have e := ((q.shines i).upper a)
  have v : coefficient s a < s a := (coefficient_use (sur n q i) a).1
  rw [Bits.value_short,Nat.mod_eq_of_lt]
  exact v.trans_le (e.1.trans e.2)

end Cap

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Field
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid _root_.OAI.Computability.IntegerMultiplication.Echo.dValid
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.box _root_.OAI.Computability.IntegerMultiplication.Echo.cast_eq _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.unpack _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Echo
open Cap IntegerMultiplication.Fourier Finset Scale Param
variable {d:ℕ} (s:Bounds d)

-- sup norm convenience
theorem segment (a : Square s) {w:ℝ} {x:Along s} (v:Bound x w) (p : ℝ)
    (t:∀ i b c,‖a i b c‖ ≤ p) (e:0≤p) (_z:0≤w) :
    Bound (strand s a x) ((space s:ℝ)*(p^d*w)) := by
  classical
  intro i; unfold strand
  calc
    _ ≤ ∑ _j: Vector_ s, p^d*w := by
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul,norm_prod]
      apply mul_le_mul _ (v _) (norm_nonneg _) (pow_nonneg e _)
      calc
       _ ≤ ∏ _i:Fin d,p := Finset.prod_le_prod (fun _ _=> norm_nonneg _) (fun i _ => t _ _ _)
       _ = _ := by simp
    _ = _ := by rw [sum_const,card_univ,Cap.card,nsmul_eq_mul]

theorem phaseMeasure (q:Fin d→ℤ) {x:Along s} {w:ℝ} (z:0≤w) (t : Bound x w) :

    Bound (sing s q x) ((space s:ℕ)*w) := by
  change Bound (strand s (fun i=> Cap.kernel (q i)) x) _
  simpa only [one_pow,one_mul,sing] using
    segment s (fun i=>Cap.kernel (q i)) t 1 (fun i b c=> (phase_norm ..).le) (by norm_num) z

theorem sensitivity (a b : Square s) {u:ℝ} (hu : 0≤u) (hh:u≤1)
    (ht:∀ i j k,‖a i j k‖≤1) (h:∀ i j k, ‖b i j k-a i j k‖≤u)
    {x:Along s} {v:ℝ} (hx:Bound x v) :
    Gap (strand s b x) (strand s a x) (space s * ((d * (2:ℝ)^d*u)*v)) := by
  classical
  intro i
  unfold strand
  rw [← Finset.sum_sub_distrib]
  let w:ℝ:=d*(2:ℝ)^d*u
  calc
    _ ≤ ∑ j:Vector_ s,w*v := by
      apply norm_sum_le_of_le
      intro j _
      rw [← sub_mul,norm_mul]
      apply mul_le_mul _ (hx _) (norm_nonneg _) (by unfold w; positivity)
      have U := sourced (J:=Fin d) (fun k=> b k (i k) (j k)) (fun k=> a k (i k) (j k))
        hu (fun k=>ht k _ _) (fun k=> h k _ _)
        (fun k=> by
          have t:= norm_add_le (b k (i k) (j k)-a k (i k) (j k)) (a k (i k) (j k))
          rw [sub_add_cancel] at t
          linarith [h k (i k) (j k),ht k (i k) (j k)])
      simpa [w] using U
    _ = _ := by rw [sum_const,card_univ,Cap.card,nsmul_eq_mul]
end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Global
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Halo.numeralP _root_.OAI.Computability.IntegerMultiplication.Halo.numeralR _root_.OAI.Computability.IntegerMultiplication.Halo.numeralS _root_.OAI.Computability.IntegerMultiplication.Halo.originP _root_.OAI.Computability.IntegerMultiplication.Halo.originR _root_.OAI.Computability.IntegerMultiplication.Halo.originS _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local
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
variable {n:ℕ} (h:Season n)
include h
theorem lengths_ (i:Direction n) :
    modulus n i ≤ criterion n i := (h.upper i).1
noncomputable abbrev pitch (i:Direction n) := lengths_ h i

noncomputable def Growing (n:ℕ) (h:Season n) : Square (criterion n) :=
  fun i=> Echo.growing (pitch h i) (D n i) (L n)
noncomputable def Closing (n:ℕ) (u:Bool) (h:Season n) : Square (criterion n) :=
  fun i=> Echo.closing (pitch h i) (D n i) (Scale.J n) (Scale.K n) u
noncomputable def desired (u:Bool) (v:Along (criterion n)) : Along (criterion n) :=
  Cap.strand (criterion n) (Closing n u h)
    (strand (criterion n) (Mounting n u)
      (strand (criterion n) (Growing n h) v))

theorem wished (u) (v) :
    desired h u v=
      strand (criterion n) (fun i=> port (pitch h i) (D n i) (L n) (J n) (K n) u) v := by
  unfold desired
  let s:=criterion n
  have q (A B : Square s) (x:Along s):
      strand s A (strand s B x)=strand s (fun i=>after (A i) (B i)) x :=
    funext (strand_comp s A B x)
  rw [q (Mounting n u),q (Closing n u h)]; rfl

theorem nearly (i:Direction n) (u) (a b:Spot (criterion n i)):
    ‖port (pitch h i) (D n i) (L n) (Scale.J n) (Scale.K n) u a b -
      ideal (s:=modulus n i) (criterion n i) u a b‖ ≤ err n := by
  let s:=modulus n i
  let t:=criterion n i
  let X U:=port (pitch h i) (D n i) (L n) (Scale.J n) (Scale.K n) U
  let Y U:=ideal (t:=t) (s:=s) t U
  have B : ‖X false a b - Y false a b‖≤ err n := by
    unfold X Y
    rw [← tests (port _ _ _ _ _ _) b a,← tests (ideal _ _) b a,
      patience (hk:=(h.grass i).2.1),page_I (pitch h i)]
    simp only [Bool.cond_false,div_one]
    unfold hair; split
    next p =>
      let U := unit b ∘ glue (pitch h i)
      have q : Bound U 1 := by intro x; unfold U Function.comp unit; split <;> simp
      let V:Spot s := ⟨a.val,p⟩
      exact ((h.error i (pitch h i) q zero_le_one) V).trans (by simp)
    simp [Scale.invp n |>.le]
  cases u with
  | false=>exact B
  | true=>
    rw [twin,brothers,← sub_div,← map_sub,norm_div,Complex.norm_conj] -- Complex.norm_conj
    apply le_trans _ B
    have v : 1≤ s := Nat.pos_of_ne_zero (NeZero.ne _)
    apply div_le_self (norm_nonneg _)
    rw [Complex.norm_natCast]; exact_mod_cast v

theorem exterior (f:Along (modulus n)) (u:Bool):
    Exact n u (shell f)=shell (source n u f) := by
  let k:Square (modulus n) := fun i x y=>
    kernel (bif u then -(criterion n i:ℤ) else (criterion n i:ℤ)) x y /
      (bif u then ((modulus n i):ℂ) else 1)
  have eq : Exact n u (shell f) = shell (m:=criterion n) (strand _ k f) :=
    extension (n:=modulus n) (m:=criterion n) (fun i=>pitch h i) k f
  rw [eq]
  congr 1
  funext i
  unfold k strand source sing; unfold strand
  classical
  cases u
  · simp
  simp only [Bool.cond_true]
  rw [Finset.sum_div]
  refine sum_congr rfl fun j _=> ?_
  rw [prod_div_distrib]
  unfold space modulus
  rw [Nat.cast_prod]
  ring

end Echo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Echo_Stability
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.IntegerMultiplication.Halo.numeralP _root_.OAI.Computability.IntegerMultiplication.Halo.numeralR _root_.OAI.Computability.IntegerMultiplication.Halo.numeralS _root_.OAI.Computability.IntegerMultiplication.Halo.originP _root_.OAI.Computability.IntegerMultiplication.Halo.originR _root_.OAI.Computability.IntegerMultiplication.Halo.originS _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local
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
theorem readLoad :
    Cap.space (criterion n) ≤ 2^P n := by
  change landscape n ≤ _
  rw [h.volume]
  unfold load
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (split_hi n) (wall_small n)
theorem read_r :
    ((Cap.space (criterion n)):ℝ)≤ hi n 1 := by simpa [hi] using
    (show ((Cap.space (criterion n)):ℝ) ≤ (2:ℝ)^P n by exact_mod_cast readLoad h)

theorem alias_ (u) (x : Along (criterion n)) {B:ℝ} (v:Bound x B) (q:0≤B):
    Gap (desired h u x) (Exact n u x) (err n*hi n 4*B) := by
  have e:= sensitivity (criterion n)
    (fun i=> ideal (s:=modulus n i) (criterion n i) u)
    (fun i=> port (pitch h i) (D n i) (L n) (J n) (K n) u)
    (invp n).le (err1 n)
    (fun i a b=> consts_n i u a b)
    (fun i a b=> nearly h i u a b)
    v
  rw [wished]
  apply e.mono
  have L : lanes n ≤ P n := Nat.le_self_pow (by decide) _
  have a : (2:ℝ)^lanes n ≤ hi n 1 := by unfold hi; apply pow_le_pow_right₀ (by norm_num); omega
  have b : (lanes n:ℝ)≤ hi n 1 := le_trans
    (by exact_mod_cast (Nat.lt_pow_self (a:=2) (n:=lanes n) (by decide)).le) a
  have E : 0≤err n:=(invp _).le
  calc
    _ ≤ hi n 1*(hi n 1*hi n 1*err n*B) := by
      gcongr
      all_goals first| linarith [hi1 n 1]|exact read_r h
    _ = err n*hi n 3* B := by rw [show hi n 3 = hi n (1+1+1) from rfl,← heightA,← heightA]; ring
    _ ≤ _ := by gcongr; exact hi_mono _ (by decide :3≤4)

theorem perfection (u) (x:Along (criterion n)) {B:ℝ} (v:Bound x B) (q:0≤B):
    Bound (Exact n u x) (hi n 1*B) := by
  have h₁ := segment (criterion n) (fun i=>ideal (s:=modulus n i) (criterion n i) u)
    v 1 (fun i z b=>consts_n i u z b) zero_le_one q
  apply h₁.mono
  rw [one_pow,one_mul]
  exact mul_le_mul_of_nonneg_right (read_r h) q
theorem perfectionGap (u) (x y:Along (criterion n)) {B:ℝ} (v:Gap x y B) (q:0≤B):
    Gap (Exact n u x) (Exact n u y) (hi n 1*B) := by
  have t:= perfection h u (x-y) v q
  change Bound (Exact _ _ x - Exact _ _ y) _
  unfold Exact at *; rw [← strand_sub]
  exact t
end
end Echo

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

-- grid actual A/B passes across one dimensional input. compute.
noncomputable section
variable (H:Season (n p))
include T H
variable (i:Direction (n p))
noncomputable def extend_ (x:val_ n p i) (j : Spot (N n p i)) :=
  ∑ l∈rad (Scale.L (n p)),
    punch (x (Echo.glue (pitch H i) (Fourier.nextSample j l)))
      (P.widen p i j (Fourier.nextSample j l))
noncomputable def close_ (u:Bool) (x:val_ n p i) (b:Spot (N n p i)) :=
  hair (s:=S n p i) (fun b=>
    ∑ l∈rad (Scale.K (n p)*Scale.J (n p)), let q:= Echo.pk (Scale.K (n p)) (Scale.J (n p)) b l
                                           punch (x (Fourier.pick (S n p i) (N n p i) (pitch H i) q))
                                             (P.narrow u p i b q)) b

omit T in
theorem size_A:
    ((rad (Scale.L (n p))).card:ℝ) ≤ wash (n p) := by
  rw [rad_card]; push_cast; exact careA H (cursor _)
omit T in
theorem size_B:
    ((rad (Scale.K (n p)*Scale.J (n p))).card:ℝ) ≤ wash (n p) := by
  rw [rad_card]; push_cast; exact careB H (cursor _)

theorem a_rule :
    Row (Growing (n p) H i) (extend_ n P p H i) := by
  let I := n p
  let A := rad (Scale.L I)
  have evolve (x:val_ n p i) (j : Spot (N n p i)) (B:ℝ)
      (X:Bound (look I∘ x) B) (v:1≤B)(h:B≤hi I 800):
      ‖look I (extend_ n P p H i x j)‖≤ B*flare I ∧
      ‖look I (extend_ n P p H i x j) - Echo.page (Growing I H i) (look I ∘ x) j‖≤ err I*(B*flare I) := by
    let z (l:ℤ):=nextSample (s:=S n p i) j l
    let b (l:ℤ):= Echo.glue (pitch H i) (z l)
    let c (l:ℤ):=win (Scale.D I i) j (z l)
    let E (l:ℤ):=P.widen p i j (z l)
    have H1:= ember A (fun l=>x (b l)) E c v h (fun i _=>X _) (fun i _=>(win_bound ..).trans (wash1 _))
      (fun i _=> T.A _ ..) (size_A n p H)
    have a : page (Growing I H i) (look I ∘ x) j=∑ l∈A,c l*look I (x (b l)) :=
      page_A (pitch H i) (Scale.D I i) (Scale.L I) (look I ∘ x) j
    -- cheap conv only given selected argument
    exact ⟨H1.1,le_trans (le_of_eq (congrArg (fun g=> ‖look I (extend_ n P p H i x j)-g‖) a)) H1.2⟩
  refine {
    value:=fun B f i j t w=> (evolve f w B t i j).1
    quality:=fun B f i j t w=> (evolve f w B t i j).2
    ideal:=?_ }
  intro B f x t j
  unfold Growing
  rw [page_A]
  let a:Finset ℤ:=rad (Scale.L (n p))
  let v (u:ℤ):=nextSample (s:=S n p i) j u
  let z (u:ℤ):=win (D (n p) i) j (v u)
  exact ward n p a (fun l=>f (glue (pitch H i) (v l))) z (size_A n p H)
    (fun _ _=> (win_bound ..).trans (wash1 _)) (fun _ _=> t _) x

theorem b_rule (u:Bool):
    Row (Closing (n p) u H i) (close_ n P p H i u) := by
  let I:=n p
  let R:=rad (Scale.K I * Scale.J I)
  let A (b:Spot (S n p i)) (l:ℤ):= Echo.pk (Scale.K I) (Scale.J I) b l
  let Y b l:=Garden.climate u (mixTable (N n p i) (D I i) (nhood (Scale.J I)) (Scale.K I) b (A b l)) (S n p i)
  let v b l:= pick (S n p i) (N n p i) (pitch H i) (A b l)
  have E (x:val_ n p i) (B:ℝ) (s:Bound (look I ∘ x) B) (w:1≤B) (t:B≤hi I 800)
      (b:Spot (S n p i)):
      let U := ∑ l∈R,punch (x (v b l)) (P.narrow u p i b (A b l))
      ‖look I U‖≤ B*flare I ∧
        ‖look I U-∑ l∈R,Y b l*(look I ∘ x) (v b l)‖≤err I*(B*flare I) :=
    ember R (fun l=> x (v b l)) (fun l=> P.narrow u p i b (A b l)) (Y b)
      w t (fun l _=> s _) (fun l _=> careWeights H i u b _) (fun l _=> T.B _ _ ..) (size_B n p H)
  constructor
  · intro B f V Q t a
    unfold Function.comp close_ hair; split
    next h=> exact (E f B t V Q ⟨a.val,h⟩).1
    simp only [lookingZero,norm_zero]
    exact mul_nonneg (by linarith) (by linarith [flare1 (n p)])
  · intro B f S_ Q t a
    unfold Function.comp Closing close_
    rw [page_B]
    unfold hair; split
    next h=> exact (E f B t S_ Q ⟨a.val,h⟩).2
    simp only [lookingZero,sub_self,norm_zero]
    exact mul_nonneg (invp _).le (mul_nonneg (by linarith) (by linarith [flare1 (n p)]))
  intro B f V t a
  unfold Closing; rw [page_B]; unfold hair; split
  next h =>
    exact ward n p R (fun l=> f (v ⟨a.val,h⟩ l)) (Y ⟨a.val,h⟩) (size_B n p H)
      (fun l _=> careWeights H ..) (fun _ _=>t _) V
  simp only [norm_zero]; exact mul_nonneg V (by linarith [flare1 (n p)])
end
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Brigade
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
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
variable {n}
variable (k:Square (criterion n)) (p:Plans n) (h:∀ i,Row (k i) (p i))
include h

theorem release {B:ℝ}(x:Farm n)(t:1≤B)(z:B≤ hi n 750)(v:Bound (array_ n x) B):
    let Y:= brisk n p (Measure (lanes n)) x
    Bound (array_ n Y) (B*hi n 26) ∧ Gap (array_ n Y)
      (strand (criterion n) k (array_ n x)) (err n*hi n 27*B) := by
  obtain ⟨S,D,E⟩:=measure_specs (lanes n)
  have H (a:ℕ)(v:a≤lanes n): flare n^a≤ hi n 26 :=
    (pow_le_pow_right₀ (flare1 n) v).trans (flareBound n)
  have K := H (Measure (lanes n)).length S.le
  have q:=odeon k p h (Measure (lanes n)) x t ((mul_le_mul z K (pow_nonneg (by linarith [flare1 n]) _) (by linarith)).trans
    ((le_of_eq (heightA n _ _)).trans (hi_mono n (by decide :750+26 ≤800)))) v
  refine ⟨q.1.mono (by gcongr), ?_⟩
  rw [← Echo.schedule k _ _ D E]
  refine q.2.mono ?_
  have t0: lanes n ≤ P n:= Nat.le_self_pow (by decide) _
  have h : (lanes n:ℝ) ≤ hi n 1 := by
    unfold hi
    rw [one_mul]
    exact_mod_cast le_trans t0 (Nat.lt_pow_self (a:=2) (by decide)).le
  rw [S] at *
  calc
    _ ≤ hi n 1*err n*(B*hi n 26) := by
      have v:= (invp n).le; have T:=hi1 n 1; have W:=flare1 n; gcongr
    _ = _ := by rw [show hi n 27 = hi n 1*hi n 26 from (heightA n 1 26).symm];ring
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Pipe
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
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

include spark
theorem mMount (u:Bool){x y:Land n}{B:ℝ}(t:0≤B)(e:Gap x y B):
    Gap (strand (criterion n) (Mounting n u) x) (strand (criterion n) (Mounting n u) y)
      (hi n 1 *B) := by
  change Bound (strand (criterion n) (Mounting n u) x-strand (criterion n) (Mounting n u) y) _
  rw [← Echo.strand_sub]
  exact (Echo.phaseMeasure _ (fun i=>bif u then (modulus n i :ℤ) else -(modulus n i:ℤ)) (x:=x-y) t e).mono
    (by gcongr; exact read_r spark)

omit spark
variable {I:Type} (r:I→ℕ) (z:Faculty r) (v:I) (h : Season (r v)) (t:z.quality r)
noncomputable abbrev enlarged : Plans (r v):= fun i=> extend_ r z v h i
noncomputable abbrev settled (u:Bool) : Plans (r v):= fun i=> close_ r z v h i u
noncomputable def ray (x:Organ (r v)) (u:Bool) : Farm (r v)→Farm (r v) :=
  let m:=Measure (lanes (r v))
  (brisk (r v) (settled r z v h u) m) ∘ x.rite u ∘
    brisk (r v) (enlarged r z v h) m

theorem seqFlow (k : Square (criterion n))(p:Plans n)
    (H:∀i,Row (k i) (p i)):
    Flow 750 26 27 (brisk n p (Measure (lanes n))) (strand (criterion n) k) where
  norm_ B u v x t:= (release k p H x u v t).1
  delta B u v x t:= (release k p H x u v t).2.mono (le_of_eq (by ring))
  normal B u x y t:= by
    let M:=Measure (lanes n)
    have E:=assured k p H x y M u t
    dsimp only at E
    have Z:=measure_specs (lanes n)
    rw [Echo.schedule k _ _ Z.2.1 Z.2.2, Echo.schedule k _ _ Z.2.1 Z.2.2] at E
    unfold M at E; rw [Z.1] at E
    exact E.mono (mul_le_mul_of_nonneg_left (flareBound n) u)

include h
theorem angleFlow {x:Organ (r v)} (q:Angled _ x) (i:Bool):
    Flow 700 16 32 (x.rite i) (strand (criterion (r v)) (Mounting (r v) i)) where
  norm_ _ _ _ _ _:= q.norms _ _ _ (by assumption) (by assumption) (by assumption)
  delta _ u v x t:=(q.error _ _ x u v t).mono (le_of_eq (by ring))
  normal B u x y t:= (mMount h _ u t).mono (by rw [mul_comm]; gcongr; exact hi_mono _ (by decide:1≤16))

include t
theorem travel (x:Organ (r v))(w:Angled (r v) x)(i:Bool):
    Flow 500 68 198 (ray r z v h x i) (desired h i) := by
  let N:=r v; let q:=hi N
  have A:=seqFlow (n:=N) (Growing N h) (enlarged r z v h) (a_rule r z t v h)
  have B:=seqFlow (n:=N) (Closing N i h) (settled r z v h i) (fun j=>b_rule r z t v h j i)
  have C:=(angleFlow r v h w i).chain B 700 (by decide) (by decide)
  have Q:= A.chain C 500 (by decide) (by decide)
  change Flow 500 68 _ (ray r z v h x i) (desired h i) at Q
  -- 32+27+16+26+1=102; 27+102+26+42+1=198
  exact Q
end
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Color
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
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
noncomputable section

theorem trueExpansion (x:xy k f→ℂ) (v:xy k f):
    trueC q x v=
      ∑ y:xy k f,(∏ i,Cap.kernel (-(Grid.Qu q i)) (v i) (y i))* x y := by
  unfold trueC Axon.mDFT Cap.kernel
  change ∑ y:xy k f,(∏ i,Axon.R k (Qu q i*_*_))* x y=_
  simp only [neg_neg]

theorem days (t:(f+2)*k≤P n):
    (2^k:ℝ)^f ≤ hi n 1 := by
  unfold hi; rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem colorNorm {B:ℝ} (p:0≤B) (x y:xy k f→ℂ) (e:Gap x y B) (t:(f+2)*k≤P n):
    Gap (trueC q x) (trueC q y) (B*hi n 1) := by
  classical
  intro z; rw [trueExpansion,trueExpansion, ← Finset.sum_sub_distrib]
  let l(v:xy k f):= ∏ i,Cap.kernel (-(Grid.Qu q i)) (z i) (v i)
  change ‖∑ v:xy k f,(l v*x v-l v*y v)‖ ≤ _
  have o (v:xy k f):‖l v‖=1:=by simp [l,norm_prod,Cap.kernel,phase_norm]
  calc
    _ ≤ ∑ v:xy k f,B := norm_sum_le_of_le _ (fun v _=> by
      rw [← mul_sub,norm_mul,o]; simpa only [one_mul] using e v)
    _ = (2^k:ℝ)^f*B := by simp [xy,Spot]
    _ ≤ _ := by rw [mul_comm]; gcongr; exact days t

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Group
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.look_s _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r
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
include h
theorem pricedA (i: Scouts n):
    Bits.value (wordA n i)=modulus n (rook i):=
  pricedN h (rook i) (rook_f _)
theorem mint (b:ℕ→ Cone.G n)
    (a:∀ i:Fin (wall n), ‖Cone.look n (b i)-Axon.R (ell n) (i.val:ℕ)‖ ≤err n)
    (i:Fin (room n)):
    ‖Cone.look n (shortBank b i)-Axon.R (reach n) (i.val:ℕ)‖ ≤ err n := by
  have e:slack n+reach n=ell n:=by have v:=h.shortWidth; omega
  let S:= 2^slack n
  have v : S*i.val < wall n := by
    change _ < 2^ell n
    rw [← e,pow_add]
    exact Nat.mul_lt_mul_of_pos_left i.isLt (by unfold S; positivity)
  have w:=a ⟨_,v⟩
  suffices Axon.R (ell n) ((S*i.val:ℕ):ℤ) = Axon.R (reach n) (i.val:ℤ) by rw [this] at w; exact w
  unfold Axon.R phase S
  rw [← e,pow_add]; congr 1
  push_cast
  field_simp

end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Halo_Strand
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value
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
noncomputable abbrev Kz (v u:dayV n):ℂ:=kernel (-(modulus n (rear h):ℤ)) v u

theorem scanA : Fo h a (uX h x y z)=∑ v,Kx x v * a (uX h v y z) := by
  change xy (ell n) (Focn n) at x
  change orbit (sightA h) (trueC _) a ((sightA h).symm (x,y,z))=_
  rw [cup,trueExpansion]; unfold Kx
  simp_rw [Qu,pricedA h]
  rfl

theorem solo {k:ℕ} (q:Fin 1→Bits.Word) (f:xy k 1→ℂ)(v:Spot (2^k)):
    trueC q f (lonely v)=
      ∑ u:Spot (2^k),kernel (-(Qu q 0)) v u * f (unscrew u) := by
  rw [trueExpansion,← (lonely (k:=k)).sum_comp (fun y=> (∏ i,kernel _ ((lonely v) i) (y i)) * f y)]
  apply sum_congr rfl; intro t _
  rw [Fin.prod_univ_succ]
  simp [lonely,unscrew]
-- each formula
theorem scanB : Fs h a (uX h x y z)=∑ v,Ky h y v * a (uX h x v z) := by
  change Spot (2^reach n) at y
  change orbit (sightB h) (trueC _) a ((sightB h).symm (lonely y,x,z))=_
  rw [cup,solo]; unfold Ky
  rw [show Qu (wordB h) 0=modulus n (near h) from congrArg Nat.cast (pricedN h _ (near_s h))]
  rfl

theorem scanC : Fl h a (uX h x y z)=∑ v,Kz h z v * a (uX h x y v) := by
  change Spot (2^ell n) at z
  change orbit (sightC h) (trueC _) a ((sightC h).symm (lonely z,x,y))=_
  rw [cup,solo]; unfold Kz
  rw [show Qu (wordC h) 0=modulus n (rear h) from congrArg Nat.cast (pricedN h _ (rear_f h))]
  rfl

theorem mounted (b c:Jade n) :
    ∏ i,Mounting n false i (gluer h b i) (gluer h c i)=
      Kx b.1 c.1*Ky h b.2.1 c.2.1 * Kz h b.2.2 c.2.2 := by
  unfold Kx Ky Kz Mounting mounting kernel rep
  rw [productF h]; simp [numeralP]
  simp_rw [rook_f,near_s h,rear_f h]

theorem glen_s : glen h = strand (criterion n) (Mounting n false) := by
  classical
  funext a b
  obtain ⟨⟨x,y,z⟩,rfl⟩ := (prism h).symm.surjective b
  change Fl h (Fs h (Fo h a)) (uX h x y z)=_
  rw [scanC]
  simp_rw [scanB,scanA,mul_sum]
  rw [sum_comm] -- y outside z x
  conv_lhs=> arg 2; ext u; rw [sum_comm] -- y x z
  rw [sum_comm] -- x y z
  unfold strand; rw [sums_ h]
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro w _
  apply sum_congr rfl; intro t _
  change Kz h _ _ * (Ky h _ _ * (Kx _ _ * _)) = ((∏ i,Mounting n false i (gluer h (x,y,z) i) (gluer h (v,w,t) i))*a (uX h v w t))
  rw [mounted]
  ring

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
noncomputable abbrev tilt := finCongr (congrArg (2^· : ℕ→ℕ) (breadth h))
noncomputable abbrev core : xy (altN n) (Focn n) ≃ primeV n where
  toFun x:= tilt h ∘ x
  invFun x:= (tilt h).symm ∘ x
  left_inv _x:= funext fun _i=> (tilt h).symm_apply_apply _
  right_inv _x:=funext fun _i=> (tilt h).apply_symm_apply _

noncomputable abbrev clause (n:ℕ) := residue nilN padN Focn Param.batches chunk border n
noncomputable abbrev skirt0 (n :ℕ) := rowL nilN padN Focn Param.batches chunk border n
noncomputable abbrev transform (v : clause n) : Floor n :=
  (core h (pixel v.2), (Ceye n).cast v.1.2)

theorem floor_eq (v) :
    (alignFloor h).cast v=transform h (skirt0 n v) := by
  refine Prod.ext ?_ rfl
  funext i
  change (Xeye h).cast _ i= _
  rw [installs]
  rfl

noncomputable abbrev dimensions (n:ℕ):=Hook.pos nilN padN Focn Param.batches chunk border n
noncomputable abbrev harness (x:Farm n): Datum nilN padN Focn Param.batches chunk border Scale.W (T:=dayV) n :=
  fun v z=>x (uX h (transform h v).1 (transform h v).2 z)
theorem plate (x:Farm n):
    stripe (outline n) (fun v:dimensions n=> stripe (Peace n) (fun z=>
      send (Dusk.mark ((harness h x) (skirt0 _ v) z))))=singlet h x := by
  rw [show singlet h x=stripe _ _ from rfl,(alignFloor h).packet]
  -- use extent
  apply congrArg (stripe _)
  funext a
  change _=stripe (Peace n) (fun z=> send (coda n x (uX h ((alignFloor h).cast a).1 ((alignFloor h).cast a).2 z)))
  rw [floor_eq h]
  rfl
end
end Halo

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
variable {I:Type}
variable (n:I→ℕ)
noncomputable abbrev boat (i:I) : Fin (Hf n i)→Bits.Word:=wordA (n i)
end
end Halo

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Pilot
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

variable {Y:Type}
theorem w_l [Codec X] (f:Face (k+1)→X) (a:X):
    (lock duo a a ((PhaseL k).tab (fun v=> f (fan v 0)),(PhaseL k).tab (fun v=> f (fan v 1)))).flatten=
    (PhaseL (k+1)).tab f := by rw [paired,woven f]
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Club
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
theorem szSlump (x:Fin t→Grain w):(Code.size (slump x))≤ t*(8*(w+1))+1 := by
  let v : (x:Fin t→Grain w)→Fin t→Tree:=fun x i=>send (Dusk.mark (x i))
  have h(x:Fin t→Grain w): stripe (Series.natural t) (v x)=send (slump x):= by
    dsimp only [v]; rw [stripe_eq']; unfold slump Series.tab Series.natural
    dsimp only [Series.fixed,List.finRange]
    simp [List.map_ofFn]
    rfl --?
  unfold Code.size
  rw [← h]
  have u:= stripe_size (Series.natural t) (v x) (8*(w+1)-1) (fun j=>by
    change Code.size (Dusk.mark _)≤_
    rw [Dusk.volume]; omega)
  rw [Series.count_natural,show 8*(w+1)-1+1=8*(w+1) by omega] at u; exact u
-- ledger need const per bit
theorem sheets (x:Deck k t w):
    size (card x) ≤ 16*2^k*(t+1)*(w+1) := by
  change (send ((PhaseL k).tab _)).count≤_
  rw [← stripe_eq']
  calc
    _ ≤ (PhaseL k).count*(t*(8*(w+1))+1+1)+1 :=
      stripe_size _ _ _ (fun j=>szSlump _)
    _ ≤ _ := by
      rw [phase_size]; have h : 0≤t*w*(2^k):=Nat.zero_le _; nlinarith [Nat.pow_pos (n:=k) (by decide:(0:ℕ)<2)]
theorem tea (v:p≤w+1)(k_: Face k)(a):
    size (item p q b a k_) ≤ 12*(w+1) := by
  unfold item
  rw [size_prod,Dusk.volume,size_tally,tally_length]; omega
theorem tariff (v:p≤w+1) (k): size (rowT p q b k)<32*2^k*(w+1) := by
  change (send ((PhaseL k).tab _)).count<_
  rw [← stripe_eq']
  calc
    _ ≤ (PhaseL k).count*(24*(w+1)+2)+1:= stripe_size _ _ (24*(w+1)+1) (fun j=>by
      change size (shop p q b j)≤_
      rw [shop,size_prod]; dsimp only; have x:=tea p q b v j 0; have e:= tea p q b v j 1; omega)
    _ < _:= by rw [phase_size]; nlinarith [Nat.pow_pos (n:=k) (by decide:(0:ℕ)<2)]
theorem grace (v:p≤w+1)(k):
    size (scroll p q b k) ≤ 32*2^k*(w+1) := by
  induction k generalizing b with
  | zero=> simp [scroll]; omega -- simp omega
  | succ k ih=> rw [scroll,size_cons,pow_succ]
                have := ih (doubleBank b)
                have x:= tariff p q b v k; nlinarith
noncomputable section
open IntegerMultiplication.Morse.Order
theorem rates (i:Order) (x:Deck i.k i.t i.w):
    size (card x) ≤ 16*scale_ i := (sheets _).trans (le_of_eq (by unfold scale_; ring))
theorem menu (i:Order):
    size (scroll i.p i.q i.b i.k) ≤32*scale_ i := by
  calc
    _ ≤ _:=grace i.p i.q i.b i.ok _
    _ ≤ _ := by unfold scale_; have j : 0≤2^i.k*i.t*i.w:=Nat.zero_le _; nlinarith [Nat.pow_pos (n:=i.k) (by decide:(0:ℕ)<2),Nat.zero_le i.t]
theorem board (i:Order):
    (ready i).count ≤ 50*scale_ i := by
  change size (prep i)≤_
  rw [prep,size_prod]; dsimp only
  have := menu i; have := rates i i.x; have := price0 i; omega
theorem school (i:Order):
    (react i).count ≤ 16*scale_ i:=rates i _
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Buckle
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
open Hooked
noncomputable section
theorem parcel (i:Hooked):size (brightD i) ≤ 64*(i.w+1) := by
  have e a:= tea i.p i.q i.b i.v i.z a
  unfold brightD rawD rawC shop
  rw [size_prod,size_prod]; dsimp only; rw [Dusk.volume,Dusk.volume,size_prod]; dsimp only
  linarith [e 0,e 1]
theorem markWay (c:B):
    Carries (Grid.cost (fun i:Hooked=>i.w)) (send ∘ brightD) (fun i=> send (Dusk.mark (blink i.p i.q i.b i.a c i.z))) := by
  let f:Dusk.Pair×Dusk.Pair×card₀→Dusk.Pair:=fun x=>Grid.adjust (brisk c ((x.1,x.2.1),x.2.2))
  let g:Dot×card₀→Dusk.Pair:= fun x=> Grid.adjust (brisk c x)
  have E:Charming g:= (smooth (brisk_easy c)).leads adjust_p
  have e := (E.slide _ 64 parcel).bill
  simpa only [Function.comp_def,bracked,g,rawD,rawC,brightD] using e

theorem packD (r:Panel):
    size (boost r) ≤ 25*(r.w+1) := by
  rw [boost,shop,size_prod]; dsimp only
  have e a:= tea r.p r.q r.b r.ok r.z a
  linarith [e 0,e 1]
theorem big_ (r:Panel):
    (size (article r):ℝ) ≤ 60*lab r := by
  have p: size (article r) ≤60*((r.t+1)*(r.w+1)) := by
    unfold article hint
    rw [size_prod,size_prod]; dsimp only
    have e:=packD r
    have h:=szSlump (r.a (pre 0 r.z))
    have i:=szSlump (r.a (pre 1 r.z))
    nlinarith
  unfold lab Grid.cost
  have t0 : (1:ℝ) ≤ Grid.tax (r.w) := by exact_mod_cast tax_pos ..
  calc
    (size (article r):ℝ) ≤ ((60*((r.t+1)*(r.w+1)):ℕ):ℝ) := by exact_mod_cast p
    _ ≤ _ := by push_cast; have z : (0:ℝ)≤(r.t+1:ℝ)*(r.w+1) := by positivity
                change 60*_≤ 60*((r.t+1:ℝ)*((r.w+1)* tax r.w))
                nlinarith [mul_le_mul_of_nonneg_left t0 z]

-- stage
theorem cross1 (c:B): Carries lab (send ∘ article) (fun r=> send (slump (ground r c))) := by
  -- root projections from article
  let p(i:Panel):=send (article i)
  have s:=Carries.idles walk0 (p:=p) (show Volume lab p from ⟨60,fun i=>by change (size (article i):ℝ)≤_; rw [Nat.cast_ofNat]; exact big_ i⟩)
  have headX := s.chain (Carries.func walk0 s.out Prod.fst Easy.fst)
  have headB := s.chain (Carries.func walk0 s.out Prod.snd Easy.snd)
  -- align pair of rows to individual dots
  let d:Dusk.Pair := ([],[])
  have both:= headX.chain (Carries.func walk0 headX.out (lock id d d) (easy_lock _ Easy.identity d d))
  let X (r:Panel) (i:Fin r.t):=brightD (individual r i)
  have j r: lock id d d (hint r)=List.ofFn (fun i:Fin r.t=>(X r i).1) := by
    unfold hint slump
    rw [← visit, ← visit, ← visit,paired]; rfl
  have B1 : Carries lab p (fun i=>send (List.ofFn (fun k=>(X i k).1))) := by
    simp_rw [← j]; exact both
  have t := B1.chain (Carries.func walk0 B1.out ruler (Easy.ruler Easy.identity))
  let N (r:Panel):=Series.natural r.t
  have z: Carries lab p (fun i=>Tree.fork (send (tally (N i).count)) (send (boost i))) := by
    have q0 := t.twice headB
    simpa only [N,Series.count_natural,ruler,tally,List.map_const',List.length_ofFn] using q0
  have V : ∃ K:ℕ,∀ i:Panel, ((N i).count+1:ℝ)*(send (boost i)).count≤K*lab i := by
    refine ⟨25,fun r=>?_⟩
    rw [show (N r).count=r.t from Series.count_natural _]; unfold lab cost
    change _ * (size (boost r):ℝ) ≤ _ * _
    have z : (1:ℝ)≤ Grid.tax r.w := by exact_mod_cast tax_pos ..
    have w : (size (boost r):ℝ)≤25*((r.w:ℝ)+1):=by exact_mod_cast packD r
    push_cast
    have s : (0:ℝ)≤ r.w:=Nat.cast_nonneg _
    have j : (0:ℝ)≤ r.t:=Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left z (show (0:ℝ)≤(r.t+1:ℝ)*(r.w+1) by positivity)]
  have S := Strip.spread N _ z V
  have B2 : Carries lab p (stackRun N fun i (k:Fin i.t)=> send (X i k).1) := by
    unfold stackRun; simp_rw [stripe_eq',N,visit]; exact B1
  have U0: Carries lab p (stackRun N fun i k=> send (X i k)) :=
    Strip.coalesce _ _ _ B2 S
  let A : (Σ i:Panel,Fin i.t)→Hooked := fun x=>individual x.1 x.2
  let y(r:Panel) (v:Fin r.t):=send (Dusk.mark (ground r c v))
  have s1 : ∀ i:Panel,1≤(↑i.w+1:ℝ)* Grid.tax i.w:=cost_pos _
  have T := Strip.liftoff N (fun i k=> send (X i k)) y (fun i=>(↑i.w+1:ℝ)*Grid.tax i.w) ((markWay c).slide A)
  have M:= U0.chain (T.larger (d:=lab) (by intro i; rw [show (N i).count=i.t from Series.count_natural _]; unfold lab Grid.cost; linarith [s1 i]))
  unfold stackRun at M
  change Carries lab p (fun i=>stripe (N i) (fun k=> send (Dusk.mark (ground i c k)))) at M
  simp_rw [stripe_eq',N,visit] at M
  exact M

theorem cross : Carries lab (send ∘ article) (send ∘ duoR) :=
  (cross1 0).twice (cross1 1)
end
end Morse

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Opus
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Morse.desc _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.length_faceWord _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
variable (i:Lute)
theorem handle_R :
    handle (prep (played i))=parts i := by
  unfold handle
  let t:=PhaseL i.k
  let u(c:B)(v:Face i.k):=slump (i.x (pre c v))
  let e:=shop i.p i.q i.b (k:=i.k)
  let d:Dusk.Pair:=([],[])
  let A:Orb:=([],d)
  have V:card i.x=t.tab (u 0)++t.tab (u 1):= follow_pre ..
  change lock id (([]:Seat),([]:Seat)) (A,A)
    (lock id ([]:Seat) ([]:Seat) (cutLists (ruler (t.tab e),card i.x)),t.tab e)=_
  rw [V,cutEq _ _ _ (by simp),paired,paired]; rfl

theorem funds (x:Lute):
    (size (prep (played x)):ℝ) ≤ 50*nr x := by
  have e:= board (played x); have t:= price1 (played x)
  change size (prep ..)≤_ at e
  exact_mod_cast (e.trans (Nat.mul_le_mul_left _ t))

set_option maxHeartbeats 1000000 in
theorem delivered : Carries nr (ready ∘ played) (fun i=>send (package i)) := by
  have m:=Carries.idles lpos (p:=fun x=>send (prep (played x))) (show Volume nr _ from
    ⟨50,fun i=>by rw [Nat.cast_ofNat]; exact funds _⟩)
  have k:=m.chain (Carries.func lpos m.out handle handle_E)
  have t:=m.chain (Carries.func lpos m.out (fun i:brig=>follow i.1) (by fun_prop))
  let P (i:Lute):= PhaseL i.k
  let X (i:Lute)(v:Face i.k):=send (duoR (part i v))
  have j : Carries nr (ready ∘ played) (stackRun P fun i v=>send (article (part i v))) := by
    unfold stackRun
    simp_rw [stripe_eq']
    simp_rw [handle_R] at k
    exact k
  let r (i:Lute):ℝ:=(i.t+1:ℝ)* Grid.cost (fun (i:Lute)=>i.w) i
  have R(i:Lute):1 ≤ r i:=one_le_mul_of_one_le_of_one_le (by simp) (cost_pos ..)
  have M := liftoff P (fun i v=>send (article (part i v))) X r
    (cross.slide (fun s:Σ i:Lute,Face i.k=>part s.1 s.2))
  have v (i:Lute) : ((P i).count:ℝ)*r i+1 ≤nr i := by
    have A := R i
    change _ ≤ ((2^(i.k+1)*(i.t+1)*(i.w+1)*_ :ℕ):ℝ)
    push_cast
    rw [phase_size]
    push_cast
    have q : (1:ℝ)≤ (2:ℝ)^i.k:= one_le_pow₀ (by norm_num)
    rw [pow_succ]
    have j:= one_le_mul_of_one_le_of_one_le q A
    unfold r Grid.cost at *
    nlinarith -- lambda
  have u := j.chain (M.larger (d:=nr) v)
  let Y (i:Lute):= (P i).tab (fun v=>duoR (part i v))
  have U: Carries nr (ready ∘ played) (send ∘ Y):=by
    unfold stackRun at u
    change Carries _ _ (fun i=>stripe (P i) (fun v=>send (duoR (part i v)))) at u
    simp_rw [stripe_eq'] at u; exact u
  have H:= U.twice t
  exact H.chain (Carries.func (y:=fun i=> (Y i,follow (prep (played i)).1)) H.budget H.out ship2 ship2_E)

set_option maxHeartbeats 850000 in
theorem post_L :
    post ([cure (child i 0),cure (child i 1)],[])= cure (played i) := by
  let F(v:Face (i.k+1)):=slump (fun z=> study (played i) (played i).x v z)
  have Q (b:B)(v:Face i.k):
      (slump (study (child i b) (partialX i b) v))=F (fan v b) := by
    unfold F; congr 1; funext z; exact (thermal i.p i.q i.b (fun v=>i.x v z) v b).symm
  unfold post; dsimp only
  rw [show aliveR ([cure (child i 0),cure (child i 1)])=true from rfl,Bool.cond_true]
  change (lock _ _ _ ((PhaseL i.k).tab _, (PhaseL i.k).tab _)).flatten=_
  refine Eq.trans ?_ (w_l (k:=i.k) F [])
  simp_rw [← Q]
end
end Morse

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
variable {n}
variable {A B C:I→Type}(s:(i:I)→Series (A i))(t:(i:I)→Series (B i))(g:(i:I)→Series (C i))
variable {s t}
variable (s t)

-- compose to triple: stable layout as (s*t)*g
structure Atlas (n:I→ℕ) (s:(i:I)→Series (A i))(t:(i:I)→Series (B i))(z:(i:I)→Series (C i)):Prop where
  l(i):1 ≤ ct s i
  m(i):1 ≤ ct t i
  p(i):1 ≤ ct z i
  total(i): ct s i * ct t i * ct z i≤ton n i
variable {s t g}
variable (s t g)

variable {k:I→ℝ} {p:I→Tree}
theorem conform (v:(i:I)→A i→B i→C i→Tree) (f:Spun n k p (triple s t g v)):
    Spun n k p (raw s t g v):=
  let u : Spun n k p (upper s t g v):=Strip.flatten s t (fun i (u:A i×B i)=>stripe (g i) (v i u.1 u.2)) f
  Strip.flatten (land s t) g (fun i (u:(A i× B i)× C i)=>v i u.1.1 u.1.2 u.2) u

end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Morse_Alex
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

theorem level0 :
    Task (pay ∘ lone) (ready ∘ lone) (dispatch ∘ lone) := by
  let f:brig→List brig×Rows:=fun x=>([],x.2)
  have v:Easy f:=by unfold f; fun_prop
  have s:=v.on (fun i:Tone=>prep (lone i))
  have e i : (dispatch ∘ lone) i = send (f (prep (lone i))) := rfl
  exact (by
    simp_rw [Function.comp_def]; change Task _ _ _
    -- conform
    apply Task.conform (s.bound (b':=pay ∘ lone) 51 (fun i=>by
      change (ready _).count+1≤_
      have e:=(board (lone i)).trans (Nat.mul_le_mul_left 50 (price1 _))
      simp only [Function.comp_apply]; omega))
      (fun _=>rfl) (fun _=>rfl) (fun i=>(e i).symm))
theorem levelN :
    Task (pay ∘ played) (ready ∘ played) (dispatch ∘ played) :=
  delivered.runs.release.conform (fun i=>by change ⌈(pay (played i):ℝ)⌉₊ = pay _; rw [Nat.ceil_natCast])
    (fun _=>rfl) (fun i=>(bills i))

theorem poster :
    Task pay ready dispatch := by
  let v := fun x=> (waveFlag x,x)
  have e := (flagE.pair Easy.identity).on prep
  have d := e.bound (b':=pay) 51 (fun i=> by
    change (ready _).count+1≤_
    have e:=(board i).trans (Nat.mul_le_mul_left 50 (price1 _)); omega)
  simp_rw [sign] at d
  have k := Task.control (X:=Order) (a:=pay) (f:=ready) (g:=dispatch) label
    (by
      choose f h using loneSurj
      have u:=level0.on (fun i:{i:Order//label i=false}=>f i.1 i.2)
      simpa only [Function.comp_def,h] using u)
    (by
      choose f h using playedSurj
      have u:=levelN.on (fun i:{i:Order//label i=true}=>f i.1 i.2)
      simpa only [Function.comp_def,h] using u)
  exact (d.compose k).bound 2 (by intro i; omega)

theorem yellow (i) :
    post (yield_ i)=cure i := by
  cases h:label i
  · obtain ⟨x,rfl⟩:=loneSurj _ h
    exact y_zero x
  obtain ⟨x,rfl⟩:=playedSurj _ h
  unfold yield_ ; simp only [desc,List.map_cons,List.map_nil]
  exact post_L x

theorem census (i):
    (Task.forest react (g_sons i)).count ≤ 40*pay i:= by
  cases h:label i
  · obtain ⟨x,rfl⟩:=loneSurj _ h; change 1≤_; have := price2 (lone x); omega
  obtain ⟨x,rfl⟩:=playedSurj _ h
  rw [desc]
  change (react _).count+((react _).count+1+1)+1 ≤_
  have W (u:B): (react (child x u)).count ≤ 16*pay (played x) :=
    (school (child x u)).trans (Nat.mul_le_mul_left _ (le_trans (price1 _) (child_p ..)))
  have k:=price2 (played x); have :=W 0; have :=W 1; omega

theorem caps (i):
    size (yield_ i) ≤ 60*pay i := by
  change (send _).count ≤ _
  rw [yields]; dsimp only [Tree.count]
  have H := census i
  have U : (restT i).count ≤16*pay i := by
    unfold restT restS; cases label i
    · exact (rates i i.x).trans (Nat.mul_le_mul_left _ (price1 i))
    have := price2 i; change 1≤_; omega
  have :=price2 i; omega
theorem after :
    Task pay (fun i=>Tree.fork (Task.forest react (g_sons i)) (restT i)) react :=
  ((post_E.on yield_).bound 61 (fun i=> by have :=caps i; omega)).conform
    (fun _=>rfl) (fun _=> yields _) (fun _=> congrArg send (yellow _))

-- slack per children layer minimal
theorem bud (i:Order):
    pay i+pay i+1+(Task.forest react (g_sons i)).count+costSum song (g_sons i) ≤ song i := by
  have u:=price2 i; have g:=census i
  cases h:label i
  · obtain ⟨x,rfl⟩:=loneSurj _ h
    rw [show costSum _ _=0 from rfl]
    unfold song; nlinarith
  obtain ⟨x,rfl⟩:=playedSurj i h
  rw [desc] at g ⊢
  change _+(song (child x 0)+(song (child x 1)+0)) ≤_
  have c0:=child_s x 0
  have c1:=child_s x 1
  unfold song; change _+(50*(x.k+1)*pay _+(50*(x.k+1)*pay _+0)) ≤ 50*(x.k+1+1)*pay _
  nlinarith [congrArg ((x.k+1)*·) c0, congrArg ((x.k+1)*·) c1]

/-- arbitrary single-axis FFT tape engine -/
theorem form : Task song ready react := Task.children g_sons restT poster after bud
theorem money :
    Carries (fun i=> (i.k+1:ℝ)*lease i) ready react := by
  let m (i:Order):ℝ:=(i.k+1:ℝ)*lease i
  have e(i):1 ≤ m i:=one_le_mul_of_one_le_of_one_le (by simp) (price3 i)
  refine ⟨(Sized.natural form).adapts e 51 (fun i=>?_),?_⟩
  · change (song i:ℝ)+1≤ 51 * m i
    unfold song; push_cast; have h:= e i; unfold m lease pay scale_ at *; push_cast at * <;> nlinarith
  refine ⟨50,fun i=>?_⟩
  have d : ((ready i).count : ℝ) ≤ 50*lease i := by exact_mod_cast ((board i).trans (Nat.mul_le_mul_left 50 (price1 i)))
  rw [Nat.cast_ofNat]
  apply d.trans
  have g:= price3 i
  have z:(0:ℝ)≤ (i.k:ℝ):=by positivity
  change 50*_ ≤ 50*((i.k+1:ℝ)*lease i)
  nlinarith
end
end Morse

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
theorem price_ (i:I):
    size (pub n len b q i)≤ (32*8193)*P (n i)*midN len i :=
  le_trans (grace _ _ _ (rim (n i)) (len i)) (by
    unfold midN; have e:= Nat.mul_le_mul_left (32*2^len i) (near_ (n i)); nlinarith)
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Moira_Equipo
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

include h
theorem dustB (i:I) :
    dust n (reach ∘ n) (wall ∘ n) (poets n) (aX n h x) i= flat (h i) (x i) := by
  let m:=n i
  let v:= (((Adopt.same (Psys m)).split (art (reach m))).split (Adopt.same (Peace m)))
  unfold flat Halo.walk
  rw [(Adopt.turn ((Floorplan (n i)).cart (Peace (n i))) _).packet]
  change _=stripe ((Floorplan m).cart (Peace m)) _
  exact (v.packet (fun (z:(primeV m×Fin (2^reach m))×dayV m)=>send (coda m (x i) (uX (h i) z.1.1 z.1.2 z.2)))).symm

theorem dustC (i:I):
    dust n (ell ∘ n) (fun _=>1) (horizon n) (cX n h x) i = flat (h i) (x i) := by
  let m:=n i
  let v:= (Adopt.skip ((Floorplan m).cart (Peace m))).back
  let z:= v.thenDo (((Adopt.same _).split (art (ell m)).back).split unit_a)
  unfold flat Halo.walk
  rw [(Adopt.turn ((Floorplan (n i)).cart (Peace (n i))) _).packet]
  change stripe (((Floorplan m).cart (PhaseL (ell m))).cart (Series.natural 1)) _ = _
  rw [z.packet]
  apply congrArg (stripe _); funext a
  exact congrArg (fun t=> send (coda m (x i) (uX (h i) a.1.1 a.1.2 t))) (Equiv.apply_symm_apply (localE (ell m)) _)

end
end Moira

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Cone_Emit
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.look_s _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Halo.numeralP _root_.OAI.Computability.IntegerMultiplication.Halo.numeralR _root_.OAI.Computability.IntegerMultiplication.Halo.numeralS _root_.OAI.Computability.IntegerMultiplication.Halo.originP _root_.OAI.Computability.IntegerMultiplication.Halo.originR _root_.OAI.Computability.IntegerMultiplication.Halo.originS _root_.OAI.Computability.IntegerMultiplication.Larch.cult_r _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
-- conclusion for single transform at exponent i.
variable {I:Type} (r:I→ℕ) (z:Faculty r) (T:z.quality r)(i:I)(q:Season (r i))
variable (x:Organ (r i))(A:Angled (r i) x)
include T A
theorem conversion (u:Bool)(l:ℕ)(v:l≤500)(B:Farm (r i))
    (P:Bound (array_ (r i) B) (hi (r i) l)):
    Bound (array_ (r i) (ray r z i q x u B)) (hi (r i) (l+68)) ∧
    Gap (array_ (r i) (ray r z i q x u B)) (Exact (r i) u (array_ (r i) B)) (fare (r i) (l+199)) := by
  have hu1:= travel r z i q T x A u
  let a:= ray r z i q x u
  let d:= desired q u
  exact Flow.harp a d (Exact (r i) u) hu1 l v B P (Echo.alias_ q u _ P (by linarith [hi1 (r i) l]))

-- product stage. two output approximants.
omit T A in
theorem point {n:ℕ}(x y : G n)(v w:ℂ)
    (P: ‖look n x‖≤hi n 69)(Q:‖look n y‖≤hi n 69)
    (h:‖look n x-v‖≤fare n 200)
    (u:‖look n y-w‖≤fare n 200)
    (G:‖v‖≤hi n 2) :
    ‖look n (punch x y)‖ ≤ hi n 140 ∧
    ‖look n (punch x y)-v*w‖≤ fare n 271 := by
  let X:=look n x
  let Y:=look n y
  let Z:=look n (punch x y)
  let H a:=hi n a
  have z:‖X*Y‖≤H 138 := (le_trans (le_of_eq (norm_mul X Y)) ((mul_le_mul P Q (norm_nonneg _) (by linarith [hi1 n 69])).trans (le_of_eq (heightA n 69 69)))) -- direction
  have a:= Grid.confident (Scale.F n) x y (by
    apply lt_of_le_of_lt ?_ (Scale.model n)
    change ‖X*Y‖*(2:ℝ)^Scale.F n+2 ≤ _
    gcongr
    exact z.trans (hi_mono n (by decide :138≤1000)))
  have v0: 2/(2:ℝ)^Scale.F n ≤ err n := by
    apply le_trans _ (round_n _)
    unfold Star.drop_
    rw [one_div,inv_pow,← div_eq_mul_inv]; gcongr; norm_num
  have j: ‖Z-X*Y‖≤err n:= a.trans v0
  have j0:err n≤1:=err1 n
  change ‖Z‖≤H 140 ∧ ‖Z-v*w‖ ≤ _
  refine ⟨?_,?_⟩
  · have h₀:=norm_add_le (Z-X*Y) (X*Y)
    rw [sub_add_cancel] at h₀
    have p := hi1 n 138
    have v₀ := Scale.overhead 138 n
    have q:H 139 ≤ H 140:= hi_mono n (by decide)
    change 1≤H _ at p
    change 2*H _ ≤ H 139 at v₀
    linarith
  have l: Z-v*w=(Z-X*Y)+((X-v)*Y+v*(Y-w)):=by ring
  rw [l]
  let E:=fare n
  have f1 : ‖(X-v)*Y‖ ≤ E 269 := by
    rw [norm_mul]
    exact (mul_le_mul h Q (norm_nonneg _) (fare_p n _).le).trans (le_of_eq (fare_mul n 200 69))
  have f2 : ‖v*(Y-w)‖ ≤ E 269 := by
    rw [norm_mul,mul_comm]
    exact (mul_le_mul u G (norm_nonneg _) (fare_p n _).le).trans
      ((fare_mul n 200 2).le.trans (fare_mon n (by decide)))
  have t0:= norm_add_le ((X-v)*Y) (v*(Y-w))
  have v₀:= norm_add_le (Z-X*Y) ((X-v)*Y+v*(Y-w))
  have f: E 269+E 269 ≤ E 270 := fare_pl n 269
  have g : E 270+E 270≤ E 271:= fare_pl n 270
  have d: err n≤ E 270:= le_mul_of_one_le_right (invp n).le (hi1 n 270)
  change _ ≤ E 271
  linarith

noncomputable def glint (b c:Farm (r i)):Farm (r i) :=
  ray r z i q x true (fun a=> punch (ray r z i q x false b a) (ray r z i q x false c a))
theorem flash (b c:Farm (r i))
    (B: Bound (array_ (r i) b) (hi (r i) 1))
    (C: Bound (array_ (r i) c) (hi (r i) 1)) :
    Gap (array_ (r i) (glint r z i q x b c))
      (idealPulse (r i) (array_ (r i) b) (array_ (r i) c)) (fare (r i) 340) := by
  let n:=r i
  have h₀:=conversion r z T i q x A
  let P := ray r z i q x false
  let M m:=array_ n (P m)
  let H:=hi n
  let X m:= Exact n false (array_ n m)
  obtain ⟨a,p⟩:= h₀ false 1 (by decide) b B
  obtain ⟨a',p'⟩:= h₀ false 1 (by decide) c C
  let y:Farm (r i):= fun a=>punch (P b a) (P c a)
  let S v : ℂ:= X b v * X c v
  have Q:Bound (X b) (H 2):=
    (Echo.perfection q false (array_ n b) B (by linarith [hi1 n 1])).mono
      (by exact le_of_eq (heightA n 1 1))
  have E v:= point (P b v) (P c v) (X b v) (X c v) (a v) (a' v) (p v) (p' v) (Q v)
  have Y:Bound (array_ n y) (H 140):=fun i=>(E i).1
  have F0:Gap (array_ n y) S (fare n 271):=fun i=>(E i).2
  have M := (h₀ true 140 (by decide) y Y).2
  have U:=perfectionGap q true _ _ F0 (fare_p n _).le
  apply (M.trans U).mono
  rw [mul_comm (hi ..) (fare ..), fare_mul]
  have e := fare_mon (r i) (by decide:271+1≤140+199)
  exact (add_le_add_right e _).trans (by simpa using (fare_pl n (140+199)))

end
end Cone

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Rivulet_Pass
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Phase.instCodecClock
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Carry.factors_v _root_.OAI.Computability.IntegerMultiplication.Carry.flash_v _root_.OAI.Computability.IntegerMultiplication.Echo.after_page _root_.OAI.Computability.IntegerMultiplication.Echo.collect _root_.OAI.Computability.IntegerMultiplication.Echo.glue_inj _root_.OAI.Computability.IntegerMultiplication.Echo.validGlue _root_.OAI.Computability.IntegerMultiplication.Fourier.off_zero _root_.OAI.Computability.IntegerMultiplication.Grid.t_len _root_.OAI.Computability.IntegerMultiplication.Morse.phase_local _root_.OAI.Computability.IntegerMultiplication.Morse.rootSize _root_.OAI.Computability.IntegerMultiplication.Packed.join_back _root_.OAI.Computability.IntegerMultiplication.Packed.join_to _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.carry _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.set_r _root_.OAI.Computability.IntegerMultiplication.Phase.Rig.shipped _root_.OAI.Computability.IntegerMultiplication.Phase.timely _root_.OAI.Computability.IntegerMultiplication.Staff.quot_r _root_.OAI.Computability.IntegerMultiplication.Toom.mulR_length _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
variable (u:X)
variable (g:Fin t→Fin s)
-- full counts
omit [NeZero s] [NeZero t] [Codec X] in
theorem via (x: Fin s→X)(e:Monotone g)(w:∀i,many g i≤2):
    narrate u (List.ofFn x,plan g)=List.ofFn (x ∘ g) := by
  have q {X:Type}(f:Fin s→X): List.ofFn f=(Series.natural s).tab f := by
    change List.ofFn f=List.map f (List.finRange s)
    simp [List.finRange,Function.comp_def]
  rw [narrate,plan,q x,q (fun _=>_),paired,← List.map_ofFn]
  rw [← period _ e]
  simp_rw [renders _ _ (w _),Series.tab,flow]
  change (List.map _ (plate s)).flatten = List.map x (List.flatMap _ (plate s))
  simp only [List.flatMap]
  -- prove for any plate
  simp [Function.comp_def,List.map_replicate]

-- movement
variable (x:Fin t→X) (a:ℤ)
variable {a h}
-- crop append theorem
variable (a h)
include u
omit [Codec X] in
theorem trip0 (v:t≤2*s):
    ferryA u (List.ofFn x,menuA (s:=s) (t:=t) a)=List.ofFn (x ∘ p0 h a) := by
  unfold ferryA
  change narrate u (aroundN _ ((List.ofFn x).take _),_)=_
  rw [tally_length,excerpt h,circ,via u _ (cy a _) stead (m_f v)]
  rfl
include h

omit [NeZero t] [Codec X] in
theorem trip1 :
    ferryB u (List.ofFn x,menuB h a)=List.ofFn (x ∘ p1 h a) := by
  unfold ferryB
  change aroundN _ (narrate u (List.ofFn x, _)) ++ (List.ofFn x).drop _=_
  rw [via u _ x (rise h).monotone (fun i=>(m_p h _).trans (by decide:1≤2)),tally_length,circ,append' h] -- args
  congr 1; funext v; unfold p1 Function.comp; split <;> simp_all [cy,rep]
  rw [ite_eq_right (by omega)]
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
theorem buy_ (h:∀ i,p i≤w i+1)(i): size (flavor w p b i)≤12*(w i+1) := by
  rw [flavor,size_prod]; dsimp only; rw [size_tally,tally_length,Dusk.volume]
  specialize h i; omega
variable (h:∀ i,p i≤w i+1)
include h
theorem mini (i):
    size (ins z w p x b i)≤ 16*((z i).count+1)*(w i+1) := by
  have t: size ((z i).tab (fun v=>Dusk.mark (x i v)))≤ (z i).count*(8*(w i+1))+1 := by
    change (send _).count≤_
    rw [← stripe_eq']
    calc
      _ ≤ (z i).count*(7*(w i+1)+1)+1 := stripe_size _ _ (7*(w i+1)) (fun a=> by
        change size (Dusk.mark _)≤_
        rw [Dusk.volume]; omega)
      _ ≤ _:= by gcongr; omega
  rw [size_prod]; dsimp only
  have v:= buy_ w p b h i
  nlinarith

/-- Multiply all suffix entries by common weight. accepts empty rows too. -/
theorem purse :
    Carries (reading z w) (send ∘ ins z w p x b)
      (fun i=> send ((z i).tab (fun a=>Dusk.mark (fine w p x b i a)))) := by
  let Y i:=(z i).tab fun a=>Dusk.mark (x i a)
  let V:=flavor w p b
  let m i:=send (Y i,V i)
  have U : Volume (reading z w) m := by
    refine ⟨16,fun i=> le_trans (by exact_mod_cast mini z w p x b h i :
      (size (ins z w p x b i):ℝ)≤ 16*((z i).count+1)*(w i+1)) ?_⟩
    unfold reading Grid.cost
    push_cast
    have u:(1:ℝ)≤Grid.tax (w i):=by exact_mod_cast tax_pos ..
    have p : (0:ℝ)≤((z i).count+1:ℝ)*(w i+1):=by positivity
    nlinarith [mul_le_mul_of_nonneg_left u p]
  have v:= (Carries.idles (rated z w) U)
  let C0:Carries (reading z w) m (send ∘ Y):=
    v.chain (Carries.func v.budget v.out Prod.fst Easy.fst)
  have A: Carries (reading z w) m (send ∘ V):=
    v.chain (Carries.func v.budget v.out Prod.snd Easy.snd)
  have c:=C0.chain (Carries.func C0.budget C0.out ruler (Easy.ruler Easy.identity))
  have cnt i : ruler (Y i)=tally (z i).count:= by simp only [Y,ruler,List.map_const',tally,Series.card]
  change Carries _ _ (send ∘ ruler ∘ Y) at c
  simp only [Function.comp_def,cnt] at c
  have t:= Strip.spread z (fun i=>send (V i)) (c.twice A)
  have D: Carries (reading z w) m (stackRun z fun i a=>send (V i)) := t (by
    refine ⟨12,fun i=>?_⟩
    unfold reading Grid.cost
    have u : (1:ℝ)≤ Grid.tax (w i):=by exact_mod_cast tax_pos ..
    have g : (size (V i):ℝ)≤ 12*(w i+1):=by exact_mod_cast buy_ w p b h i
    change _*(size (V i):ℝ) ≤_
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left g (show 0≤((z i).count+1:ℝ) by positivity),
      mul_le_mul_of_nonneg_left u (show (0:ℝ)≤((z i).count+1:ℝ)*(w i+1) by positivity)])
  have P:= Strip.coalesce z (fun i a=> send (Dusk.mark (x i a))) (fun i _=>send (V i))
    (show Carries _ m _ from by unfold stackRun; simp_rw [stripe_eq']; exact C0) D
  let S(i:I) (a:T i):=send (Dusk.mark (fine w p x b i a))
  have G:= Grid.ferry (w ∘ (Sigma.fst : Sigma T→I)) (V ∘ Sigma.fst)
    (fun i:Sigma T=>x i.1 i.2) 12 (fun i=>buy_ w p b h _)
  let R(i:I)(a:T i):=send (Dusk.mark (x i a),V i)
  have L:= liftoff z R S (Grid.cost w) G
  have E:= P.chain (q:=stackRun z R) (L.larger (d:=reading z w) (by
    intro i; unfold reading; rw [add_mul,one_mul]; gcongr; exact cost_pos ..))
  unfold stackRun S at E
  simp_rw [stripe_eq'] at E
  exact E
end
end Rivulet

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Well_Mist
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within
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
-- contains budget for ALL fixed polys in r.scale and facts
structure Origin : Prop extends Calendar r n where
  price : Regime.ripe (r:=r) (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n)

noncomputable abbrev Mid (f:I→ℝ)(p q:I→Tree):=
  Carries (grant n f) (together r.header p) q
noncomputable abbrev Mix(p q:I→Tree):=Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) (together r.header p) q

variable {n r}{p q a:I→Tree} (l:Origin n r)
include l
variable {f:I→ℝ}(v:∀ i,1≤f i)
theorem source (h:r.Small p): Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) r.header p:=h.cooked l.price
include v
omit l v
theorem pipe (h:Mid n r f p q)(g:Mid n r f q a):Mid n r f p a:=
  ((Carries.dropRight h.budget (Volume.left h.small) (Volume.right h.small)).twice h).chain g
include l
theorem dispatchS (k:I→ℕ)(g:Figure r k)(v:∀ i,k i≤ton n i):
    Carries (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n) r.header (fun i=>send (tally (k i))) := by
  obtain ⟨x,e,w⟩:=g
  have t := IntegerMultiplication.Well.source l e
  obtain ⟨j,E⟩:= t.out
  have d:= rice.on x
  simp only [w] at d
  apply t.sequence
  refine ⟨t.budget,_,d,j+2,fun i=>?_⟩
  have U:(k i:ℝ)≤_root_.OAI.Computability.IntegerMultiplication.Bureau.token n i:=by unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; exact_mod_cast v i
  specialize E i
  change (size (x i):ℝ)≤_ at E
  push_cast <;> linarith [t.budget i]

section sweep
-- pull arbitrary labels
variable {X:Type} (u:X→I)

open Dial
-- extension by tick
variable (k:I→ℕ)(H:Realizes r k)
variable (T:I→Type)
noncomputable abbrev S0 := Dial.stepR (B:=T) k H
include v
variable {s:I→ Tree}
omit l in
theorem mess (a: Mid n r f p q) : Breeze f r (fun _ =>1) (ton n) (together r.header p) q := by
  refine ⟨v,0,a.larger (fun i=> ?_)⟩
  unfold grant runrate mass _root_.OAI.Computability.IntegerMultiplication.Bureau.token; push_cast; rw [one_mul]; gcongr; all_goals first |simp | linarith [v i]

theorem stackCap (a:Breeze f r (fun _=>1) (ton n) (together r.header p) q):
    Mid n r f p q:=by
  obtain ⟨_,k,t⟩:= a
  obtain ⟨C,U⟩:=l.price.2 k
  refine t.times (mint_ n v) (C+1) (by
    intro i
    unfold runrate mass grant
    specialize U i; push_cast at U ⊢; rw [one_mul]; have h:0≤f i:=by linarith [v i]
    change (_root_.OAI.Computability.IntegerMultiplication.Bureau.token n i+_)*_≤_
    nlinarith [mul_le_mul_of_nonneg_right U h])

-- convert to Mid apply to any chosen value
variable (e : (i:I)→T i→Tree) (g:(i:I)→Fin (k i)→T i→ T i) (t:(i:I)→T i)

omit l v
theorem result (i:I)(p:T i): Dial.iter k g (Dial.start k ⟨i,p⟩)=
    (List.ofFn (id:Fin (k i)→Fin (k i))).foldr (g i) p := by
  suffices hp: ∀ (x : Dial.Scope k T)(j)(E:x.tick=j),
    iter k g x=(List.ofFn (fun a:Fin j=> (⟨a.val,by have d:=x.limit; have h:=a.isLt; omega⟩:Fin (k x.whereNow)))).foldr (g _) x.value from
    hp _ _ rfl -- defeq
  intro x j E
  induction j generalizing x with
  | zero=> rw [Dial.iter]; dsimp only [advance]; rw [dite_eq_right (by omega)]; simp only [List.ofFn_zero,List.foldr_nil]
  | succ j ih=>
    let u:Hi k T:=⟨x,by omega⟩
    have v: (advance k g u).tick=j:=by unfold advance; dsimp [u]; omega
    rw [List.ofFn_succ',List.concat_eq_append,List.foldr_append, iter]
    dsimp only [advance]
    rw [dite_eq_left u.property]
    change iter k g (advance k g u) = _
    rw [ih (advance k g u) v]
    dsimp [advance,u]
    have f : x.tick-1=j:=by omega
    congr 2; try (exact Fin.ext f)
end sweep
end Well

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Well_Along
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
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
variable {r: Regime I}(T:Origin n r)(h:(i:I)→Season (n i))
variable (a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
noncomputable section

theorem volume (i:I):
    ct (prefixL n h a) i * (axio n a i) * ct (suffixL n h a) i = load (n i) := by
  rw [← Bureau.census (h i),(shine n h a i).cost]
  rw [Series.count_cart, Series.count_cart,Series.count_natural] -- maybe

theorem faith (f:(i:I)→Tri (n i)→Tree):
    raw (prefixL n h a) (mid_ n a) (suffixL n h a) (fctor n h a f)=text n h f :=
  funext (fun i=> by
    unfold raw; rw [(shine n h a i).packet]
    apply congrArg (stripe _); funext x; exact congrArg (f i) (Equiv.symm_apply_apply (shine n h a i).cast x))

noncomputable abbrev lic:= Atlas n (prefixL n h a) (mid_ n a) (suffixL n h a)
theorem passport : lic n h a where
  l i:=by
    have v:= volume n h a i
    have u:= Nat.pow_pos (n:=Param.total (n i)) (by decide :(0:ℕ)<2)
    by_contra! k; rw [show ct (prefixL n h a) i=0 by omega] at v; simp [load] at v; omega
  m i:=by rw [ct,mid_,Series.count_natural]; exact Nat.pos_of_ne_zero (NeZero.ne _)
  p i:=by
    have z:=volume n h a i
    by_contra! c; rw [show ct (suffixL n h a) i=0 by omega] at z
    simp [load] at z; have := Nat.pow_pos (n:=Param.total (n i)) (by decide:(0:ℕ)<2); omega
  total i:=by
    change ct _ _ *(Series.natural _).count* ct _ _≤ _; rw [Series.count_natural,volume n h a]
    exact Nat.le_mul_of_pos_right _ (budget_p _)

include T A
noncomputable abbrev room_ : Calendar r n:= T.toCalendar -- include def parameter? references T
noncomputable abbrev line_ : RoomLine r n a := ⟨room_ n T,A⟩
theorem target: Realizes r (axio n a):=RoomLine.targetSize a (line_ n T a A)
theorem Pt : Figure r (ct (mid_ n a)) := by
  unfold ct mid_
  simp_rw [Series.count_natural]
  exact Figure.of_spoken (target n T a A)
theorem know : Figure r (preC n h a) := by
  let d:=fun i=>(a i).val
  let v:= wall ∘ n
  have e: Realizes r v := T.localRoom
  let l:= Focn ∘ n
  have k:Realizes r l:=T.guide.positions n
  have Q : Figure r (fun i=> (v i)^(d i)) := (Figure.of_spoken e).repeated A
  have W : Figure r (fun i=> (v i)^(l i)* Param.room (n i)) :=
    ((Figure.of_spoken e).repeated k).multiplied (T.guide.side_short n)
  have uC := (k.plus (Realizes.fix 1))
  have R : Classified r (fun i=>d i=l i+1) :=
    ⟨_, (Regime.Has.pair A uC).ez (Iter.linked (X:=Unit) (Y:=Unit)),
      fun i=> by simp only [d,l, Function.comp_def, Staff.box,tally_length,decide_eq_true_eq]⟩
  unfold preC ct prefixL
  simp only [Dims.space,Vista.span_]
  exact W.variant Q R
theorem sure : Figure r (endC n h a):= by
  let u i:= Param.load (n i)
  have p : Figure r u:=(Figure.natural 2).repeated (T.guide.exSize n)
  have w:=know n T h a A
  have V: Figure r (axio n a):=Figure.of_spoken (target n T a A)
  have q(i): u i/(preC n h a i*axio n a i)=endC n h a i:=by
    unfold u; rw [← volume n h a i,Nat.mul_div_cancel_left]; exact Nat.mul_pos
      ((passport n h a).l i) (Nat.pos_of_ne_zero (NeZero.ne _))
  have E:=p.quotients (w.multiplied V)
  simp_rw [q] at E; exact E
end
end Well

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Static
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.RegisterWitness.prepare_within _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:(i:I)→Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (σ:(i:I)→Fin (axio n a i)→Fin (axio n a i))
variable (b:(i:I)→Fin (axio n a i)→ Cone.G (n i))

noncomputable section
variable (m:I→Rivulet.Menu) (f:List Morse.Seat × Rivulet.Menu→ List Morse.Seat)
variable (C:Standards n a σ b m f r)
include C
theorem cash (i:I): size (wages n a b m i)≤ 200000* Scale.P (n i)*axio n a i := by
  let y:=n i
  have Q (j:M n a i) : size (coupon n a b i j)≤120000*P y := by
    rw [coupon,size_prod]; dsimp only; rw [size_tally,tally_length,Dusk.volume]
    have e : F y≤Scale.W y+1:=by unfold F Scale.W; omega
    change _*(F y)+1+(4*(Scale.W y+1)+3)+1≤_
    have u:= near_ y; have d:1≤P y:=budget_p _; nlinarith
  have E: size (List.ofFn (coupon n a b i))≤(axio n a i)*(120000*P y+1)+1:= by
    let K := Series.natural (axio n a i)
    have t: send (List.ofFn (coupon n a b i))=stripe K (fun j=> send (coupon n a b i j)) := by
      rw [stripe_eq']; congr
      change _=List.map (coupon n a b i) (List.finRange _)
      simp [List.finRange,Function.comp_def]
    unfold size; rw [t]
    exact (stripe_size K _ _ Q).trans (le_of_eq (by unfold K; rw [Series.count_natural]))
  unfold wages
  rw [size_prod]; dsimp only; have W:= C.room i
  have p:1≤P y:=budget_p _
  have v:1≤axio n a i:=Nat.pos_of_ne_zero (NeZero.ne _)
  change _≤200000*P y* _
  nlinarith
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Header
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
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
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (P:Faculty n)(B:P.release n r)

include A B
-- lift Faculty naturally
omit A
variable {J:Type} {f:J→I} {r':Regime J}
variable {Y:Type}
variable (o:I→ℤ)(H:Realizes r (fun i=>(wrap (modN n a i) (o i)).val))

include A T H
theorem vesselA :
    r.Has (rigA n a P o) := by
  let k:= axio n a
  have K:Realizes r k:=RoomLine.targetSize a ⟨T.toCalendar,A⟩
  apply harvest k K
  let v:=at_ k
  let π : Regime (Across k):=_root_.OAI.Computability.IntegerMultiplication.Staff.signal k K
  let G:= Scale.RoomLine.levels a (r:=r) (show RoomLine r n a from ⟨T.toCalendar,A⟩) k K
  have Z:= floor_ k K
  have E:= babies n P B (r':=π) (f:=v) (sendRoof _ _)
  let y:(i:Across k)→ Fin (modN n a i.1):= fun i=>river (s:=modN n a i.1) (i.2)
  have F:Realizes π (fun i=>(y i).val):=
    ((G.sourceSize _).times Z).dividing (G.targetSize _)
  have j:Regime.Has π (fun (i:Across k)=>Dusk.mark (strokeA n a P o i.1 i.2)) :=
    startA (n ∘ v) (fun i=>a i.1) G.aux_ (daughter n P v) E (fun i=>i.2) _ Z
      (jump (n ∘ v) (fun i=>a i.1) (o ∘ v) (landing k K _ H) (G.sourceSize _) y F)
  exact Regime.Has.pair (f:=fun (i:Across k)=>Dusk.mark (strokeA n a P o i.1 i.2)) (g:=fun i=>Code.tally ((Scale.F ∘ (n ∘ v)) i)) -- fix notation
    (G.toCalendar.fraction (n ∘ v)) j
omit T H A B
include A T H B
theorem vesselB (e:Bool):
    r.Has (rigB n a P o e) := by
  let G : RoomLine r n a:=⟨T.toCalendar,A⟩
  let k:= axio n a
  let K:Realizes r k:= G.targetSize a
  apply harvest k K
  let v:=at_ k
  let π:Regime (Across k):=_root_.OAI.Computability.IntegerMultiplication.Staff.signal k K
  have H' := G.levels a k K
  have J:= floor_ k K
  have E:= babies n P B (r':=π) (f:=v) (sendRoof _ _)
  let s:= modN n a
  let z (i:Across k):Fin (s i.1):=⟨i.2.val%(s i.1),Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩
  have u:Realizes π (fun i=>(z i).val):= J.rem (H'.sourceSize _)
  let X(i:Across k):=Dusk.mark (P.narrow e i.1 (a i.1) (z i) (yo n a o i.1 (z i)))
  have q : π.Has X:= startB (n ∘ v) (fun i=>a i.1) H'.aux_ (daughter n P v) E e _ _ u
    (jump (n ∘ v) (fun i=>a i.1) (o ∘ v) (landing k K _ H) (H'.sourceSize _) z u)
  let W:=Scale.W ∘ (n ∘ v)
  let y(i:Across k):= Dusk.mark (0:Grain (W i))
  have c: π.Has y:= zero W (H'.toCalendar.format _)
  obtain ⟨f,A,h⟩:= J.below (H'.sourceSize _)
  have e0:= (A.pair (c.pair q)).ez (Easy.ifst Easy.fst Easy.snd)
  have V(i:Across k): (bif f i then X i else y i) = Dusk.mark (strokeB n a P o e i.1 i.2):= by
    have E:=h i
    unfold strokeB hair
    cases g:f i <;> dsimp [g,X]
    · rw [dite_eq_right]
      all_goals first | rfl | (intro b; have := E.mp b; simp_all)
    rw [dite_eq_left (show i.2.val< modN n a i.1 from E.mpr g)]
    have t0:i.2.val < s i.1:= E.mpr g
    have t1:z i=(⟨i.2.val,t0⟩:Fin (modN n a i.1)):=Fin.ext (Nat.mod_eq_of_lt t0)
    rw [t1]
    try simp
  exact Regime.Has.pair (g:=fun i=> Code.tally ((Scale.F ∘ (n ∘ v)) i)) (f:=fun (i:Across k)=>Dusk.mark (strokeB n a P o e i.1 i.2))
    (H'.toCalendar.fraction _) (by simp_rw [← V]; exact e0)
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Pawn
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
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (P:Faculty n)(B:P.release n r)
variable (o:I→ℤ)(H:Realizes r (fun i=>(wrap (modN n a i) (o i)).val))

noncomputable section
variable (h:∀i,Season (n i))
noncomputable abbrev menu1 i:= menuB (Echo.pitch (h i) (a i)) (o i)
noncomputable abbrev seln i:= Rivulet.p0 (Echo.pitch (h i) (a i)) (o i)
noncomputable abbrev end_ i:= p1 (Echo.pitch (h i) (a i)) (o i)
include h
theorem u0(i:I) : Code.size (menu0 n a o i) ≤ 50*axio n a i := by
  let s:= modN n a i
  let t:= axio n a i
  unfold menu0 menuA
  rw [size_prod,size_prod]; -- second targets Tally? size_prod List Unit no
  dsimp only; rw [size_tally,size_tally,Code.tally_length,Code.tally_length]
  have d:= planCost (river (s:=s) (t:=t)) (m_f (health n a h i))
  have V : (wrap s (o i)).val < s:=Fin.isLt ..
  have W : s≤t:=pitch (h i) (a i)
  have Q : 0<t:=Nat.pos_of_ne_zero (NeZero.ne _)
  change 2*s+1+(2*(wrap s (o i)).val+1+size (plan (river (s:=s) (t:=t)))+1)+1≤_
  change _≤50*t
  omega
theorem u1(i:I) : Code.size (menu1 n a o h i) ≤ 50*axio n a i := by
  let s:= modN n a i; let t:=axio n a i
  let v:s≤t:=pitch (h i) (a i)
  have d:=planCost (pick s t v) (fun i=> (m_p v i).trans (by decide:1≤2))
  unfold menu1 menuB
  rw [size_prod,size_prod]; dsimp only; rw [size_tally,size_tally,Code.tally_length,Code.tally_length]
  have V := (wrap s (o i)).isLt
  have Q : 0<t:=Nat.pos_of_ne_zero (NeZero.ne _)
  change 2*s+1+(2*(wrap s (o i)).val+1+size (plan (pick s t v))+1)+1≤50*t
  omega
include T A B H
theorem oracleA : Standards n a (seln n a o h) (strokeA n a P o)
    (menu0 n a o) (ferryA ([]:Morse.Seat)) r :=
  let S:RoomLine r n a:=⟨T.toCalendar,A⟩
  ⟨(shippingA (modN n a) (axio n a) (S.sourceSize a) (S.targetSize a) o H).pair (vesselA n T a A P B o H),
    u0 n a o h,ferryA_E _,fun i _x=> trip0 _ _ _ _ (health n a h i)⟩
theorem oracleB (u:Bool): Standards n a (end_ n a o h) (strokeB n a P o u)
    (menu1 n a o h) (ferryB ([]:Morse.Seat)) r:=
  let S:RoomLine r n a:=⟨T.toCalendar,A⟩
  ⟨(shippingB (modN n a) (axio n a) (S.sourceSize a) (S.targetSize a) o H _).pair (vesselB n T a A P B o H u),
    u1 n a o h,ferryB_E _,fun _i _x=> trip1 ..⟩
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Grove
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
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

variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (w:Faculty n)
variable (h:∀i,Season (n i))
noncomputable section
noncomputable abbrev hotN_ (o:I→ℤ)(x:(i:I)→Farm (n i)):=(grow n a (seln n a o h) (strokeA n a w o) x)
noncomputable abbrev pale (b:Bool)(o:I→ℤ)(x:(i:I)→Farm (n i)):=(grow n a (end_ n a o h) (strokeB n a w o b) x)
variable (x:(i:I)→Farm (n i))
theorem visitA (i:I): (∑ y∈rad (Scale.L (n i)),(hotN_ n a w h (fun _=>y) x i))=
    Echo.street (a i) (Cone.extend_ n w i (h i) (a i)) (x i):= by
  funext j
  rw [Finset.sum_apply]
  rfl
theorem visitB (b:Bool)(i:I): (∑ y∈rad (briefL (n i)),pale n a w h b (fun _=>y) x i) =
    Echo.street (a i) (Cone.close_ n w i (h i) (a i) b) (x i):= by
  funext j
  rw [Finset.sum_apply]
  simp only [pale,grow,give,strokeB,Echo.street,Cone.close_]
  unfold hair
  by_cases H:(j (a i)).val< modN n a i
  · rw [dite_eq_left H]; simp_rw [dite_eq_left H]
    change _=∑ y∈rad _, _
    refine sum_congr rfl fun y _=>?_
    rfl
  rw [dite_eq_right H]
  simp_rw [dite_eq_right H,empty_p] <;> simp
-- remainder class tally for offset z ∈ radius
include A T
variable (m:I→ℕ) (q:Realizes r m) (p:∀ i,m i≤ modN n a i)
    (j:(i:I)→ Fin (Radius (m i)))(g:Realizes r (fun i=> (j i).val))
include q g p
theorem radius_ :
    Realizes r (fun i=> (wrap (modN n a i) (shift (m i) (j i))).val) := by
  have S:=RoomLine.sourceSize a (show RoomLine r n a from ⟨T.toCalendar,A⟩)
  have Z:= (((g.plus S).minused q).rem S)
  have e (i:I): ((j i).val + modN n a i - m i)% modN n a i=
      (wrap (modN n a i) (shift (m i) (j i))).val:= by
    specialize p i
    let z:=modN n a i
    let h:=m i
    have U : h≤ (j i).val+z := p.trans (Nat.le_add_left ..)
    change ((j i).val+z-h)%z=_
    zify [U]
    change _=rep (wrap z (shift h (j i)))
    rw [rep_wrap]
    unfold shift
    rw [show (((j i).val:ℤ)+z-h)=((j i).val-h:ℤ)+z by ring] -- typo
    simp
  simp_rw [e] at Z; exact Z
end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Roll
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier Dial
open Finset
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (h:∀i,Season (n i))
variable (N:I→ℕ)(a:Realizes r N) (f:I→ℝ)(hf:∀ i,1≤f i)
noncomputable section
variable (o:(i:I)→Fin (N i)→Fx n i→Fx n i)
noncomputable abbrev rctx:= Well.S0 N a (Tr n)
include a T hf

-- sums value
omit T hf a
set_option maxHeartbeats 1000000 in
theorem comb (i:I)(v:Fx n i)(z:Fx n i):
    Dial.iter N (Score n N o) (Dial.start N ⟨i,(v,z)⟩)=
      (v, (∑ j:Fin (N i),o i j v)+z) := by
  apply Eq.trans (Well.result N (Tr n) (Score n N o) i (v,z))
  suffices p: ∀ k (u:Fin k→ Fin (N i)), (List.ofFn u).foldr (Score n N o i) (v,z)= (v, (∑ j:Fin k,o i (u j) v)+z) from p (N i) id
  intro k u
  induction k with
  | zero=>simp only [List.ofFn_zero,List.foldr_nil, Finset.univ_eq_empty,sum_empty,zero_add]
  | succ k ih=>
    rw [List.ofFn_succ,List.foldr_cons,ih,Fin.sum_univ_succ]
    unfold Score; dsimp only; rw [add_assoc]

end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Axis
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier Dial
open Finset
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (P:Faculty n)(B:P.release n r)
noncomputable section
noncomputable abbrev ψA (i:I)(y:Fin (θA n i))(x:Fx n i):= Echo.street (a i) (give n a (seln n a (fun _=>shift _ y) h) (strokeA n a P (fun _=>shift _ y)) i) x
-- replace define operators on each x without family
noncomputable abbrev ψB (u:Bool)(i:I)(y:Fin (θB n i))(x:Fx n i):=
  Echo.street (a i) (give n a (end_ n a (fun _=>shift _ y) h) (strokeB n a P (fun _=>shift _ y) u) i) x
noncomputable abbrev incA(i:I): Fx n i→Fx n i:=
  Echo.street (a i) (Cone.extend_ n P i (h i) (a i))
noncomputable abbrev incB(u:Bool)(i:I):Fx n i→Fx n i:=
  Echo.street (a i) (Cone.close_ n P i (h i) (a i) u)

structure FigR {X:Type}(n:X→ℕ)(r:Regime X)(i:(x:X)→Direction (n x))(o:X→ℤ)(P:Faculty n):Prop where
  orig: Origin n r
  who:Realizes r (fun x=>(i x).val)
  obj:Realizes r (fun x=>(wrap (modN n i x) (o x)).val)
  emp:P.release n r

end
end Olive

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Olive_Market
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instAntisymmVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Fall _root_.OAI.Computability.IntegerMultiplication.Atoll.instIrreflVector_Rise _root_.OAI.Computability.IntegerMultiplication.Atoll.instDecidableValid
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Olive
open Well Larch Bureau Halo Moira Param Scale Strip Code Rivulet Dusk Grid
open Echo Cone Cap Brief Staff IntegerMultiplication.Fourier Dial
open Finset
variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)
variable (h:∀ i,Season (n i))
variable (P:Faculty n)(B:P.release n r)
noncomputable section
theorem uS(i:I) : costS n i ≤ fern n i:= by
  unfold costS θA Radius Scale.L paramL fern g boundG
  push_cast -- cast_nat?
  have Z : (lanes (n i):ℝ)^26 ≤ (lanes (n i):ℝ)^(29:ℕ):= pow_le_pow_right₀ (Param.man (n i)) (by decide)
  rw [mul_comm]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) (lanes (n i))) 29]
theorem uB(i:I) : costB n i ≤ fern n i:= by
  unfold costB θB Radius briefL Scale.K Scale.J paramK paramJ fern g boundG; push_cast
  have Z : (lanes (n i):ℝ)^(18:ℕ)* (lanes (n i):ℝ)^(9:ℕ) ≤ (lanes (n i):ℝ)^(29:ℕ):= by
    rw [← pow_add]; exact pow_le_pow_right₀ (Param.man (n i)) (by decide)
  rw [mul_comm]; gcongr; nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) (lanes (n i))) 29]

include T B h
variable (x:(i:I)→Farm (n i))
noncomputable abbrev teamA (i:I)(j:Direction (n i)) : Fx n i→Fx n i :=
  Echo.street j (Cone.extend_ n P i (h i) j)
noncomputable abbrev callA (i:I): Fx n i→Fx n i := Cone.brisk (n i) (Cone.enlarged n P i (h i)) (Cone.Measure (lanes (n i)))
noncomputable abbrev teamB (u:Bool)(i:I)(j:Direction (n i)): Fx n i→Fx n i:=
  Echo.street j (Cone.close_ n P i (h i) j u)
noncomputable abbrev callB (u:Bool)(i:I): Fx n i→Fx n i:=
  Cone.brisk (n i) (Cone.settled n P i (h i) u) (Cone.Measure (lanes (n i)))

variable {f:I→ℝ}{p q:I→Tree}
omit T h B in
theorem bronze (v:Mid n r f p q)(t:∀ i,f i≤fern n i):Mid n r (fern n) p q :=
  v.larger (fun i=> by unfold grant; gcongr; unfold _root_.OAI.Computability.IntegerMultiplication.Bureau.token; positivity; exact t _)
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
variable {J A X :Type}[Fintype J][DecidableEq J][Fintype A](d:Phase.Guild J A X Motif.sigma)(v:Series A)
variable (x y:(i:I)→Farm (n i))
noncomputable section
noncomputable abbrev red (u:Bool)(i:I):=ray n z i (h i) (organ n h z i) u (x i)
include d v

noncomputable abbrev stream (i:I) := glint n z i (h i) (organ n h z i) (x i) (y i)
end
end Compass

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Terminal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Echo.erased _root_.OAI.Computability.NearSquareRoot.Controlled.underPrefix_pair
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Strip Dims Loom Cap Atoll
variable {d:ℕ}(s:Bounds d)(u:Bool)(i:Fin d)
noncomputable abbrev nose : Tape:= bif u then (window s i).p else (drawer s i).p
noncomputable abbrev stem : Tape:= bif u then (window s i).q else (drawer s i).q
noncomputable abbrev prefixS := layout (nose s u i)
noncomputable abbrev suffixS := layout (stem s u i)
noncomputable def routeS : Slot (road s u) (nose s u i) (botS s i) (stem s u i):= by
  cases u
  · exact (drawer s i).cam
  exact (window s i).cam
noncomputable abbrev afterS:=(suffixS s u i).count
noncomputable abbrev beforeS := (prefixS s u i).count
noncomputable abbrev Person := Dims.Pin (nose s u i)
noncomputable abbrev Zone:=Dims.Pin (stem s u i)

noncomputable abbrev offered (x: Person s u i)(v:Fin (s i))(z:Zone s u i):Vector_ s:=(routeS s u i).view.cast.symm (x,v,z)
variable [∀ i,NeZero (s i)]
omit [∀ (i : Fin d), NeZero (s i)] in
theorem space_sum :
    Cap.space s=beforeS s u i*(s i*afterS s u i) := by
  have t:=(routeS s u i).view.cost
  change (road _ _).count=((prefixS s u i).cart _).count at t
  rw [Series.count_cart,Series.count_cart,Series.count_natural] at t -- botS abbreviation
  exact Cap.card s ▸ (Series.total (road s u) ▸ t)
theorem posA:0<afterS s u i := by
  have p:= pos s; rw [space_sum s u i] at p; contrapose! p; rw [show afterS s u i=0 by omega]; simp
theorem posB :0<beforeS s u i := by
  have p:= pos s; rw [space_sum s u i] at p; contrapose! p; rw [show beforeS s u i=0 by omega]; simp

omit [∀ (i : Fin d), NeZero (s i)] in
theorem baseA :afterS s false i=Cap.base s i :=
  (Dims.space _).trans (drawer s i).fee
omit [∀ (i : Fin d), NeZero (s i)] in
theorem baseB :beforeS s true i=Cap.base s i :=
  (Dims.space _).trans (window s i).fee

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Chart
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Echo Well Bureau Carry Moira Staff Brief
variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))(u:Bool)
noncomputable abbrev X0(i:I):=prefixS (criterion (n i)) u (a i)
noncomputable abbrev Y0(i:I):= suffixS (criterion (n i)) u (a i)
noncomputable abbrev L0 i:=Well.axio n a i
noncomputable abbrev A0(i:I):= Series.natural (L0 n a i)
theorem bill0(i:I):
    ct (X0 n a u) i*ct (A0 n a) i*ct (Y0 n a u) i=Cap.space (criterion (n i)):= by
  rw [Wave.space_sum _ u (a i)]
  change _*(Series.natural _).count*_ = _
  rw [Series.count_natural,mul_assoc]
include h
theorem atlas : Moira.Atlas n (X0 n a u) (A0 n a) (Y0 n a u) where
  l i:=posB ..
  m i:=by change _ ≤(Series.natural _).count; rw [Series.count_natural]; exact Nat.pos_of_neZero (L0 n a i)
  p i:=posA ..
  total i:=by rw [bill0]; change landscape _ ≤ _; rw [(h _).volume]; exact Nat.le_mul_of_pos_right _ (budget_p _)
omit h
variable {r:Regime I}(g:Guide r n)(e:Realizes r (fun i=> (a i).val))
include g e
theorem side_ :
    Figure r (L0 n a):=
  g.length_ n e

end Wave

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Wave_Liner
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Wave
open Param Scale Halo Strip Code Dims Cap Loom Staff Brief Carry Echo Well Moira Bureau

variable {I:Type}(n:I→ℕ)(h:∀i,Season (n i))(a:(i:I)→Direction (n i))(u:Bool)
noncomputable abbrev headS(i:I):=Person (criterion (n i)) u (a i)
noncomputable abbrev tailS(i:I):=Zone (criterion (n i)) u (a i)
variable (x:(i:I)→Tri (n i)→Tree)
noncomputable abbrev emit (i:I)(j:headS n a u i)(k:Fin (L0 n a i))(z:tailS n a u i):Tree:=
  x i (offered (criterion (n i)) u (a i) j k z)
noncomputable abbrev beltN := Moira.triple (X0 n a u) (A0 n a) (Y0 n a u) (emit n a u x)

variable {r:Regime I}(T:Origin n r)(A:Realizes r (fun i=> (a i).val))
variable {p:I→Tree}{f:I→ℝ}
include h T A
omit T A
-- typed variant
variable {X:Type}[Codec X](g:(i:I)→Tri (n i)→X) -- ≥1
noncomputable abbrev Card (i:I)(j:headS n a u i)(k:Fin (L0 n a i)):List X:=
  (Y0 n a u i).tab (fun b=> g i (offered (criterion _) _ _ j k b))
noncomputable abbrev SpeakS(i:I)(j:headS n a u i):List (List X) :=
  List.ofFn (Card n a u g i j)
noncomputable abbrev SpeakB :=
  stackRun (X0 n a u) (fun i p=>send (SpeakS n a u g i p))

end Wave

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

variable {I:Type}(n:I→ℕ){r:Regime I}(T:Origin n r)(h:∀ i,Season (n i))(a:(i:I)→Direction (n i))(A:Realizes r (fun i=> (a i).val))
variable (x:(i:I)→markL n i)
noncomputable abbrev Mask := SpeakN n false x
noncomputable abbrev assess (i:I)(a:Direction (n i))(x:markL n i)(j:Tri (n i)):Bool:=
  if (j a).val < modulus (n i) a then x j else false
end Dune

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Crops
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Code Bits Dune Cap Finset
variable (p:ℕ)
variable {k:ℕ}
variable (k)

-- obtain chunk directly from tape
noncomputable def saw (x: (List Tally × Tally) × Word):List Word :=
  (Piecework.segment x.1.1 (resize (x.1.2,x.2))).1
@[fun_prop] theorem sawE: Easy saw := by
  unfold saw
  let f :(List Tally × Tally) × Word→List Tally × Word:=fun x=> (x.1.1,resize (x.1.2,x.2))
  exact ((show Easy f from by unfold f; fun_prop).compose Piecework.easy).fstCompose

end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Pose
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Code Bits Dusk Grid Cone Halo Param Scale
-- wire radix value to gaussian grid
variable (n:ℕ)
  -- simp int nat cast?
-- wire data from crop p and fractional command (fixed W=2*factor)
noncomputable def pedal (x:Word ×Tally) : Dusk.Pair :=
  let f:=fill false x.2
  let w:=()::x.2++x.2
  (Bits.resize (w, f++x.1), fill false w)
@[fun_prop] theorem pedalE: Easy pedal:=by unfold pedal; fun_prop

end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Lea_Wintry
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

namespace Lea
open Code Bits Cap Finset
noncomputable abbrev Rod:=List Tally×Tally
noncomputable abbrev Trigger:= List Word×Rod
-- peel addresses
noncomputable def pan (x:Trigger):Word × List Word :=
  ((lock (fun v:Word×Tally=> resize (v.2,v.1)) [] [] (x.1,x.2.1)).flatten,
    lock (fun v:Word×Tally=>(cutLists (v.2,v.1)).2) [] [] (x.1,x.2.1))
@[fun_prop] theorem panE : Easy pan:= by
  have a:Easy (lock (fun v:Word×Tally=>resize (v.2,v.1)) [] []) := easy_lock _ (by fun_prop) _ _
  have b: Easy (lock (fun v:Word×Tally=>(cutLists (v.2,v.1)).2) [] []) := easy_lock _ ((easy_cut Easy.exchange).sndCompose) _ _
  unfold pan; fun_prop

-- global powers of shift evaluation
noncomputable def harvest : ℕ →Trigger→Word
| 0=>fun _=>[]
| k+1=> fun x=>
  let q:=pan x
  Bits.add (q.1, fill false x.2.2 ++ harvest k (q.2,x.2))
@[fun_prop] theorem harvestE (k:ℕ):Easy (harvest k):= by
  induction k with
  | zero=> exact Easy.const []
  | succ k ih=> unfold harvest; fun_prop

end Lea

end IntegerMultiplication
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.IntegerMultiplication_Foundation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace IntegerMultiplication

/- # Existence of a finite-alphabet multiplication TM with power saving. -/
open Param Scale Code Strip Bureau Cap Echo Dusk Cone Brief Dune Staff Carry Bits Lea Interface
variable (k n:ℕ)
-- restrict positive
noncomputable abbrev Domain := {x:Inputs // 1≤ x.val.1.length}

end IntegerMultiplication
end Computability
end OAI
end


