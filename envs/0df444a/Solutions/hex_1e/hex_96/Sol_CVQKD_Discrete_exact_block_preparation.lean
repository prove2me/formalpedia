-- Prove2me | solution 1 for CVQKD.Discrete.exact_block_preparation
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:45:37.321412+00:00
-- url     : https://prove2.me/submissions/6e4d56b4-bf0a-4854-9e71-8275effff33c

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Theorems.hex_49.hex_f8.Thm_CVQKD_Discrete_aliceTuple_coherent
import Theorems.hex_e6.hex_3f.Thm_CVQKD_Discrete_exact_preparation

noncomputable section

section
/-! Sampling a tensor power before arbitrary whole-block processing. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
namespace CVQKD.Discrete

open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}

private theorem modeProduct_sum (a : Fin n → Fin m → ℂ) (v : Fin m → Mode) :
    modeProduct (fun i => ∑ j, a i j • v j) =
      ∑ k : Words n m, (∏ i, a i (k i)) • modeProduct (fun i => v (k i)) := by
  unfold modeProduct
  simp_rw [← map_smul, ← map_sum]
  apply congrArg (aliceTuple n)
  apply lp.ext
  funext u
  simp only [finiteOccupationProduct_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Fintype.prod_sum, Finset.prod_mul_distrib]

variable (C : Constellation m) (K : Mixing m)

private theorem physical_product (r : Words n m) :
    modeProduct (fun i => physicalRow C (r i)) =
      (Real.sqrt (wordProb C r) : ℂ) • opticalCoherent (sent C r) := by
  rw [← aliceTuple_coherent (sent C r), ← map_smul]
  unfold modeProduct
  apply congrArg (aliceTuple n)
  apply lp.ext
  funext u
  simp only [tupleCoherent, physicalRow, finiteOccupationProduct_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, wordProb,
    Real.sqrt_prod _ (fun i _ => C.nonneg (r i)), Complex.ofReal_prod, sent, WithLp.ofLp_toLp]
end CVQKD.Discrete
end

/-! Sampling a tensor power before arbitrary whole-block processing. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
variable (C : Constellation m) (K : Mixing m)

theorem solution (r : Words n m) :
    ∑ k : Words n m, inner ℂ (aliceSample (samplingMap C K) r) (numberProduct k) •
      (sourceBlock C K n k) = (Real.sqrt (wordProb C r) : ℂ) • opticalCoherent (sent C r) := by
  simp only [aliceSample_inner, sourceBlock, WithLp.ofLp_toLp]
  refine Eq.trans ?_ (physical_product C r)
  rw [← modeProduct_sum (fun i j => entry (samplingMap C K) (r i) j) (virtualRow C K)]
  exact congrArg modeProduct (funext fun i => exact_preparation C K (r i))
