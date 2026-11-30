-- Prove2me | solution 1 for GlobalTheory.SgInf.TruncNorm.hsNormSq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:57.86603+00:00
-- url     : https://prove2.me/submissions/df33b01c-a1a1-4024-9211-d9d0484ab5d2

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupsClosedUnitaryWCompactStatement
import Definitions.hex_74.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselSubgroupRepTwistedIsUnitaryRepStatement
import Definitions.hex_3f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnimodularBesselSubgroupsUWNStatement
import Definitions.hex_92.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFunctionalTwoSided

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.TruncNorm
variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Wp : Type*} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
variable {Wq : Type*} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
namespace GlobalTheory.SgInf.TruncNorm
theorem _root_.solution [FiniteDimensional ℂ Wq] {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℂ Wp)
    (A : Wq →L[ℂ] Wp) :
    ((hsNormSq A : ℝ) : ℂ) = ∑ j, ∑ i, ⟪e i, A (stdOrthonormalBasis ℂ Wq j)⟫_ℂ *
      star ⟪e i, A (stdOrthonormalBasis ℂ Wq j)⟫_ℂ := by
  have h : hsInner A A = ((hsInner A A).re : ℂ) := by
    unfold hsInner
    rw [Complex.re_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => (inner_self_ofReal_re (𝕜 := ℂ) _).symm
  unfold hsNormSq
  rw [← h]
  unfold hsInner
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e.sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, RCLike.star_def, inner_conj_symm]
end GlobalTheory.SgInf.TruncNorm
