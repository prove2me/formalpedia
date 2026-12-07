-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KK.trace_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:48:08.187434+00:00
-- url     : https://prove2.me/submissions/aa202189-5100-4e22-b4cd-4f0c80ae94e2

import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
import Definitions.hex_43.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CommuteOfUnitaryConjugate
import Definitions.hex_0b.hex_9c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FrameBlockPairingSign
import Definitions.hex_47.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_FirstFrameHalfEqMul
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}
namespace PositivityTheory.SiegelWeilFormula.KK
theorem _root_.solution {p q : ℕ} (y v : Matrix (Fin p) (Fin q) ℂ) :
    (Matrix.trace (yᴴ * v)).re = ∑ a, ∑ i, (star (y a i) * v a i).re := by
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  rfl
end PositivityTheory.SiegelWeilFormula.KK
