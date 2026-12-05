-- Prove2me | solution 1 for GlobalTheory.FlagAnti.isHomogeneous_toForm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:30:37.675612+00:00
-- url     : https://prove2.me/submissions/9a5f7601-e269-4d25-9b08-00721adcc21b

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
namespace GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
section Reduction
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
private theorem portHelper0f9eb87c27b7 (x : ι × Fin N) : (rootForm x : FormPol ι N).IsHomogeneous 1 := by
  unfold rootForm
  refine (IsHomogeneous.sum _ _ _ fun a _ => ?_).sub (IsHomogeneous.sum _ _ _ fun b _ => ?_)
  · split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  · split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
end Reduction
end GlobalTheory.FlagAnti
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}

theorem solution {P : Pol ι N} {k : ℕ} (hP : P.IsHomogeneous k) : (toForm P).IsHomogeneous k := by
  show IsHomogeneous (eval₂ (algebraMap ℝ (FormPol ι N)) rootForm P) k
  have := hP.eval₂ (algebraMap ℝ (FormPol ι N)) rootForm (fun r => isHomogeneous_C _ r) GlobalTheory.FlagAnti.portHelper0f9eb87c27b7
  rwa [one_mul] at this
