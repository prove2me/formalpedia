-- Prove2me | solution 1 for GlobalTheory.TopInv.entB_col
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:28:03.713258+00:00
-- url     : https://prove2.me/submissions/ba797233-c2e2-4372-9c27-d0c14b193b14

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_be.hex_81.Thm_GlobalTheory_TopInv_fIdx_zero
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
namespace GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
section Local
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {q : ℕ}
private theorem portHelperf46165e45245 {N p : ℕ} (hp : ¬ p < N) : eN E N p = 0 := by
  funext l
  have := l.2
  simp only [eN, Pi.zero_apply]
  rw [if_neg (by omega)]
end Local
end GlobalTheory.TopInv
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {q : ℕ}

theorem solution {n' n : ℕ} (k₀ : ℕ) (ex' ex : ℕ → ℕ) (x : HomE E (n' + 0) (n + 0)) (p : ℕ) {p' : ℕ} (hp : ¬ p' < n' + 0) :
    entB q k₀ 0 n' 0 n ex' ex x p p' = 0 := by
  simp only [entB, fIdx_zero, GlobalTheory.TopInv.portHelperf46165e45245 hp, map_zero, atN]
  split_ifs <;> simp
