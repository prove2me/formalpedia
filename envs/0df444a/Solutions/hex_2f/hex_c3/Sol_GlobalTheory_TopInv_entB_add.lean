-- Prove2me | solution 1 for GlobalTheory.TopInv.entB_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:04:14.912643+00:00
-- url     : https://prove2.me/submissions/12328fb1-a54d-4d7d-aedb-a2084e8bbca0

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_81.hex_93.Thm_GlobalTheory_TopInv_atN_add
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
theorem solution {N' N : ℕ} (k₀ c' n' c n : ℕ) (ex' ex : ℕ → ℕ) (x z : HomE E N' N) :
    entB q k₀ c' n' c n ex' ex (x + z) = fun p p' => entB q k₀ c' n' c n ex' ex x p p' + entB q k₀ c' n' c n ex' ex z p p' := by
  funext p p'
  simp only [entB, LinearMap.add_apply, atN_add, add_mul]
