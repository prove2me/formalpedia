-- Prove2me | solution 1 for GlobalTheory.SplitCount.isConjPl_cPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:56:30.105737+00:00
-- url     : https://prove2.me/submissions/b97b8b0b-8fb2-4f9e-9e06-ad86c39ecd82

import Mathlib
import Definitions.hex_f2.hex_c2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SplitPlaceTypes
import Definitions.hex_ab.hex_cf.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_SplitRowIffOfIsEmpty
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_f6.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimePlaceCmTypeConjugateStatement
import Definitions.hex_b0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmHalfTypePlacesMeetConjugatePairsAndCount
import Theorems.hex_f1.hex_57.Thm_GlobalTheory_SplitCount_cInt_cInt
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_SplitCount_mem_cPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory GlobalTheory.SplitCount
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.SplitCount
theorem _root_.solution (w : HeightOneSpectrum (𝓞 H.E)) : IsConjPl H w (cPl H w) := by
  intro x y h
  have : y = cInt H x := RingOfIntegers.ext h
  rw [this, mem_cPl, cInt_cInt]
end GlobalTheory.SplitCount
