-- Prove2me | solution 1 for GlobalTheory.DatumLaw.isUnit_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:43:58.037909+00:00
-- url     : https://prove2.me/submissions/dd61c756-a9bb-4b08-b2ee-6d3e6cfa7d32

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_0b.hex_5f.Thm_GlobalTheory_DatumLaw_stdAt_eq
import Theorems.hex_41.hex_74.Thm_GlobalTheory_LastSteps_isUnit_det_of_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu))
namespace GlobalTheory.DatumLaw
theorem _root_.solution {sharp : Bool} {j : ℕ} {P : HeightOneSpectrum (𝓞 X.E)} {g : AutY X R j} (hg : g ∈ Jat (Pr := Pr) sharp j P) :
    IsUnit (redP P ((LinearEquiv.det g : X.Eˣ) : X.E)) := by
  unfold Jat at hg
  split_ifs at hg
  · exact LastSteps.isUnit_det_of_stab hg.1
  · exact LastSteps.isUnit_det_of_stab hg.1
  · exact LastSteps.isUnit_det_of_stab (stdAt_eq (E := X.E) (P := P) (n := R.N j) (c := cOf R j) ▸ hg.1)
end GlobalTheory.DatumLaw
