-- Prove2me | solution 1 for GlobalTheory.Proof.NormalFormAtPrime.body_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:30:03.799482+00:00
-- url     : https://prove2.me/submissions/75e0949f-a1d1-4dd2-905d-e0a57819f65a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Theorems.hex_a5.hex_f2.Thm_GlobalTheory_Proof_NormalFormAtPrime_incl_iff
import Theorems.hex_99.hex_b9.Thm_GlobalTheory_Proof_NormalFormAtPrime_rep_iff
import Theorems.hex_3d.hex_d5.Thm_GlobalTheory_Proof_NormalFormAtPrime_choice_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
variable {Ch sel mu}
variable (Ch sel mu)
namespace GlobalTheory.Proof.NormalFormAtPrime
theorem _root_.solution (hd : TwistDegOne Pr sel mu) :
    (IndefiniteRowSideFullHecke.SandwichNormalForm.InclAt Pr R ∧ IndefiniteRowSideFullHecke.SandwichNormalForm.RepAt Ch sel mu ∧ IndefiniteRowSideFullHecke.SandwichNormalForm.ChoiceAt Ch sel mu) ↔
      (IndefiniteRowSideFullHecke.NormalFormInclusion.NFIncl X Pr R ∧ ∀ cst : LocCst X (rowSG Pr sel mu),
        IndefiniteRowSideFullHecke.NormalFormInclusion.RepExists Ch sel mu cst ∧ IndefiniteRowSideFullHecke.NormalFormInclusion.ChoiceExists Ch sel mu cst) := by
  rw [incl_iff, rep_iff Ch sel mu hd, choice_iff Ch sel mu hd, ← forall_and]
end GlobalTheory.Proof.NormalFormAtPrime
