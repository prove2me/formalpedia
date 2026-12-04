-- Prove2me | solution 1 for GlobalTheory.Proof.NormalFormAtPrime.normalForm_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:52:58.271203+00:00
-- url     : https://prove2.me/submissions/46f6d5a5-f2ea-4bc9-80fd-f1d931b56bfd

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Theorems.hex_a5.hex_f2.Thm_GlobalTheory_Proof_NormalFormAtPrime_incl_iff
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Proof_NormalFormAtPrime_twistDegOne_of_isSel
import Theorems.hex_99.hex_b9.Thm_GlobalTheory_Proof_NormalFormAtPrime_rep_iff
import Theorems.hex_3d.hex_d5.Thm_GlobalTheory_Proof_NormalFormAtPrime_choice_iff
import Theorems.hex_13.hex_25.Thm_GlobalTheory_Proof_NormalFormAtPrime_body_iff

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
theorem _root_.solution :
    (∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m)
      (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (S : Set ℕ) (mu : Tup X.F X.E X.K S),
      Module.finrank X.F X.E = 2 → IsSel X sel →
      ((IndefiniteRowSideFullHecke.SandwichNormalForm.InclAt Pr R ↔ IndefiniteRowSideFullHecke.NormalFormInclusion.NFIncl X Pr R) ∧
        (IndefiniteRowSideFullHecke.SandwichNormalForm.RepAt Ch sel mu ↔ ∀ cst : LocCst X (rowSG Pr sel mu), IndefiniteRowSideFullHecke.NormalFormInclusion.RepExists Ch sel mu cst) ∧
        (IndefiniteRowSideFullHecke.SandwichNormalForm.ChoiceAt Ch sel mu ↔ ∀ cst : LocCst X (rowSG Pr sel mu), IndefiniteRowSideFullHecke.NormalFormInclusion.ChoiceExists Ch sel mu cst))) ∧
    (IndefiniteRowSideFullHecke.SandwichNormalForm.NormalForm ↔ NormalFormAtQGuarded) ∧
    (IndefiniteRowSideFullHecke.NormalFormInclusion.NormalFormAtQ → IndefiniteRowSideFullHecke.SandwichNormalForm.NormalForm) := by
  have h : IndefiniteRowSideFullHecke.SandwichNormalForm.NormalForm ↔ NormalFormAtQGuarded :=
    forall_congr' fun X => forall_congr' fun Pr => forall_congr' fun R => forall_congr' fun Ch => forall_congr' fun sel =>
      forall_congr' fun S => forall_congr' fun mu => forall_congr' fun h2 => forall_congr' fun hs =>
        body_iff Ch sel mu (twistDegOne_of_isSel sel mu h2 hs)
  refine ⟨fun X Pr R Ch sel S mu h2 hs => ⟨incl_iff, rep_iff Ch sel mu (twistDegOne_of_isSel sel mu h2 hs),
    choice_iff Ch sel mu (twistDegOne_of_isSel sel mu h2 hs)⟩, h, fun H => h.2 fun X Pr R Ch sel S mu _ _ =>
      ⟨(H X Pr R).1, fun cst => (H X Pr R).2 Ch sel S mu cst⟩⟩
end GlobalTheory.Proof.NormalFormAtPrime
