-- Prove2me | solution 1 for GlobalTheory.Proof.NormalFormAtPrime.choice_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:57:40.283246+00:00
-- url     : https://prove2.me/submissions/263e48d4-be39-40e9-a42a-6fb44799a3bc

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Theorems.hex_9e.hex_12.Thm_GlobalTheory_Proof_NormalFormAtPrime_nf_iff
import Theorems.hex_74.hex_4b.Thm_GlobalTheory_Proof_NormalFormAtPrime_idxNF_iff
import Theorems.hex_ae.hex_5b.Thm_GlobalTheory_Proof_NormalFormAtPrime_ok_mono
import Theorems.hex_31.hex_28.Thm_GlobalTheory_Proof_NormalFormAtPrime_ok_reindex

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
    IndefiniteRowSideFullHecke.SandwichNormalForm.ChoiceAt Ch sel mu ↔ ∀ cst : LocCst X (rowSG Pr sel mu), IndefiniteRowSideFullHecke.NormalFormInclusion.ChoiceExists Ch sel mu cst := by
  refine forall_congr' fun cst => ?_
  constructor
  · intro H _ G m2 L hL
    obtain ⟨A', B', L', e, -, -, hok, hnf, hdc, hg, hlev⟩ := H G m2 L hL
    refine ⟨fun j b => L'.h j (e j b), fun j b => L'.levQ j (e j b), A', B', hdc, hg, ?_, fun A'' B'' h1 h2 => ?_⟩
    · exact fun j h1 h2 b P hP => (nf_iff _ _ _).1 (hnf j h1 h2 (e j b) P hP)
    · exact ok_mono (ok_reindex hok e hlev) h1 h2
  · intro H G m2 L hL
    obtain ⟨h', lq, A₀, B₀, hdc, hg, hnf, hok⟩ := H hd G m2 L hL
    exact ⟨max A₀ cst.A, max B₀ cst.B, { L with h := h', levQ := lq }, fun _ => Equiv.refl _, le_max_right _ _, le_max_right _ _,
      hok _ _ (le_max_left _ _) (le_max_left _ _), (idxNF_iff sel mu _).2 hnf, hdc, hg, fun _ _ => rfl⟩
end GlobalTheory.Proof.NormalFormAtPrime
