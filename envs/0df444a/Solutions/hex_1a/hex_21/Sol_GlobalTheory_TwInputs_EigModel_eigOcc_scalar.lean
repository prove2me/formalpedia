-- Prove2me | solution 1 for GlobalTheory.TwInputs.EigModel.eigOcc_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:55.263558+00:00
-- url     : https://prove2.me/submissions/411202ae-ea24-47fb-b396-d8d36fc53bf5

import Mathlib
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_75.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivSupOfIsotypicPartsInternalDirectSum
import Definitions.hex_f9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTripleForOfOff
import Definitions.hex_49.hex_98.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MeetsReferenceOfMeetsAll

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.EigModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory.Triple (heckeVal satake muBase)
variable {D : D7}
variable {cf : CharFrame D} {Rw : RowSide D} {Sb : Finset (PlE D.host)} {eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0}
namespace GlobalTheory.TwInputs.EigModel
theorem _root_.solution (S : RatDat D.ntw) (θ) (c : ℕ → ℕ → PlE D.host → ↥D.LL0)
    (hne : ∀ j, 1 ≤ j → j ≤ D.R.m → goodL D S θ j ≠ ⊥) :
    EigOcc D S θ (fun j k P => ((c j k P : ↥D.LL0) : D.what₂.LL) • 1) Sb (fun j _ k P => c j k P) := by
  intro j h1 h2 σ _ _
  obtain ⟨x, hx, h0⟩ := (Submodule.ne_bot_iff _).1 (hne j h1 h2)
  exact ⟨x, hx, h0, fun k P _ _ _ _ => rfl⟩
end GlobalTheory.TwInputs.EigModel
