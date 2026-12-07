-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FmPowP.exists_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:46:08.217197+00:00
-- url     : https://prove2.me/submissions/c6a87c8b-b9c8-46ba-b7ae-5beb969d80ce

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_c1.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLInvolutive
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Theorems.hex_d7.hex_b8.Thm_GlobalTheory_CompanionTheory_FmPowP_sel_ok
import Theorems.hex_57.hex_ea.Thm_GlobalTheory_CompanionTheory_FmPowP_sel_self
import Theorems.hex_69.hex_e9.Thm_GlobalTheory_CompanionTheory_FmPowP_ent_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA
open scoped Classical
attribute [local instance] borelG borelF borelH
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FmPowP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {κ : Pl E → Type} [∀ w, Fintype (κ w)] {S : Set (Pl E)} {P : Finset (Pl E)} {B : Block E}
  {e : B.κ ≃ ∀ w : P, κ w} {U₁ U₂ : ∀ w : Pl E, Subgroup (GLw B.a w × GLw B.b w)} {L : LM κ B.a B.b}
namespace GlobalTheory.CompanionTheory.FmPowP
theorem _root_.solution (hU₁ : IsLev U₁) (hok : L.Ok P) (X : ∀ w : P, κ w) (v : P) (r s : κ v.1) :
    ∃ φ : ∀ w : Pl E, LF B.a B.b w, IsTestP φ ∧ φ v.1 = L.m v.1 r s := by
  refine ⟨(sel U₁ L {v.1}).ent P (Function.update X v r) (Function.update X v s), (sel_ok hU₁ hok _).1 _ _, ?_⟩
  rw [ent_at, sel_self, Function.update_self, Function.update_self]
end GlobalTheory.CompanionTheory.FmPowP
