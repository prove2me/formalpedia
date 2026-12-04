-- Prove2me | Definitions.hex_71.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogSt
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PNoLogSt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T17:05:50.296648+00:00
-- url     : https://prove2.me/theorems/715304f7-d693-5e2a-b3dc-07ec01e05fdb
-- title:
--   PNo Log St
-- statement:
--   Definitions and structural lemmas for PNo Log St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PNoLogSt.lean

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
def ExpDec {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ} (r : ℕ) (F : GA E N → ℂ) : Prop :=
  ∃ (C : Finset ℂ) (G : ℂ → GA E N → ℂ), F = ∑ c ∈ C, G c ∧
    ∀ c ∈ C, ∀ (t : ℝ) g, G c (aT E N r t * g) = Complex.exp (c * t) * G c g
def NoLog : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N r : ℕ) (ψ : Sm E N), IsAutForm ψ →
  (∀ (t : ℝ) g, ψ.1 (splitCentre E N t * g) = ψ.1 g) →
  (∀ τ : E →+* ℂ, ∃ m, HasInfCharGL (Submodule.span ℂ {ψ}) τ m ∧ m.Nodup) → 0 < r → r < N →
  ExpDec r (An.ctn r ψ.1)
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz
end


