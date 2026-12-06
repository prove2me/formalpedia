-- Prove2me | Definitions.hex_ea.hex_32.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InfParts
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InfParts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:38:54.082402+00:00
-- url     : https://prove2.me/theorems/ea329780-c918-51a4-a98b-7d8a32e7cfd7
-- title:
--   Inf Parts
-- statement:
--   Definitions and structural lemmas for Inf Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/InfParts.lean

import Definitions.hex_70.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterSpaces_HasInfCharGLSpace
import Definitions.hex_01.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TreeParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
namespace PositivityTheory.Rg.BcB.F.LemDd
def InfUniq : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (V : Submodule ℂ (Sm E N)) (τ : E →+* ℂ)
  (m m' : Multiset ℂ), V ≠ ⊥ → HasInfCharGL V τ m → HasInfCharGL V τ m' → m = m'
def InfParts : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (t : Tr E N) (P : PositivityTheory.Rg.BcB.F.Pre E N)
  (τ : E →+* ℂ), t.Good → t.Untw → TreeParts t P → t.InfOf τ (∑ i, P.m i τ)
def PairNe : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (a b : ℕ) (U₁ : Submodule ℂ (Sm E a))
  (U₂ : Submodule ℂ (Sm E b)) (G : PositivityTheory.Rg.BcB.E.H E a b → ℂ), G ∈ pairSpace U₁ U₂ → G ≠ 0 → U₁ ≠ ⊥ ∧ U₂ ≠ ⊥
def LemD : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (t : Tr E N) (P : PositivityTheory.Rg.BcB.F.Pre E N)
  (τ : E →+* ℂ) (m : Multiset ℂ), t.Good → t.Untw → TreeParts t P → HasInfCharGL t.space τ m → t.space ≠ ⊥ →
    ∑ i, P.m i τ = m
end PositivityTheory.Rg.BcB.F.LemDd
end


