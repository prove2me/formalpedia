-- Prove2me | Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:39:27.807666+00:00
-- url     : https://prove2.me/theorems/28686a22-147c-5ebf-984e-72db5969ada1
-- title:
--   Block Types
-- statement:
--   Definitions and structural lemmas for Block Types, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/TwistStripLimits/BlockTypes.lean

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
def BlockTypes : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  (W : Submodule ℂ (Kinf E N → ℂ)), FiniteDimensional ℂ W →
  ∃ Ω : ∀ M : ℕ, Set (Submodule ℂ (Kinf E M → ℂ)), KTypes E Ω ∧
  ∀ K : Subgroup (GL (Fin N) (Af E)), IsOpen (K : Set (GL (Fin N) (Af E))) →
  ∃ Θ : ∀ M : ℕ, Set (Subgroup (GL (Fin M) (Af E))), Levels E Θ ∧
  ∀ (r s : ℕ) (h : r + s = N) (V : Submodule ℂ (Sm E (r + s))) (V₁ : Submodule ℂ (Sm E r))
    (V₂ : Submodule ℂ (Sm E s)) (z₁ z₂ : ℂ), IsDiscrete V → IsDiscrete V₁ → IsDiscrete V₂ →
    HasType (h ▸ K) (h ▸ W) V → Emb V (MemInd2 (tw V₁ z₁) (tw V₂ z₂)) →
    (∃ K' ∈ Θ r, ∃ W' ∈ Ω r, HasType K' W' V₁) ∧ (∃ K' ∈ Θ s, ∃ W' ∈ Ω s, HasType K' W' V₂)
def TwBound : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ), ∃ C : ℝ,
  ∀ (V : Submodule ℂ (Sm E N)) (m : (E →+* ℂ) → Multiset ℂ), IsDiscrete V → (∀ τ, HasInfCharGL V τ (m τ)) →
    ‖∑ τ, (m τ).sum‖ ≤ C
def NodeEmb : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r s : ℕ) (V : Submodule ℂ (Sm E (r + s)))
  (V₁ : Submodule ℂ (Sm E r)) (V₂ : Submodule ℂ (Sm E s)) (z₁ z₂ : ℂ), IsDiscrete V →
  Emb V (MemInd2 (tw V₁ z₁) (tw V₂ z₂)) →
  Emb V (· ∈ (Tr.node (.leaf V₁ (z₁ - (s : ℂ) / 2)) (.leaf V₂ (z₂ + (r : ℂ) / 2)) : Tr E (r + s)).space)
end PositivityTheory.Rg.BcB.SpectralAccumulation.Lim5
end


