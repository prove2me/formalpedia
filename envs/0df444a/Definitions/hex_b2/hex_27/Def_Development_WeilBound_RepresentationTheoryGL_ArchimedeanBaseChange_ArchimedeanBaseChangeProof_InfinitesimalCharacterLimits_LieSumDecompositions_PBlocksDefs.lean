-- Prove2me | Definitions.hex_b2.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksDefs
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PBlocksDefs
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T22:33:46.183654+00:00
-- url     : https://prove2.me/theorems/b227369b-0e4f-5852-a516-c8ae119bb23b
-- title:
--   PBlocks Defs
-- statement:
--   Definitions and structural lemmas for PBlocks Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PBlocksDefs.lean

import Definitions.hex_f6.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_SplitInv
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockDerivatives
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def yp {a : ℕ} (k : Kinf E a) (g : GL (Fin a) (Af E)) : GA E a := infGL E a (Unitary.toUnits k) * finGL E a g
def lsF (r s : ℕ) (F : Sm E (r + s)) (k : Kinf E (r + s)) (g : GL (Fin (r + s)) (Af E)) : Set (Sm E r) :=
  {ℓ | ∃ m₂ : GA E s, ∀ m₁, ℓ.1 m₁ = F.1 (lev (Ad E) r s (m₁, m₂) * yp k g)}
def rsF (r s : ℕ) (F : Sm E (r + s)) (k : Kinf E (r + s)) (g : GL (Fin (r + s)) (Af E)) : Set (Sm E s) :=
  {ℓ | ∃ m₁ : GA E r, ∀ m₂, ℓ.1 m₂ = F.1 (lev (Ad E) r s (m₁, m₂) * yp k g)}
def LS {r s : ℕ} (U : Submodule ℂ (Sm E (r + s))) (T : Sm E (r + s) →ₗ[ℂ] Sm E (r + s)) : Submodule ℂ (Sm E r) :=
  Submodule.span ℂ {ℓ | ∃ ψ ∈ U, ∃ k g, ℓ ∈ lsF r s (T ψ) k g}
def RS {r s : ℕ} (U : Submodule ℂ (Sm E (r + s))) (T : Sm E (r + s) →ₗ[ℂ] Sm E (r + s)) : Submodule ℂ (Sm E s) :=
  Submodule.span ℂ {ℓ | ∃ ψ ∈ U, ∃ k g, ℓ ∈ rsF r s (T ψ) k g}
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.BlockDerivatives
end


