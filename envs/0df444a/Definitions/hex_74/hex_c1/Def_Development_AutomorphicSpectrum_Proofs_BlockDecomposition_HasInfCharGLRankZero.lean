-- Prove2me | Definitions.hex_74.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasInfCharGLRankZero
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasInfCharGLRankZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:01.118484+00:00
-- url     : https://prove2.me/theorems/74c1bd17-3234-54c0-b20e-2598f2395a1d
-- title:
--   Has Inf Char GLRank Zero
-- statement:
--   Definitions and structural lemmas for Has Inf Char GLRank Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasInfCharGLRankZero.lean

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeSpehOfDiscreteSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation
namespace GlobalTheory.CompanionTheory.TreeInfSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
inductive ListInf (τ : E →+* ℂ) : List (Σ M : ℕ, Submodule ℂ (Sm E M)) → Multiset ℂ → Prop
  | nil : ListInf τ [] 0
  | cons {x : Σ M : ℕ, Submodule ℂ (Sm E M)} {l : List (Σ M : ℕ, Submodule ℂ (Sm E M))} {m₀ m' : Multiset ℂ} :
      HasInfCharGL x.2 τ m₀ → ListInf τ l m' → ListInf τ (x :: l) (m₀ + m')
end GlobalTheory.CompanionTheory.TreeInfSum
end


