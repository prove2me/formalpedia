-- Prove2me | Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:27:38.726489+00:00
-- url     : https://prove2.me/theorems/1a9743f5-b16b-52e3-94b7-33e51c1cc4d2
-- title:
--   Standard Section Good
-- statement:
--   Definitions and structural lemmas for Standard Section Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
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
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
namespace GlobalTheory.CompanionTheory.StdGoodAd
section Unitary
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
end Unitary
section Transport
variable {E 𝕜 : Type*} [NormedField E] [RCLike 𝕜] {n : ℕ}
end Transport
section Place
variable {K : Type*} [Field K] {n : ℕ}
end Place
section Global
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
end Global
section Reindex
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def re (R : Type) [CommRing R] (e : ι ≃ κ) : GL ι R ≃* GL κ R :=
  Units.mapEquiv (Matrix.reindexAlgEquiv R R e).toMulEquiv
variable {R : Type} [CommRing R]
end Reindex
section Main
variable (K : Type) [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
end Main
end GlobalTheory.CompanionTheory.StdGoodAd


