-- Prove2me | Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:12:01.138334+00:00
-- url     : https://prove2.me/theorems/cff2b2f7-aa90-52b5-9868-dfd26bb9a5bf
-- title:
--   Eigen Uniformiser
-- statement:
--   Definitions and structural lemmas for Eigen Uniformiser, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenUniformiser.lean

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace DualFramesAlt.EigenUniformiser
open PowerSeries
structure Data (O : Type*) [CommRing O] (Δ : Type*) [Group Δ] [Fintype Δ] where
  ρ : Δ →* (PowerSeries O ≃ₐ[O] PowerSeries O)
  ω : Δ →* Oˣ
  hω : Function.Injective ω
  v : Δ → PowerSeries O
  hv : ∀ δ, ρ δ X = X * v δ
  hv0 : ∀ δ, constantCoeff (v δ) = (ω δ : O)
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
noncomputable def piPrime (D : Data O Δ) : PowerSeries O := ∏ δ, D.ρ δ X
noncomputable def pi1 (D : Data O Δ) (hs : IsUnit (Fintype.card Δ : O)) : PowerSeries O :=
  ((hs.unit⁻¹ : Oˣ) : O) • ∑ δ, (((D.ω δ)⁻¹ : Oˣ) : O) • D.ρ δ X
section Lemmas
variable (D : Data O Δ)
variable (hs : IsUnit (Fintype.card Δ : O))
end Lemmas
end DualFramesAlt.EigenUniformiser


