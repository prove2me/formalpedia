-- Prove2me | solution 1 for GlobalTheory.T.alpha_beta_isomorphism_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:47:28.731418+00:00
-- url     : https://prove2.me/submissions/b9dcb897-09f3-4703-90df-1ce04698ea71

import Mathlib
import Definitions.hex_d7.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransport
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_35.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransportStatement
import Theorems.hex_ad.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_Conj_alpha_beta_of_isIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (B₂ : FB R d O) (φ ψ : Pt R 1 d) (lam : PS R 2 d), IsIso B B₂ φ ψ lam → (∀ u, alpha B p (((lin φ 1).map (· ^ p)).mulVec u) = transH φ ψ lam (alpha B₂ p u)) ∧ ∀ y, beta B p (transH φ ψ lam y) = ((lin ψ 1).transpose.map (· ^ p)).mulVec (beta B₂ p y) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.alpha_beta_of_isIso | exact GlobalTheory.CompanionTheory.Ar.Conj.alpha_beta_of_isIso | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.alpha_beta_of_isIso <;> assumption)
end _root_.GlobalTheory.T
