-- Prove2me | solution 1 for GlobalTheory.T.alpha_equivariant_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:11:07.690135+00:00
-- url     : https://prove2.me/submissions/55095562-6751-4df5-8609-c461b712b51e

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaEquivariantFrobenius
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_1a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaEquivariantFrobeniusStatement
import Theorems.hex_4e.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Conj_AlphaAct_alpha_comm_act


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (a : O) (u : Fin d → R), alpha B p (((rho B a).map (· ^ p)).mulVec u) = rhoH B a (alpha B p u) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.AlphaAct.alpha_comm_act | exact GlobalTheory.CompanionTheory.Ar.Conj.AlphaAct.alpha_comm_act | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.AlphaAct.alpha_comm_act <;> assumption)
end _root_.GlobalTheory.T
