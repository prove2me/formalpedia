-- Prove2me | solution 1 for GlobalTheory.T.beta_equivariant_frobenius
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:19:54.280275+00:00
-- url     : https://prove2.me/submissions/6c73ba71-5054-4e1d-95fb-4719f2ee2006

import Mathlib
import Definitions.hex_9b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BetaEquivariantFrobenius
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_28.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BetaEquivariantFrobeniusStatement
import Theorems.hex_d2.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Conj_beta_rhoH_eq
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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (a : O) (y : (Fin d → R) × (Fin d → R)), beta B p (rhoH B a y) = ((rho B (star a)).transpose.map (· ^ p)).mulVec (beta B p y) := by
  first
  | exact GlobalTheory.CompanionTheory.Ar.Conj.beta_rhoH_eq
  | (intros; exact GlobalTheory.CompanionTheory.Ar.Conj.beta_rhoH_eq)
  | (apply GlobalTheory.CompanionTheory.Ar.Conj.beta_rhoH_eq <;> first | assumption | infer_instance)
