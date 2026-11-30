-- Prove2me | Definitions.hex_2b.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbWMapDomain
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbWMapDomain
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:00:11.81659+00:00
-- url     : https://prove2.me/theorems/2ba05902-0c0b-51a7-9886-f69d3c2638a8
-- title:
--   Eb WMap Domain
-- statement:
--   Definitions and structural lemmas for Eb WMap Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/EbWMapDomain.lean

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Gen
variable {σ κ τ τ' K : Type} [Field K]
def eb_w (F : MvPowerSeries σ K) (n : σ →₀ ℕ) : K :=
  (∏ x ∈ n.support, ((n x).factorial : K)) * MvPowerSeries.coeff n F
def eb_J (F : MvPowerSeries σ K) (Q : MvPolynomial σ (MvPolynomial τ K)) : MvPolynomial τ K :=
  ∑ n ∈ Q.support, eb_w F n • MvPolynomial.coeff n Q
end Gen
variable {p : ℕ} [hp : Fact p.Prime] (X : Sys p)
def eb_phi (v : X.Pl) (j : ℕ) : ea_S X v × Fin (NN X.G.P.m X.t j) × Fin (NN X.G.P.m X.t j) → X.FrI j :=
  fun y => ⟨v, ((ea_e X v).symm y.1, y.2.1.val, y.2.2)⟩
end Formalism.MainNotions.FormalGroupSystem.Pf


