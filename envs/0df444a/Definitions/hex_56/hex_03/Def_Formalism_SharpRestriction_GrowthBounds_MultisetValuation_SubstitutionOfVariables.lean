-- Prove2me | Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:57:46.829028+00:00
-- url     : https://prove2.me/theorems/5603e481-860a-43d0-b4ae-fd6d986e1b0a
-- title:
--   Substitution Of Variables
-- statement:
--   Definitions and structural lemmas for Substitution Of Variables, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/SubstitutionOfVariables.lean

import Definitions.hex_c6.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralExpRename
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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Param
variable (p : ℕ) [hp : Fact p.Prime]
def tOf {K' σ τ : Type} [Field K'] (vp : K') (μ : PowerSeries K') (L : σ → MvPowerSeries τ K') :
    σ → MvPowerSeries τ K' :=
  fun i => PowerSeries.subst (L i) (PowerSeries.C vp * μ)
def Gt (E : Type) [Fintype E] (c c' : K0 p) : MvPowerSeries (E ⊕ E) (K0 p) :=
  ∑ e : E, ren ![Sum.inl e, Sum.inr e] (Gser p c c')
end Param
end Formalism.MainNotions.FormalGroupSystem.Pf


