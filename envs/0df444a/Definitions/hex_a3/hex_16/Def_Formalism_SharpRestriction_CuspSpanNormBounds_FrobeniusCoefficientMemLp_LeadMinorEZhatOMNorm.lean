-- Prove2me | Definitions.hex_a3.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadMinorEZhatOMNorm
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadMinorEZhatOMNorm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:57:59.118672+00:00
-- url     : https://prove2.me/theorems/a3168fe0-52b5-5525-abf5-26e79ea0222b
-- title:
--   Lead Minor EZhat OMNorm
-- statement:
--   Definitions and structural lemmas for Lead Minor EZhat OMNorm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/LeadMinorEZhatOMNorm.lean

import Definitions.hex_d7.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_ProdLeProdSubOneLe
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
namespace Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
def K1 : ℝ := 4 ^ (D.R.rS + 1) * ((D.R.rS + 1).factorial : ℝ) ^ 2 * rho0 D ^ (2 * (D.R.rS + 1))
def sgnE : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E :=
  Matrix.diagonal fun b => (-1 : D.host.E) ^ (D.R.rS - b.val)
def sgnO : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E) :=
  Matrix.diagonal fun b => (-1 : 𝓞 D.host.E) ^ (D.R.rS - b.val)
end Formalism.MainNotions.S.Pv.HH
end


