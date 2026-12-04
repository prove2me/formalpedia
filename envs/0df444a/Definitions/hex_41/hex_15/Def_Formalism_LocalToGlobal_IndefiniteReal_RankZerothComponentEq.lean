-- Prove2me | Definitions.hex_41.hex_15.Def_Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RankZerothComponentEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:15:46.091521+00:00
-- url     : https://prove2.me/theorems/411541fe-a660-5c40-b8e4-109943de3fbb
-- title:
--   Rank Zeroth Component Eq
-- statement:
--   Definitions and structural lemmas for Rank Zeroth Component Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RankZerothComponentEq.lean

import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Definitions.hex_1a.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesParameterPos
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
namespace Formalism.IndefR.ModelConjugation
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def frC (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (τ : D.what₂.Tau) : Matrix (Fin (D.sp.Y 0).rank) (Fin X.B.I.n) ℂ :=
  ((D.sp.Y 0).frame.toMatrix X.bas).map (tauE D τ)
def frC' (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (τ : D.what₂.Tau) : Matrix (Fin X.B.I.n) (Fin (D.sp.Y 0).rank) ℂ :=
  (X.bas.toMatrix (D.sp.Y 0).frame).map (tauE D τ)
variable {S : D.what₂.Tau → SPar}
def Afr (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (M : DSModel (D.sp.Y 0) S) (v : NumberField.InfinitePlace X.B.I.F) :
    Matrix (Fin (D.sp.Y 0).rank) (Fin X.B.I.n) ℂ :=
  M.fr (X.pl v) * frC X (X.pl v) * X.B.I.P v
def Afr' (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (M : DSModel (D.sp.Y 0) S) (v : NumberField.InfinitePlace X.B.I.F) :
    Matrix (Fin X.B.I.n) (Fin (D.sp.Y 0).rank) ℂ :=
  (X.B.I.P v)⁻¹ * frC' X (X.pl v) * (M.fr (X.pl v))⁻¹
end Formalism.IndefR.ModelConjugation


