-- Prove2me | Definitions.hex_0f.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesPlaces
-- name    : Formalism_LocalToGlobal_IndefiniteReal_DiscreteSeriesPlaces
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-30T16:48:17.117728+00:00
-- url     : https://prove2.me/theorems/0fcd7e2c-b4f4-5ab3-aa22-e3dd4aed86e9
-- title:
--   Discrete Series Places
-- statement:
--   Definitions and structural lemmas for Discrete Series Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DiscreteSeriesPlaces.lean

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Matrix
namespace Formalism.IndefR.DiscreteSeriesPlaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
structure PlaceDat (V : HSp D) (S : D.what₂.Tau → SPar) (τ : D.what₂.Tau) where
  lam : Fin V.rank → ℝ
  ε : Fin V.rank → Bool
  fr : Matrix (Fin V.rank) (Fin V.rank) ℂ
  enum : IsEnum (S τ) lam ε
  hc : Formalism.QuantumDeterminants.IsHCParam lam
  h : ℝ
  gap : Formalism.QuantumDeterminants.GapAtLeast ε lam h
  big : (ReciprocityTheory.ChartRestriction.DS.pOf ε = 0 ∨ ReciprocityTheory.ChartRestriction.DS.qOf ε = 0) ∨
    max (2 * (V.rank : ℝ)) (8 * (V.rank : ℝ) * (ReciprocityTheory.ChartRestriction.DS.S7.q0 ε : ℝ)) < h
  fr_unit : IsUnit fr
  fr_gram : frᴴ * Formalism.REAL.Jm ε * fr = gramAt D V τ
end Formalism.IndefR.DiscreteSeriesPlaces
end


