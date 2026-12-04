-- Prove2me | Definitions.hex_5e.hex_c6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContReal
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContReal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:40:48.84798+00:00
-- url     : https://prove2.me/theorems/5ec67c42-7014-5070-b884-20fdb6966ca4
-- title:
--   Cont Real
-- statement:
--   Definitions and structural lemmas for Cont Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/ContReal.lean

import Definitions.hex_6d.hex_99.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_Sobolev2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct ContDiff
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}
section Real
variable (Λ : Ainf D.host.F →+ ℂ) (hΛ : Continuous Λ) (L : (Fin k → ℝ) →+ WO S T) (hL : Continuous L)
end Real
section RealCont
variable {ψ : AddChar (AF D.host.F) ℂ} {Λ : Ainf D.host.F →+ ℂ} (hΛ : Continuous Λ)
  (hψΛ : ∀ z : AF D.host.F, z.2 = 0 → ψ z = Complex.exp (Λ z.1))
  {L : (Fin k → ℝ) →+ WO S T} (hL : IsRealFrame L)
end RealCont
end Formalism.IndefR.Eqv
end


