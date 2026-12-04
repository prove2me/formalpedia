-- Prove2me | Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:40.19996+00:00
-- url     : https://prove2.me/theorems/23335d14-14f2-5cc7-8053-371ed5aae456
-- title:
--   Ip Theta
-- statement:
--   Definitions and structural lemmas for Ip Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/IpTheta.lean

import Definitions.hex_9d.hex_d8.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaSquareIntegrable
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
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
open scoped TensorProduct ContDiff ENNReal
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Basic
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
end Basic
section L2
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
end L2
section Unit
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
end Unit
section Cont
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
end Cont
end Formalism.IndefR.Eqv
end


