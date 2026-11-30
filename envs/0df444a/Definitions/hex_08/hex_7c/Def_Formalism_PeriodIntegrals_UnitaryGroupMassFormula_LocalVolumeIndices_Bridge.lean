-- Prove2me | Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T06:52:47.480063+00:00
-- url     : https://prove2.me/theorems/087c4a61-a36a-4478-af59-e38411e9bccb
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/Bridge.lean

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_73.hex_26.Def_Formalism_PeriodIntegrals_AdBridgeSteps
import Definitions.hex_0c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BridgeFinK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures NumberField IsDedekindDomain Formalism.L2.SG.AdBridge
open scoped TensorProduct Matrix
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst) (hb : AdBridgeIso I)
def tf (x : I.Gf) : HA (Af I.F) I.cm.sig I.J := (splitA I.cm.sig I.J (toHA I hb (1, x))).2
def tfHom : I.Gf →* HA (Af I.F) I.cm.sig I.J :=
  (MonoidHom.snd _ _).comp ((splitA I.cm.sig I.J).comp
    ((toHA I hb : I.GA →* HAd I).comp (MonoidHom.inr _ _)))
def swapE : I.E ⊗[I.F] Af I.F ≃ₐ[I.F] Af I.F ⊗[I.F] I.E := Algebra.TensorProduct.comm I.F I.E (Af I.F)
end PI.MassDataKppVolLemmas


