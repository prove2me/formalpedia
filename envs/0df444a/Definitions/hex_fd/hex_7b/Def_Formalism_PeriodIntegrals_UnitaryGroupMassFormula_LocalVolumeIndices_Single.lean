-- Prove2me | Definitions.hex_fd.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Single
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:10:36.737037+00:00
-- url     : https://prove2.me/theorems/fd7bcfbf-f031-5c65-b7ad-9f95052a678f
-- title:
--   Single
-- statement:
--   Definitions and structural lemmas for Single, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/Single.lean

import Mathlib
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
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
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
def SngSurj : Prop :=
  ∀ (I : AutInst) (p : HeightOneSpectrum (𝓞 I.F)) (k : HA (Fv I.F p) I.cm.sig I.J),
    k ∈ Kv I.cm.sig I.J (I.L : Set (Fin I.n → I.E)) p →
    ∃ h : HA (Af I.F) I.cm.sig I.J, h ∈ Kf I.cm.sig I.J (I.L : Set (Fin I.n → I.E)) ∧
      piV I p h = k ∧ ∀ v : HeightOneSpectrum (𝓞 I.F), v ≠ p → piV I v h = 1
end PI.MassDataKppVolLemmas


