-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.sndA_idem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:05:14.864907+00:00
-- url     : https://prove2.me/submissions/979bc540-5245-430e-a8e6-8653e9fb05cc

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_fe.hex_1a.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TameAtOne
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Mathlib.NumberTheory.NumberField.ClassNumber
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D) {ε : AF D.host.F}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution (hε : IsIdempotentElem ε) : sndA D.host.F ε ∈ Formalism.UG.intAd D.host.F := by
  intro v
  have h : IsIdempotentElem (evalV D.host.F v (sndA D.host.F ε)) := by
    show _ * _ = _
    rw [← map_mul, ← map_mul, hε.eq]
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h with h0 | h1
  · show evalV D.host.F v (sndA D.host.F ε) ∈ _
    rw [h0]; exact zero_mem _
  · show evalV D.host.F v (sndA D.host.F ε) ∈ _
    rw [h1]; exact one_mem _
end Formalism.IndefR.Fin.LevelGroupLemmas
