-- Prove2me | Definitions.hex_63.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVKer
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVKer
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:24:19.224731+00:00
-- url     : https://prove2.me/theorems/636842c1-a4c9-5443-ae21-d72e627f1201
-- title:
--   Carrier Joint Quot St VKer
-- statement:
--   Definitions and structural lemmas for Carrier Joint Quot St VKer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVKer.lean

import Mathlib
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def StVFix (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) : Prop :=
  ∀ w, OkPt X u u' w → ∀ v : InfinitePlace X.B.I.F, ∀ y ∈ StV X u u' (gamW X u u' w) v,
    (∀ a, uMat y *ᵥ fam (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c)) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u)) a =
      fam (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c)) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u)) a) →
    (∀ b, uMat y *ᵥ (uMat (gamW X u u' w v) *ᵥ
        fam (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c)) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u')) b) =
      uMat (gamW X u u' w v) *ᵥ
        fam (fun c => Formalism.L2.SG.HidaSetting.rv X.B.I v (X.eR c)) (Formalism.L2.SG.HidaSetting.rv X.B.I v (X.zR u')) b) →
    y = 1
end Formalism.L2.SG.Pf.Carrier.JointQuot


