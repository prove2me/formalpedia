-- Prove2me | solution 1 for GlobalTheory.EtC.Rel.pull_preservesFiniteLimits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:46.501696+00:00
-- url     : https://prove2.me/submissions/7dfb49ef-10fb-499d-b27d-f61ead8dddcd

import Mathlib
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsContinuousForgetForget
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyEquivEllAdicCohomology
import Definitions.hex_b3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PullPreservesFiniteLimits
import Theorems.hex_e6.hex_1c.Thm_GlobalTheory_Et_Small_lan_preservesFiniteLimits


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Rel
set_option backward.isDefEq.respectTransparency.types false
namespace GlobalTheory.EtC.Rel
theorem _root_.solution (R : Type) [CommRing R] {X Y : Scheme.{0}} (f : Y ⟶ X) :
    PreservesFiniteLimits (pull R f) := by
  have : AB5OfSize.{0, 1} (ModuleCat.{1} (ULift.{1} R)) := AB5OfSize_of_univLE.{0, 1, 1, 1} _
  have hf (U : Y.Etaleᵒᵖ) : IsFiltered (CostructuredArrow (bc f).op U) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence (bc f) (unop U))
  have : PreservesFiniteLimits ((bc f).op.lan : (_ ⥤ _ ⥤ ModuleCat.{1} (ULift.{1} R))) :=
    GlobalTheory.Et.Small.lan_preservesFiniteLimits _ _ (fun U => by have := hf U; infer_instance)
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits (bc f) _ _ _
end GlobalTheory.EtC.Rel
