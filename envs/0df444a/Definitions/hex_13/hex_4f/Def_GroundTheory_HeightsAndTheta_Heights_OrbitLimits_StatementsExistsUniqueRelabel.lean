-- Prove2me | Definitions.hex_13.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsExistsUniqueRelabel
-- name    : GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsExistsUniqueRelabel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-24T00:29:44.152796+00:00
-- url     : https://prove2.me/theorems/134f66ce-717e-4ce3-9f38-5461217838a9
-- title:
--   Statements Exists Unique Relabel
-- statement:
--   Definitions and structural lemmas for Statements Exists Unique Relabel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/StatementsExistsUniqueRelabel.lean

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w v' w'
def ExistsUniqueRelabel.Statement : Prop :=
  ∀ (F : Type u) [Field F] (K : Type v) [Fintype K] (ι : K → Type w) [∀ k, Fintype (ι k)]
    (K' : Type v') [Fintype K'] (ι' : K' → Type w') [∀ k, Fintype (ι' k)] (e : K ≃ K'),
    (∀ k, ι k ≃ ι' (e k)) → ExistsUniqueStatement F ι' → ExistsUniqueStatement F ι
def ExistsUniqueRelabel.renaming_example :
    (PUnit.{2} ≃ Unit) × (∀ k : PUnit.{2}, ULift.{1} (Fin 2) ≃ (fun _ : Unit => Fin 2) (Equiv.punitEquivPUnit k)) :=
  ⟨Equiv.punitEquivPUnit, fun _ => Equiv.ulift⟩
end GroundTheory.Heights₂.Heights.Targets


