-- Prove2me | Definitions.hex_cf.hex_e4.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftUniqueness
-- name    : Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ThetaLiftUniqueness
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:11.109826+00:00
-- url     : https://prove2.me/theorems/cfe4d34f-e127-5f19-a238-f02c160a06fc
-- title:
--   Theta Lift Uniqueness
-- statement:
--   Definitions and structural lemmas for Theta Lift Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/ThetaLiftUniqueness.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IndefiniteRowSideFullHecke.ThetaLiftUniqueness
open Formalism.BasicNotions Formalism.MainNotions.N
def EachRowHasThetaLift {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
    (A : NAut N) : Prop :=
  ∀ (i : N.Loc) (σ : what₂.FT), what₂.isot (N.j i) σ ≠ ⊥ → ∃ P : A.AV i, thetaOf N A i σ P
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
end GlobalTheory.IndefiniteRowSideFullHecke.ThetaLiftUniqueness


