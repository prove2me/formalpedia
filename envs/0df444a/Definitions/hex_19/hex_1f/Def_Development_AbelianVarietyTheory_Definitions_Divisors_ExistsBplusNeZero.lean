-- Prove2me | Definitions.hex_19.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBplusNeZero
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBplusNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:14:15.439221+00:00
-- url     : https://prove2.me/theorems/191f7054-ce4c-5dc1-a215-cd90f2412ec2
-- title:
--   Exists Bplus Ne Zero
-- statement:
--   Definitions and structural lemmas for Exists Bplus Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsBplusNeZero.lean

import Mathlib
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_d5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuotVolumeNeZeroNeTop
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_bd.hex_43.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsOmegaLeb
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
namespace GlobalTheory.FunObjModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil)
example (t : T) : (givenPath t 3).arrows = [.down t 0 2, .down t 0 1, .down t 0 0, .right 0 0, .right 1 0, .right 2 0] ∧
    (oppPath t 3).arrows = [.right 0 3, .right 1 3, .right 2 3, .down t 3 2, .down t 3 1, .down t 3 0] := ⟨rfl, rfl⟩
example (M : Vol G) (t : T) (f : ∀ j : Fin 2, Sch G (.down t 0 j)) (u : Fn G (.grid 0 2)) :
    liftP W M (downPath t 0 2) (downFam t 0 2 f) u = liftA W M (.down t 0 0) (f 0) (liftA W M (.down t 0 1) (f 1) u) := rfl
end GlobalTheory.FunObjModel
end


