-- Prove2me | Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRealPointsFixFiniteAdelicHoms
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRealPointsFixFiniteAdelicHoms
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:13:33.529541+00:00
-- url     : https://prove2.me/theorems/b47042b2-ad6d-576b-a5ef-9353ed3f27bb
-- title:
--   Unitary Real Points Fix Finite Adelic Homs
-- statement:
--   Definitions and structural lemmas for Unitary Real Points Fix Finite Adelic Homs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryRealPointsFixFiniteAdelicHoms.lean

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
noncomputable section
namespace GlobalTheory.RealWeilFinFix
end GlobalTheory.RealWeilFinFix


