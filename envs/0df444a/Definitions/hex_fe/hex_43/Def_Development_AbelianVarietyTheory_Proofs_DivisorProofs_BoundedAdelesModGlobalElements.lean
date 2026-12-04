-- Prove2me | Definitions.hex_fe.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesModGlobalElements
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesModGlobalElements
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T21:14:20.998065+00:00
-- url     : https://prove2.me/theorems/fe432ee0-0769-5c44-947b-d394d78459a0
-- title:
--   Bounded Adeles Mod Global Elements
-- statement:
--   Definitions and structural lemmas for Bounded Adeles Mod Global Elements, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedAdelesModGlobalElements.lean

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
namespace GlobalTheory.QhtUnip.ApproxBdd
open GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.QhtUnip.ApproxBdd
namespace GlobalTheory.QhtUnip
open GlobalTheory.AdelicU GlobalTheory.QhtUnip.ApproxBdd
end GlobalTheory.QhtUnip


