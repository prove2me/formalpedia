-- Prove2me | Definitions.hex_76.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKOOfIsGLO
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKOOfIsGLO
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:36:21.809733+00:00
-- url     : https://prove2.me/theorems/76eeb7d4-e0a1-5de9-8347-5886cdafeda2
-- title:
--   Mem KOOf Is GLO
-- statement:
--   Definitions and structural lemmas for Mem KOOf Is GLO, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemKOOfIsGLO.lean

import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_be.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmaller
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable local instance measFvZetaA {F : Type} [Field F] [NumberField F] (v : Pl F) : MeasurableSpace (Fv F v) := borel _
local instance borelFvZetaA {F : Type} [Field F] [NumberField F] (v : Pl F) : BorelSpace (Fv F v) := ⟨rfl⟩
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
noncomputable section
namespace GlobalTheory.StdPairZeta
open GlobalTheory.OneSquareZeta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
end GlobalTheory.StdPairZeta


