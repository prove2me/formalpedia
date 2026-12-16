-- Prove2me | Definitions.hex_74.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanHeisenbergTranslatesVacuumInertPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanHeisenbergTranslatesVacuumInertPlace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:29:08.683313+00:00
-- url     : https://prove2.me/theorems/74f6ef96-d20f-5454-8ee2-d795b51b38e9
-- title:
--   Span Heisenberg Translates Vacuum Inert Place
-- statement:
--   Definitions and structural lemmas for Span Heisenberg Translates Vacuum Inert Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanHeisenbergTranslatesVacuumInertPlace.lean

import Mathlib
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertLocalUniformizerImports
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_96.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocZero
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_53.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslatesSpanSchwartz
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open scoped GlobalTheory.VacAny
namespace GlobalTheory.InertSpan
end GlobalTheory.InertSpan


