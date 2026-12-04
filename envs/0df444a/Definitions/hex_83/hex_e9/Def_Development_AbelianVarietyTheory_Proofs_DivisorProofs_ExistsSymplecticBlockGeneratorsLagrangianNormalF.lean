-- Prove2me | Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalF
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalF
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:16:59.760984+00:00
-- url     : https://prove2.me/theorems/83e90212-20b6-54a9-a12f-0dcb20f3f42b
-- title:
--   Exists Symplectic Block Generators Lagrangian Normal F
-- statement:
--   Definitions and structural lemmas for Exists Symplectic Block Generators Lagrangian Normal F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticBlockGeneratorsLagrangianNormalF.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicSvN
open scoped Matrix
namespace GlobalTheory.AdelicSvN.LagrangianNormalForm
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
end GlobalTheory.AdelicSvN.LagrangianNormalForm


