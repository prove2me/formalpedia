-- Prove2me | Definitions.hex_e7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitLocalLevelFirstFactorReadsComponent
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitLocalLevelFirstFactorReadsComponent
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T21:58:25.109051+00:00
-- url     : https://prove2.me/theorems/e7129ed9-2b31-59d0-b5e4-8a3adb760796
-- title:
--   Split Local Level First Factor Reads Component
-- statement:
--   Definitions and structural lemmas for Split Local Level First Factor Reads Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitLocalLevelFirstFactorReadsComponent.lean

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Mem.Col2.AdFirst
end GlobalTheory.Mem.Col2.AdFirst


