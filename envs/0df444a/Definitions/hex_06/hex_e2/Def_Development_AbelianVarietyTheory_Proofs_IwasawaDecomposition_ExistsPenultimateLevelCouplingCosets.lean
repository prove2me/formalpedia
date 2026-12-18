-- Prove2me | Definitions.hex_06.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPenultimateLevelCouplingCosets
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPenultimateLevelCouplingCosets
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T01:42:23.746495+00:00
-- url     : https://prove2.me/theorems/06e205a9-2abb-5f25-9cfa-4631a4a74a7a
-- title:
--   Exists Penultimate Level Coupling Cosets
-- statement:
--   Definitions and structural lemmas for Exists Penultimate Level Coupling Cosets, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsPenultimateLevelCouplingCosets.lean

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_63.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevJCosetsOfFurther
import Definitions.hex_5e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FurtherPlacesGroupContainsChartLevelsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.Mem.Col2.TwistLevel
end GlobalTheory.Mem.Col2.TwistLevel
end


