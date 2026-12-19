-- Prove2me | Definitions.hex_81.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientMapExtensionOverEnlargedBase
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientMapExtensionOverEnlargedBase
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T12:47:18.464338+00:00
-- url     : https://prove2.me/theorems/81e262d9-904e-5655-90c3-7e7ff500f823
-- title:
--   Exists Coefficient Map Extension Over Enlarged Base
-- statement:
--   Definitions and structural lemmas for Exists Coefficient Map Extension Over Enlarged Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoefficientMapExtensionOverEnlargedBase.lean

import Mathlib
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmPinsLev
import Definitions.hex_79.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteFamilyCoefficientMapsMulRootOfUnityStatement
import Definitions.hex_55.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientMapEnlargedBaseEqComplexMultipleStatement
import Definitions.hex_ac.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientMapsAgreeRootOfUnityEnlargedStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.R3.Rw.OmCoef
end GlobalTheory.Mem.R3.Rw.OmCoef
end


