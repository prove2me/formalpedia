-- Prove2me | Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepScalarCharOfSignature
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepScalarCharOfSignature
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:31:45.822689+00:00
-- url     : https://prove2.me/theorems/aa32083f-3a0a-5ae4-8a0a-6c9fcfbc9e48
-- title:
--   Weil Rep Scalar Char Of Signature
-- statement:
--   Definitions and structural lemmas for Weil Rep Scalar Char Of Signature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepScalarCharOfSignature.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_27.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalVacuumEigenLatticeStatement
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenAtAllPlacesStatement
import Definitions.hex_ea.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAdelicSliceSmoothStatement
import Definitions.hex_a8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepSliceFiniteOpStatement
import Definitions.hex_bd.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumUniqueProductEigenStatement
import Definitions.hex_32.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumProductExistsNonzeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
namespace GlobalTheory.VacLine
end GlobalTheory.VacLine


