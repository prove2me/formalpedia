-- Prove2me | Definitions.hex_47.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeKEquivariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowDegreeKEquivariant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T22:03:51.193029+00:00
-- url     : https://prove2.me/theorems/470f0ed9-6c11-57bb-953f-249c6a48866a
-- title:
--   Low Degree KEquivariant
-- statement:
--   Definitions and structural lemmas for Low Degree KEquivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowDegreeKEquivariant.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_59.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KStab
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_99.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KEqOnId
import Definitions.hex_52.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartCompactStableStatement
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartFiniteDimensionalStatement
import Definitions.hex_94.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLinePolynomialEquivarianceStatement
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeOddMapLeStatement
import Definitions.hex_41.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeEvenMapLeStatement
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowPartKEquivariantExtensionStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.LowKStep
end GlobalTheory.LowKStep


