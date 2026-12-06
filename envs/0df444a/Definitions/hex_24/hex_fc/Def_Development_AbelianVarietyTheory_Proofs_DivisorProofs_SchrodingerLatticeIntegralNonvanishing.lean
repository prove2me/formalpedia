-- Prove2me | Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeIntegralNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLatticeIntegralNonvanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:01:35.771798+00:00
-- url     : https://prove2.me/theorems/24fc2dfc-5acd-56ba-bb18-ad8d92427120
-- title:
--   Schrodinger Lattice Integral Nonvanishing
-- statement:
--   Definitions and structural lemmas for Schrodinger Lattice Integral Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLatticeIntegralNonvanishing.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_68.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorUnitaryAdelicL2
import Definitions.hex_69.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledCosetIndicatorSchwartz
import Definitions.hex_05.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaledIntegralFiniteAdelePointsSubsetNhds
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
namespace GlobalTheory.LagrFormNZ
end GlobalTheory.LagrFormNZ
namespace GlobalTheory.LagrFormNZ
end GlobalTheory.LagrFormNZ


