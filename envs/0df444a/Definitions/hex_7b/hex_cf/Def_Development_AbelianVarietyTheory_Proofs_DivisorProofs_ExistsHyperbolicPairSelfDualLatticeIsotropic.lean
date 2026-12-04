-- Prove2me | Definitions.hex_7b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:06:23.69134+00:00
-- url     : https://prove2.me/theorems/7bcfbdde-8f80-575a-ab54-3c7e0bca5df1
-- title:
--   Exists Hyperbolic Pair Self Dual Lattice Isotropic
-- statement:
--   Definitions and structural lemmas for Exists Hyperbolic Pair Self Dual Lattice Isotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHyperbolicPairSelfDualLatticeIsotropic.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_f1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionHermitianLinearFormFgModuleStatement
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicDualPartnerSelfDualHermitianLattiStatement
import Definitions.hex_b9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualHermitianLatticeExistsNonzeroPairingStatement
import Definitions.hex_a1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitEmbeddingIntegralAndMaximalIdealStatement
import Definitions.hex_76.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleFractionalIdealIntegralAvoidMaximalsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
namespace GlobalTheory.HypPairLat
end GlobalTheory.HypPairLat


