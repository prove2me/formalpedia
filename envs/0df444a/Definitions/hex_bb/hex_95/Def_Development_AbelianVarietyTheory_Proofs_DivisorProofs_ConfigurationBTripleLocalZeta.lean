-- Prove2me | Definitions.hex_bb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBTripleLocalZeta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationBTripleLocalZeta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T00:19:20.385928+00:00
-- url     : https://prove2.me/theorems/bb95fa14-6960-5488-a03f-ea95e7989c65
-- title:
--   Configuration BTriple Local Zeta
-- statement:
--   Definitions and structural lemmas for Configuration BTriple Local Zeta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigurationBTripleLocalZeta.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_f3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerLocalPartConfigBFirst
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.ThK.ConeEuler GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.RealBBound
open GlobalTheory.ConeArchBCont GlobalTheory.ArchUniq GlobalTheory.ConeArchB GlobalTheory.RealWeil GlobalTheory.IndLine GlobalTheory.ThK.RealB GlobalTheory.ConeSoB GlobalTheory.XTermDecay GlobalTheory.HeisSchA GlobalTheory.DiffDecay GlobalTheory.EvZeroInf GlobalTheory.Published.Metaplectic
open scoped Classical
end GlobalTheory.ThK.RealBBound


