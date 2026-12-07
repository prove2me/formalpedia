-- Prove2me | Definitions.hex_e9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocalIdealNotMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocalIdealNotMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:07:43.977767+00:00
-- url     : https://prove2.me/theorems/e98c56b1-7437-5219-9eab-b7fde67cd9dc
-- title:
--   Schrodinger Local Ideal Not Mem
-- statement:
--   Definitions and structural lemmas for Schrodinger Local Ideal Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerLocalIdealNotMem.lean

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_53.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneHermitianIdealCoprimeStatement
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSkewIdealCoprimeStatement
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAIdeleUnitIntegralIdentity
import Definitions.hex_3c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalUnitLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler GlobalTheory.LocIdeal
open GlobalTheory.Doubling (absE)
open Formalism.L2.Host (aboveF)
open scoped Classical
open scoped GlobalTheory.VacAny
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
namespace GlobalTheory.SuppOutQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end GlobalTheory.SuppOutQ
namespace GlobalTheory.SuppOutQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end GlobalTheory.SuppOutQ
namespace GlobalTheory.SuppOutQ
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end GlobalTheory.SuppOutQ
namespace GlobalTheory.SuppOutQ
end GlobalTheory.SuppOutQ


