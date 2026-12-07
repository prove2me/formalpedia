-- Prove2me | Definitions.hex_e9.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedKernelCharacterIsTameHeckeUnramifiedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedKernelCharacterIsTameHeckeUnramifiedStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:08:05.531706+00:00
-- url     : https://prove2.me/theorems/e9ac07bb-afd0-51e8-81a1-d6484a4f03cf
-- title:
--   Twisted Kernel Character Is Tame Hecke Unramified Statement
-- statement:
--   Definitions and structural lemmas for Twisted Kernel Character Is Tame Hecke Unramified Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedKernelCharacterIsTameHeckeUnramifiedStatement.lean

import Mathlib
import Definitions.hex_9c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedKernelCharacterIsTameHeckeUnramified
import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_da.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapOfOfExtends
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_1c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BaseRatAtOfPhaseOne
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuples
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCore
import Definitions.hex_eb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstUpToCenter
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_8b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NotMemOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)


