-- Prove2me | Definitions.hex_6a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplementaryAdelicSchwartzArchimedeanReplaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplementaryAdelicSchwartzArchimedeanReplaceStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T02:09:02.396175+00:00
-- url     : https://prove2.me/theorems/6a58a56c-8cea-5c48-a48d-126a45549c09
-- title:
--   Complementary Adelic Schwartz Archimedean Replace Statement
-- statement:
--   Definitions and structural lemmas for Complementary Adelic Schwartz Archimedean Replace Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ComplementaryAdelicSchwartzArchimedeanReplaceStatement.lean

import Mathlib
import Definitions.hex_0b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplementaryAdelicSchwartzArchimedeanReplace
import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_63.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPairReading
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaTransformDarbouxModelLinearInjectiveStatement
import Definitions.hex_27.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels


