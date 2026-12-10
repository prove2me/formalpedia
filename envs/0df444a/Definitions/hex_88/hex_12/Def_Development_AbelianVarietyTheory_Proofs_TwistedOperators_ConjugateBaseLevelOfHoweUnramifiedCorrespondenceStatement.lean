-- Prove2me | Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateBaseLevelOfHoweUnramifiedCorrespondenceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateBaseLevelOfHoweUnramifiedCorrespondenceStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:53:29.782314+00:00
-- url     : https://prove2.me/theorems/88128c02-4812-5481-9207-af4a1c16db2b
-- title:
--   Conjugate Base Level Of Howe Unramified Correspondence Statement
-- statement:
--   Definitions and structural lemmas for Conjugate Base Level Of Howe Unramified Correspondence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjugateBaseLevelOfHoweUnramifiedCorrespondenceStatement.lean

import Mathlib
import Definitions.hex_ff.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateBaseLevelOfHoweUnramifiedCorrespondence
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar


