-- Prove2me | Definitions.hex_99.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentStarCompatibleOfLabellingAgree
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesIdempotentStarCompatibleOfLabellingAgree
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:58:45.310487+00:00
-- url     : https://prove2.me/theorems/99854263-6ae2-5dd1-8598-6b01596142c9
-- title:
--   Series Idempotent Star Compatible Of Labelling Agree
-- statement:
--   Definitions and structural lemmas for Series Idempotent Star Compatible Of Labelling Agree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SeriesIdempotentStarCompatibleOfLabellingAgree.lean

import Mathlib
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
attribute [local instance] GlobalTheory.TypeRec.factG
namespace GlobalTheory.GoodTypes
end GlobalTheory.GoodTypes


