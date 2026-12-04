-- Prove2me | Definitions.hex_35.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomEqOnAdjoinSimple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomEqOnAdjoinSimple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T14:21:56.956337+00:00
-- url     : https://prove2.me/theorems/35ae0b45-88cd-5969-84ee-52f3dfd0f199
-- title:
--   Ring Hom Eq On Adjoin Simple
-- statement:
--   Definitions and structural lemmas for Ring Hom Eq On Adjoin Simple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomEqOnAdjoinSimple.lean

import Mathlib
import Definitions.hex_ee.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadingsExistRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open scoped TensorProduct InnerProductSpace
open GlobalTheory.GalLift
namespace GlobalTheory.GalLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.GalLift


