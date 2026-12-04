-- Prove2me | Definitions.hex_1c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanEigenformsAdelicFormsIffClassPresentationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanEigenformsAdelicFormsIffClassPresentationStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:47:07.223667+00:00
-- url     : https://prove2.me/theorems/1c04b40c-7793-5497-ba7a-a1d76dbad380
-- title:
--   Span Eigenforms Adelic Forms Iff Class Presentation Statement
-- statement:
--   Definitions and structural lemmas for Span Eigenforms Adelic Forms Iff Class Presentation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanEigenformsAdelicFormsIffClassPresentationStatement.lean

import Mathlib
import Definitions.hex_c7.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanEigenformsAdelicFormsIffClassPresentation
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Definitions.hex_0a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDefiniteOfAllPlus
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3


