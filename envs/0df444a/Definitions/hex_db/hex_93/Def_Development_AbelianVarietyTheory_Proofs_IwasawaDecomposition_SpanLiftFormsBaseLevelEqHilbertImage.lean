-- Prove2me | Definitions.hex_db.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanLiftFormsBaseLevelEqHilbertImage
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanLiftFormsBaseLevelEqHilbertImage
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:01:02.519866+00:00
-- url     : https://prove2.me/theorems/db936b40-ddb8-5255-a97d-9142ae8ba1c9
-- title:
--   Span Lift Forms Base Level Eq Hilbert Image
-- statement:
--   Definitions and structural lemmas for Span Lift Forms Base Level Eq Hilbert Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SpanLiftFormsBaseLevelEqHilbertImage.lean

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_1c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanEigenformsAdelicFormsIffClassPresentationStatement
import Definitions.hex_f2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelAdelicTypeImpliesLiftLawStatement
import Definitions.hex_f6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLawImpliesAdelicExtensionBaseLevelStatement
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
noncomputable section
namespace GlobalTheory.LiftSpan
end GlobalTheory.LiftSpan


