-- Prove2me | Definitions.hex_1b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelFinitePointMemSpanRationalFormLifts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelFinitePointMemSpanRationalFormLifts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:14:28.041745+00:00
-- url     : https://prove2.me/theorems/1b68bb6c-c593-5552-938a-bedc497122bf
-- title:
--   Theta Kernel Finite Point Mem Span Rational Form Lifts
-- statement:
--   Definitions and structural lemmas for Theta Kernel Finite Point Mem Span Rational Form Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelFinitePointMemSpanRationalFormLifts.lean

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesFourth
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_44.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaLevelVPCore
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelTensorValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.KernelSpanCore
open GlobalTheory.KernelSpan
end GlobalTheory.KernelSpanCore


