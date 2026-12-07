-- Prove2me | Definitions.hex_79.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionTheoryAnisotropicCompactQuotient
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionTheoryAnisotropicCompactQuotient
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:49:54.98979+00:00
-- url     : https://prove2.me/theorems/79038415-6d2c-5042-a55c-2e3b3cb654b1
-- title:
--   Reduction Theory Anisotropic Compact Quotient
-- statement:
--   Definitions and structural lemmas for Reduction Theory Anisotropic Compact Quotient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReductionTheoryAnisotropicCompactQuotient.lean

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_dc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicDoubleCosetFinite
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
namespace GlobalTheory.ThK.DefCocompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.DefCocompact


