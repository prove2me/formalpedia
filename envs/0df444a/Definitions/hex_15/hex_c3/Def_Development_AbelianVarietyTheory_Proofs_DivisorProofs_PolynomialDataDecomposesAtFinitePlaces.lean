-- Prove2me | Definitions.hex_15.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataDecomposesAtFinitePlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataDecomposesAtFinitePlaces
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:44:01.774094+00:00
-- url     : https://prove2.me/theorems/15c3f8fd-467a-579b-9d0c-a95105a16c6d
-- title:
--   Polynomial Data Decomposes At Finite Places
-- statement:
--   Definitions and structural lemmas for Polynomial Data Decomposes At Finite Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDataDecomposesAtFinitePlaces.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImgSet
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.ThK.CycGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.CycGen
end


