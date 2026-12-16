-- Prove2me | Definitions.hex_a6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleEqZeroOfComp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleEqZeroOfComp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:05.732672+00:00
-- url     : https://prove2.me/theorems/a6f22b63-6385-5eeb-9f12-2c1f5f6db835
-- title:
--   Adele Eq Zero Of Comp
-- statement:
--   Definitions and structural lemmas for Adele Eq Zero Of Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleEqZeroOfComp.lean

import Mathlib
import Definitions.hex_be.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocMInvMul
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling
open GlobalTheory.SWLit GlobalTheory.SWWeil GlobalTheory.SWACase GlobalTheory.SWLow GlobalTheory.SWMidF GlobalTheory.SWOpCase GlobalTheory.SWOpFin
namespace GlobalTheory.SWOpFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E}
end GlobalTheory.SWOpFin


