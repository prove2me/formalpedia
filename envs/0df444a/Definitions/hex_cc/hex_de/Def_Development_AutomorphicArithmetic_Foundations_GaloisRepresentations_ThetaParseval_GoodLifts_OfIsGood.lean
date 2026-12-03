-- Prove2me | Definitions.hex_cc.hex_de.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_GoodLifts_OfIsGood
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_GoodLifts_OfIsGood
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:09:14.214153+00:00
-- url     : https://prove2.me/theorems/ccdeb138-4e18-501b-8a7b-0a6eb4303e9e
-- title:
--   Of Is Good
-- statement:
--   Definitions and structural lemmas for Of Is Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/GoodLifts/OfIsGood.lean

import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace UpperTheory.TP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
structure GoodNG (B : Base F E) : Prop where
  cm : IsCMExt F E σ
  unram : Algebra.Unramified (𝓞 F) (𝓞 E)
  std : IsStd B.ψ
  inert : ∀ v w, Formalism.UG.IsInertAt F E v w → (2 : 𝓞 F) ∉ v.asIdeal ∧ 3 < Ideal.absNorm v.asIdeal ∧ PsiUnr B.ψ v
  psiP : ∀ v ∈ B.P, PsiUnr B.ψ v
end UpperTheory.TP
end


