-- Prove2me | solution 1 for GlobalTheory.T.rational_conjugate_unipotent_radical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:33:43.956989+00:00
-- url     : https://prove2.me/submissions/815f14b0-1ffa-494f-a5f8-58e1fbfa7aec

import Mathlib
import Definitions.hex_79.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalConjugateUnipotentRadical
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_96.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalConjugateUnipotentRadicalStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_9f.hex_b4.Thm_GlobalTheory_CuspConjRad_conj_mem_unipRad
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (n r : ℕ) (J : Matrix (Fin n) (Fin n) E) (γ : GRat σ J) (C₀ C : Matrix (Fin n) (Fin r) E)
    (D D' : Matrix (Fin r) (Fin r) E), D * D' = 1 → D' * D = 1 → (γ.1 : Matrix (Fin n) (Fin n) E) * C₀ = C * D →
      ∀ g ∈ unipRad σ J C₀, ratEmb σ J γ * g * (ratEmb σ J γ)⁻¹ ∈ unipRad σ J C := by
  first | exact @GlobalTheory.CuspConjRad.conj_mem_unipRad | exact GlobalTheory.CuspConjRad.conj_mem_unipRad | (intros; apply GlobalTheory.CuspConjRad.conj_mem_unipRad <;> assumption)
end _root_.GlobalTheory.T
