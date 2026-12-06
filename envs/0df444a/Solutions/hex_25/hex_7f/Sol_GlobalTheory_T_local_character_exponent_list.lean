-- Prove2me | solution 1 for GlobalTheory.T.local_character_exponent_list
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:26:04.847326+00:00
-- url     : https://prove2.me/submissions/65da472e-73cd-4715-9c7f-ab49311dcbd4

import Mathlib
import Definitions.hex_78.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterExponentList
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterExponentListStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_89.hex_d0.Thm_GlobalTheory_LeviBlockExponentLocal_position_exponents


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.GeometricLemmaFiltration → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (N i : ℕ) (hi : i + 1 ≤ N) (b : Fin 2 → ℕ) (hb : b 0 + b 1 = N) (χ : Fin 2 → kˣ →* ℂˣ),
    (∀ j, IsSmoothChar (χ j)) → (∀ j y, ‖((χ j y : ℂˣ) : ℂ)‖ = 1) → ∀ ϖ : kˣ, ∃ L : List ℂ,
      (∀ c ∈ L, ∃ (j : Fin 2) (l : ℕ), l ≤ i ∧ ‖c‖ = nabs k ϖ ^ ((1 - (b j : ℝ)) / 2 + l)) ∧
      ∀ w, polyAt (jac (blockIndex hi) (pairInd k b hb χ) (blockScalar₂ k N i ϖ)) L w = 0 := by
  first | exact @GlobalTheory.LeviBlockExponentLocal.position_exponents | exact GlobalTheory.LeviBlockExponentLocal.position_exponents | (intros; apply GlobalTheory.LeviBlockExponentLocal.position_exponents <;> assumption)
end _root_.GlobalTheory.T
