-- Prove2me | solution 1 for GlobalTheory.T.polynomial_data_local_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:23:30.565474+00:00
-- url     : https://prove2.me/submissions/483865d6-4ae8-4a18-84c2-6e5c9a3ebd3e

import Mathlib
import Definitions.hex_59.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalExpansion
import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_19.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataLocalExpansionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_5a.hex_d0.Thm_GlobalTheory_ThKGlobLoc_exists_sum_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W),
    GlobalTheory.ThK.KP → IsTriple B G X om om' → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M,
    ∃ (m : ℕ) (φ : Fin m → (Fin a × Fin (a + a') → Fv F B.v₁) → ℂ)
      (L : Fin m → ((Fin a × Fin (a + a') → Fv F B.v₁) → ℂ) →ₗ[ℂ] (UA σ G.W.J → ℂ)),
      (∀ j, φ j ∈ GlobalTheory.WeilM.SB (Fin a × Fin (a + a') → Fv F B.v₁)) ∧ (∀ j, augAt om B.v₁ ≤ LinearMap.ker (L j)) ∧
      (∀ j, ∀ h ∈ UAt σ G.W (evFin F B.v₁), ∀ ψ ∈ GlobalTheory.WeilM.SB (Fin a × Fin (a + a') → Fv F B.v₁),
        ∀ ψ₁ ∈ GlobalTheory.WeilM.SB (Fin a × Fin (a + a') → Fv F B.v₁), Acts (evFin F B.v₁) (om (1, h)) ψ ψ₁ →
          ∀ y, L j ψ₁ y = L j ψ (y * h)) ∧
      G.M.I om Φ = ∑ j, L j (φ j) := by
  first | exact @GlobalTheory.ThKGlobLoc.exists_sum_local | exact GlobalTheory.ThKGlobLoc.exists_sum_local | (intros; apply GlobalTheory.ThKGlobLoc.exists_sum_local <;> assumption)
end _root_.GlobalTheory.T
