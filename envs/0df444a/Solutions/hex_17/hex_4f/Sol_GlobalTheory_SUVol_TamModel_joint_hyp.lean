-- Prove2me | solution 1 for GlobalTheory.SUVol.TamModel.joint_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:22:35.563718+00:00
-- url     : https://prove2.me/submissions/64bca4c9-3785-48f3-9372-d61e19714385

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_39.hex_b7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PosOfTorusNoLe
import Definitions.hex_94.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusNoLeClassNoRankOne
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Theorems.hex_6d.hex_57.Thm_GlobalTheory_SUVol_TamModel_exists_sReps
import Theorems.hex_67.hex_de.Thm_GlobalTheory_SUVol_TamModel_exists_cmType
import Theorems.hex_10.hex_d3.Thm_GlobalTheory_SUVol_TamModel_exists_lie_one
import Theorems.hex_a2.hex_bf.Thm_GlobalTheory_SUVol_TamModel_exists_lie_hyp
import Theorems.hex_12.hex_24.Thm_Formalism_Q3_TypesB_exists_cmType
import Theorems.hex_2e.hex_b7.Thm_GlobalTheory_UCls_Model_exists_field
import Theorems.hex_38.hex_91.Thm_GlobalTheory_UCls_Model_selfDual_hyp
import Theorems.hex_b3.hex_f4.Thm_GlobalTheory_UCls_Model_selfDual_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.TamModel
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.UCls.Model GlobalTheory.SUVol
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Up.Definite
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SUVol.TamModel
theorem _root_.solution : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsCMField E) (Ψ : Finset (E →+* ℂ)),
    Unr E ∧ (∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) ∧
    ∀ G : Matrix (Fin 2) (Fin 2) E, G = 1 ∨ G = !![0, 1; 1, 0] →
      ∃ (Λ : Submodule (𝓞 E) (Fin 2 → E)) (e : Fin (2 ^ 2 - 1) → Matrix (Fin 2) (Fin 2) E)
        (J : Type) (s : J → Matrix (Fin 2) (Fin 2) (RA (maximalRealSubfield E) E)),
        SelfDualLat G Λ ∧ (∀ i, e i ∈ lieLat G Λ) ∧ LinearIndependent (maximalRealSubfield E) e ∧
          IsSReps G (Λ : Set (Fin 2 → E)) 1 s := by
  obtain ⟨E, _, _, _, hU, -⟩ := exists_field
  obtain ⟨Ψ, hΨ⟩ := exists_cmType E
  refine ⟨E, inferInstance, inferInstance, inferInstance, Ψ, hU, hΨ, fun G hG => ?_⟩
  obtain ⟨J, s, -, hs⟩ := exists_sReps G (intVec E 2 : Set (Fin 2 → E)) 1
  rcases hG with rfl | rfl
  · obtain ⟨e, h1, h2⟩ := exists_lie_one (E := E)
    exact ⟨_, e, J, s, selfDual_one, h1, h2, hs⟩
  · obtain ⟨e, h1, h2⟩ := exists_lie_hyp (E := E)
    exact ⟨_, e, J, s, selfDual_hyp.1, h1, h2, hs⟩
end GlobalTheory.SUVol.TamModel
