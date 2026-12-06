-- Prove2me | solution 2 for PositivityTheory.RL.Fock.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:47:01.564337+00:00
-- url     : https://prove2.me/submissions/7ba25c5d-b7e1-4974-990c-045673dbc2d8

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_3b.hex_de.Thm_PositivityTheory_RL_Fock_eq_zero_of_piInf
import Theorems.hex_2a.hex_6a.Thm_PositivityTheory_RL_Fock_exists_section
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {P Q R S : ℕ}
namespace PositivityTheory.RL.Fock
theorem _root_.solution (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) (A : InfinitePlace F → Matrix α (Ix P Q) ℂ)
    (C : InfinitePlace F → Matrix β (Ix R S) ℂ) :
    ∃ U : (InfinitePlace F × Ln P Q R S → ℂ) → Matrix α β (AE F E), (∀ z, At (evI F) (U z)) ∧
      (∀ z w, (U z).map (piInf (τ w)) = A w * untw z w * (C w)ᵀ) ∧
      ∀ u z, At (evI F) u → (∀ w, u.map (piInf (τ w)) = A w * untw z w * (C w)ᵀ) → U z = u := by
  obtain ⟨s, -, hs⟩ := exists_section h τ
  let U : (InfinitePlace F × Ln P Q R S → ℂ) → Matrix α β (AE F E) := fun z =>
    Matrix.of fun i j => s fun w => (A w * untw z w * (C w)ᵀ) i j
  have h1 : ∀ z, At (evI F) (U z) := fun z a ha => by
    ext i j
    exact (hs _).1 a ha
  have h2 : ∀ z w, (U z).map (piInf (τ w)) = A w * untw z w * (C w)ᵀ := fun z w => by
    ext i j
    exact (hs _).2 w
  refine ⟨U, h1, h2, fun u z hu hc => ?_⟩
  ext i j
  refine sub_eq_zero.1 (eq_zero_of_piInf h τ _ (fun a ha => ?_) fun w => ?_)
  · rw [smul_sub, sub_eq_zero]
    exact (congrFun (congrFun (h1 z a ha) i) j).trans (congrFun (congrFun (hu a ha) i) j).symm
  · rw [map_sub, sub_eq_zero]
    exact congrFun (congrFun ((h2 z w).trans (hc w).symm) i) j
end PositivityTheory.RL.Fock
