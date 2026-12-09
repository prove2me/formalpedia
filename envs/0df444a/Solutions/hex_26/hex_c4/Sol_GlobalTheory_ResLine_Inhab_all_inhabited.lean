-- Prove2me | solution 1 for GlobalTheory.ResLine.Inhab.all_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:42:41.516551+00:00
-- url     : https://prove2.me/submissions/096ca76c-d4b2-498c-99ec-fc5f6133bddd

import Mathlib
import Definitions.hex_f8.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinIsotropicLine_53d38f19ac675ff1
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_49.hex_ce.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InfiniteOfConcl_17e4a411c4f12ceb
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSplitTorusSection
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementUnique
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMul
import Definitions.hex_89.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolic
import Definitions.hex_9b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToIdeleESymm
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Theorems.hex_9d.hex_51.Thm_GlobalTheory_ResLine_Inhab_data_inhabited
import Theorems.hex_3d.hex_f0.Thm_GlobalTheory_ResLine_Inhab_exists_isReps
import Theorems.hex_10.hex_7a.Thm_GlobalTheory_ResLine_Inhab_exists_isFlow
import Theorems.hex_cf.hex_79.Thm_GlobalTheory_ResLine_Inhab_ht_flow
import Theorems.hex_04.hex_21.Thm_GlobalTheory_ResLine_Inhab_isHt_of_data
import Theorems.hex_1d.hex_c9.Thm_GlobalTheory_EisLineModel_data_inhabited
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
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.ResLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.ResLine.Inhab
open GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (conjUnit)
variable {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin (r + 1)) E}
namespace GlobalTheory.ResLine.Inhab
theorem _root_.solution : ∃ (F E : Type) (_ : Field F) (_ : NumberField F) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (σ : E →ₐ[F] E) (J : Matrix (Fin 2) (Fin 2) E) (X Y : Matrix (Fin 2) (Fin (0 + 1)) E) (L : Submodule (𝓞 E) (Fin 2 → E))
    (a : GL (Fin 2) (AF F ⊗[F] E)) (h : GAd σ J → ℝ) (c : ℝ → GAd σ J) (T : Set (ratPts σ J)),
    Data σ J X Y L a h ∧ IsFlow σ J X Y c ∧ IsReps σ J (ResLine.col X) T ∧ IsHt (levelAll σ J L a) h ∧
      ∀ t, h (c t) = Real.exp t := by
  obtain ⟨F, E, _, _, _, _, _, σ, J, X, Y, L, a, h, H⟩ := data_inhabited
  obtain ⟨c, hc⟩ := exists_isFlow H.cm H.herm H.witt
  obtain ⟨T, hT⟩ := exists_isReps (σ := σ) (J := J) (ResLine.col X)
  exact ⟨F, E, _, _, _, _, _, σ, J, X, Y, L, a, h, c, T, H, hc, hT, isHt_of_data H, ht_flow H hc⟩
end GlobalTheory.ResLine.Inhab
