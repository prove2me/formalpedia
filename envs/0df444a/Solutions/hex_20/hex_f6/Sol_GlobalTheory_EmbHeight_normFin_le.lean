-- Prove2me | solution 1 for GlobalTheory.EmbHeight.normFin_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:20:04.519976+00:00
-- url     : https://prove2.me/submissions/5e7a87a0-c318-4a22-a0b1-d102318dc17d

import Mathlib
import Definitions.hex_6d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VsizeNonneg
import Definitions.hex_02.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryAdelicHeightOrthogonalEmbeddingLePow
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_AdelicU_absFin_add_le
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_AdelicU_absFin_le_normFin
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_AdelicU_normFin_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
private lemma normFin_add_le_max (v : HeightOneSpectrum (𝓞 F)) {p q : Type} [Fintype p] [Fintype q]
    (a b : Matrix p q (Fv F v ⊗[F] E)) : normFin F v (a + b) ≤ max (normFin F v a) (normFin F v b) := by
  rw [normFin_le_iff]
  intro i j
  exact (absFin_add_le F v _ _).trans (max_le_max (absFin_le_normFin F v a i j) (absFin_le_normFin F v b i j))
end GlobalTheory.EmbHeight
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.EmbHeight
open scoped NNReal TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU Formalism.UG
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
variable (F : Type) [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
omit [DecidableEq m] [DecidableEq n]
namespace GlobalTheory.EmbHeight
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (J : Matrix n m (Fv F v ⊗[F] E))
    (P : Matrix m n (Fv F v ⊗[F] E)) (K : Matrix n n (Fv F v ⊗[F] E))
    (x : Matrix m m (Fv F v ⊗[F] E)) (h : ℝ≥0) (h1 : 1 ≤ h) (hx : normFin F v x ≤ h) :
    normFin F v (J * x * P + K) ≤ max 1 (max (normFin F v J * normFin F v P) (normFin F v K)) * h := by
  calc normFin F v (J * x * P + K) ≤ max (normFin F v (J * x * P)) (normFin F v K) :=
        normFin_add_le_max F v _ _
    _ ≤ max 1 (max (normFin F v J * normFin F v P) (normFin F v K)) * h := by
        refine max_le ?_ ?_
        · calc normFin F v (J * x * P) ≤ normFin F v J * normFin F v x * normFin F v P :=
                (normFin_mul_le F v _ _).trans (by gcongr; exact normFin_mul_le F v _ _)
            _ ≤ normFin F v J * h * normFin F v P := by gcongr
            _ = normFin F v J * normFin F v P * h := by ring
            _ ≤ _ := by
                gcongr
                exact (le_max_left _ _).trans (le_max_right _ _)
        · calc normFin F v K ≤ max 1 (max (normFin F v J * normFin F v P) (normFin F v K)) :=
                (le_max_right _ _).trans (le_max_right _ _)
            _ ≤ _ := le_mul_of_one_le_right (by positivity) h1
end GlobalTheory.EmbHeight
