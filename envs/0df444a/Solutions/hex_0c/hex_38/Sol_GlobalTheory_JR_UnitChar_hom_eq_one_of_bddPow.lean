-- Prove2me | solution 1 for GlobalTheory.JR.UnitChar.hom_eq_one_of_bddPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:33:08.17895+00:00
-- url     : https://prove2.me/submissions/f4cdf42d-f640-492b-b7bf-e91c4623fe28

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjTransposeVecMulVecSelf
import Definitions.hex_81.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactIntMatrix
import Definitions.hex_69.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryGroupPositiveCharacterTrivialAndUnimodula
import Theorems.hex_e6.hex_a0.Thm_GlobalTheory_JR_UnitChar_exists_sign
import Theorems.hex_e9.hex_82.Thm_GlobalTheory_JR_UnitChar_exists_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.UnitChar
variable {r : ℕ} {E : Type} [NontriviallyNormedField E] [StarRing E]
namespace GlobalTheory.JR.UnitChar
theorem _root_.solution [IsUltrametricDist E] (hstar : ∀ y : E, ‖star y‖ = ‖y‖) (h2 : (2 : E) ≠ 0)
    {M : Type} [Monoid M] (φ : unitaryGroup (Fin r) E →* M) (hφ : ∀ g, BddPow g → φ g = 1)
    (g : unitaryGroup (Fin r) E) : φ g = 1 := by
  have key : ∀ m : ℕ, ∀ g : unitaryGroup (Fin r) E, StdFrom m g → φ g = 1 := by
    intro m
    induction m with
    | zero =>
      intro g hg
      have : g = 1 := by
        apply Subtype.ext
        ext j i
        have := congrFun (hg i (Nat.zero_le _)) j
        simpa [col, Matrix.one_apply, Pi.single_apply] using this
      rw [this, map_one]
    | succ m ih =>
      intro g hg
      by_cases hm : m < r
      · let k : Fin r := ⟨m, hm⟩
        have hg' : ∀ i : Fin r, k < i → col (g : Matrix (Fin r) (Fin r) E) i = Pi.single i 1 :=
          fun i hi => hg i (Fin.lt_def.1 hi)
        obtain ⟨D, hD, hDg, hDk⟩ := exists_sign hstar h2 g k hg'
        obtain ⟨R, hR, hRg⟩ := exists_refl hstar (D * g) k hDg hDk
        have h1 : φ (R * (D * g)) = 1 := ih _ fun i hi => hRg i (Fin.le_def.2 hi)
        rw [map_mul, map_mul, hφ R hR, hφ D hD, one_mul, one_mul] at h1
        exact h1
      · exact ih g fun i hi => absurd i.isLt (by omega)
  exact key r g fun i hi => absurd i.isLt (by omega)
end GlobalTheory.JR.UnitChar
