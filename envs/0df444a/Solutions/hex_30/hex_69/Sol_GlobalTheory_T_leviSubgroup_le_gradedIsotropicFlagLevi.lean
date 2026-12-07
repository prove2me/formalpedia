-- Prove2me | solution 1 for GlobalTheory.T.leviSubgroup_le_gradedIsotropicFlagLevi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:34:35.440673+00:00
-- url     : https://prove2.me/submissions/9e66d35c-7f4f-4a2d-9492-a69b75cd81c4

import Mathlib
import Definitions.hex_d6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSubgroupLeGradedIsotropicFlagLevi
import Mathlib
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_8b.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTSubmatrixMul
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSubgroupLeGradedIsotropicFlagLeviStatement
import Theorems.hex_2c.hex_d6.Thm_GlobalTheory_TieStd_levi_le_leviFlag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y → ∀ (S : Finset (Fin r)) (s : ℕ) (hs : s ≤ r), (∀ i : Fin r, i.val < s ↔ ∃ k ∈ S, i ≤ k) → ∀ d : Fin s → ℕ, (∀ i, d i = (S.filter (· < Fin.castLE hs i)).card) → GlobalTheory.StdPar.levi σ J X Y S ≤ GlobalTheory.UAut.leviFlag σ J (X.submatrix id (Fin.castLE hs)) (Y.submatrix id (Fin.castLE hs)) d := by
  first | exact @GlobalTheory.TieStd.levi_le_leviFlag | exact GlobalTheory.TieStd.levi_le_leviFlag | (intros; apply GlobalTheory.TieStd.levi_le_leviFlag <;> assumption)
end _root_.GlobalTheory.T
