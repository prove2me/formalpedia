-- Prove2me | solution 1 for GlobalTheory.T.block_gram_matrix_orthogonal_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:30:00.456635+00:00
-- url     : https://prove2.me/submissions/1baca04f-8f5a-4a35-a896-18d5b2e6a358

import Mathlib
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramMatrixOrthogonalSum
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_b4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGramMatrixOrthogonalSumStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_66.hex_f6.Thm_GlobalTheory_symp_plane_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) (ξ : S)
    {α : Type} [Fintype α] [DecidableEq α] {d₁ : ℕ} (JA : Matrix α α S) (J₁ : Matrix (Fin d₁) (Fin d₁) S)
    (G : Matrix (Fin (d₁ + 2)) (Fin (d₁ + 2)) S),
    (∀ a a', G (Fin.castAdd 2 a) (Fin.castAdd 2 a') = J₁ a a') → (∀ a t, G (Fin.castAdd 2 a) (Fin.natAdd d₁ t) = 0) →
    (∀ t a, G (Fin.natAdd d₁ t) (Fin.castAdd 2 a) = 0) → G (Fin.natAdd d₁ 0) (Fin.natAdd d₁ 0) = 0 →
    G (Fin.natAdd d₁ 1) (Fin.natAdd d₁ 1) = 0 → G (Fin.natAdd d₁ 0) (Fin.natAdd d₁ 1) = 1 →
    G (Fin.natAdd d₁ 1) (Fin.natAdd d₁ 0) = -1 → ∀ Y Y' : Matrix α (Fin (d₁ + 2)) S,
    symp c ξ JA G Y Y' = symp c ξ JA J₁ (Matrix.of fun i a => Y i (Fin.castAdd 2 a)) (Matrix.of fun i a => Y' i (Fin.castAdd 2 a)) +
      Algebra.trace R S (ξ * ∑ i, ∑ k, Y i (Fin.natAdd d₁ 0) * JA i k * c (Y' k (Fin.natAdd d₁ 1))) -
      Algebra.trace R S (ξ * ∑ i, ∑ k, Y i (Fin.natAdd d₁ 1) * JA i k * c (Y' k (Fin.natAdd d₁ 0))) := by
  first | exact @GlobalTheory.symp_plane_block | exact GlobalTheory.symp_plane_block | (intros; apply GlobalTheory.symp_plane_block <;> assumption)
end _root_.GlobalTheory.T
