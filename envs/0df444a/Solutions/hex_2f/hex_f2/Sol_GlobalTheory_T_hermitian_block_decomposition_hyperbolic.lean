-- Prove2me | solution 1 for GlobalTheory.T.hermitian_block_decomposition_hyperbolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:06:22.462566+00:00
-- url     : https://prove2.me/submissions/2ec9248c-c3e4-4ace-9a61-2133f6421272

import Mathlib
import Definitions.hex_1a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBlockDecompositionHyperbolic
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_cb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBlockDecompositionHyperbolicStatement
import Theorems.hex_2e.hex_a9.Thm_GlobalTheory_symp_split_hyperbolic_plane
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n₁ d : ℕ)
    (G : Matrix (Fin (n₁ + 2)) (Fin (n₁ + 2)) E) (J₁ : Matrix (Fin n₁) (Fin n₁) E) (K : Matrix (Fin d) (Fin d) E),
    (∀ i i', G (Fin.castAdd 2 i) (Fin.castAdd 2 i') = J₁ i i') → (∀ i t, G (Fin.castAdd 2 i) (Fin.natAdd n₁ t) = 0) →
    (∀ t i, G (Fin.natAdd n₁ t) (Fin.castAdd 2 i) = 0) → G (Fin.natAdd n₁ 0) (Fin.natAdd n₁ 0) = 0 →
    G (Fin.natAdd n₁ 1) (Fin.natAdd n₁ 1) = 0 → G (Fin.natAdd n₁ 0) (Fin.natAdd n₁ 1) = 1 →
    G (Fin.natAdd n₁ 1) (Fin.natAdd n₁ 0) = 1 →
    ∀ z z' : Matrix (Fin (n₁ + 2)) (Fin d) (AE F E),
      symp (R := AF F) (cA σ) (-1) (incM F G) (incM F K) z z' =
        symp (R := AF F) (cA σ) (-1) (incM F J₁) (incM F K) (Matrix.of fun i l => z (Fin.castAdd 2 i) l)
          (Matrix.of fun i l => z' (Fin.castAdd 2 i) l) +
        Algebra.trace (AF F) (AE F E) (-∑ j, ∑ l, z (Fin.natAdd n₁ 0) j * incM F K j l * cA σ (z' (Fin.natAdd n₁ 1) l)) +
        Algebra.trace (AF F) (AE F E) (-∑ j, ∑ l, z (Fin.natAdd n₁ 1) j * incM F K j l * cA σ (z' (Fin.natAdd n₁ 0) l)) := by
  first | exact @GlobalTheory.symp_split_hyperbolic_plane | exact GlobalTheory.symp_split_hyperbolic_plane | (intros; apply GlobalTheory.symp_split_hyperbolic_plane <;> assumption)
end _root_.GlobalTheory.T
