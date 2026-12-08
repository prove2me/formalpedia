-- Prove2me | solution 1 for GlobalTheory.T.exists_isCompact_of_unipotentCoordinates_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:08:39.119757+00:00
-- url     : https://prove2.me/submissions/43bfa601-7d90-4892-a2c1-a38f9370c766

import Mathlib
import Definitions.hex_7d.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactOfUnipotentCoordinatesMem
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_41.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactOfUnipotentCoordinatesMemStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_db.hex_67.Thm_GlobalTheory_SphEis_exists_isCompact_of_crd_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (j m : ℕ) (C D : Matrix (Fin n) (Fin j) E) (Z : Matrix (Fin n) (Fin m) E) (J₀ : Matrix (Fin m) (Fin m) E), Fr σ J C D Z J₀ → ∀ Ω : Set (AF F ⊗[F] E), IsCompact Ω → ∃ V : Set (GAd σ J), IsCompact V ∧ ∀ (u : GAd σ J) (b : Matrix (Fin j) (Fin m) (AF F ⊗[F] E)) (c : Matrix (Fin j) (Fin j) (AF F ⊗[F] E)), Crd σ J C D Z J₀ u b c → (∀ i k, b i k ∈ Ω) → (∀ i k, c i k ∈ Ω) → u ∈ V := by
  first | exact @GlobalTheory.SphEis.exists_isCompact_of_crd_mem | exact GlobalTheory.SphEis.exists_isCompact_of_crd_mem | (intros; apply GlobalTheory.SphEis.exists_isCompact_of_crd_mem <;> assumption)
end _root_.GlobalTheory.T
