-- Prove2me | solution 1 for GlobalTheory.T.finiteCovolume_common_adelicFixatorOfColumns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T12:48:38.948204+00:00
-- url     : https://prove2.me/submissions/7c53cf50-156b-4626-9e80-df0827896657

import Mathlib
import Definitions.hex_cf.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumns
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_d4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCovolumeCommonAdelicFixatorOfColumnsStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_b5.hex_6e.Thm_GlobalTheory_SphEis_finCovol_fixG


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (j m : ℕ) (C D : Matrix (Fin n) (Fin j) E) (Z : Matrix (Fin n) (Fin m) E) (J₀ : Matrix (Fin m) (Fin m) E), Fr σ J C D Z J₀ → ∀ (π : Measure (fixG σ J C ⊓ fixG σ J D : Subgroup (GAd σ J))) (DM : Set (fixG σ J C ⊓ fixG σ J D : Subgroup (GAd σ J))), π.IsHaarMeasure → IsFundamentalDomain ((ratPts σ J).subgroupOf (fixG σ J C ⊓ fixG σ J D : Subgroup (GAd σ J))) DM π → π DM ≠ ⊤ := by
  first | exact @GlobalTheory.SphEis.finCovol_fixG | exact GlobalTheory.SphEis.finCovol_fixG | (intros; apply GlobalTheory.SphEis.finCovol_fixG <;> assumption)
end _root_.GlobalTheory.T
