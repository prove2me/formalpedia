-- Prove2me | solution 1 for GlobalTheory.T.exists_homeomorph_columnFixator_coreUnitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T09:18:01.999347+00:00
-- url     : https://prove2.me/submissions/88bcb31c-d446-49d0-8786-3c88b4787746

import Mathlib
import Definitions.hex_1d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomeomorphColumnFixatorCoreUnitaryGroup
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_3f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomeomorphColumnFixatorCoreUnitaryGroupStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_66.hex_f0.Thm_GlobalTheory_SphEis_fixFrames_equiv_core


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (j m : ℕ) (C D : Matrix (Fin n) (Fin j) E) (Z : Matrix (Fin n) (Fin m) E) (J₀ : Matrix (Fin m) (Fin m) E), Fr σ J C D Z J₀ → ∃ e : GAd σ J₀ ≃ₜ* (fixG σ J C ⊓ fixG σ J D : Subgroup (GAd σ J)), ∀ g, g ∈ ratPts σ J₀ ↔ (e g : GAd σ J) ∈ ratPts σ J := by
  first | exact @GlobalTheory.SphEis.fixFrames_equiv_core | exact GlobalTheory.SphEis.fixFrames_equiv_core | (intros; apply GlobalTheory.SphEis.fixFrames_equiv_core <;> assumption)
end _root_.GlobalTheory.T
