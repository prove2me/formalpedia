-- Prove2me | solution 1 for GlobalTheory.T.witt_extension_artinian_ring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:57:50.057154+00:00
-- url     : https://prove2.me/submissions/0f57da8d-0b7b-438e-992c-4c03db3f678c

import Mathlib
import Definitions.hex_99.hex_79.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRing
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Theorems.hex_55.hex_fc.Thm_GlobalTheory_CompanionTheory_SW_WittTuples_exists_actW_eq_of_gramR_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (R : Type) [CommRing R] [Algebra F R] [IsArtinianRing R] [IsReduced R] (n : ℕ) (X Y : Fin n → Fin M → R ⊗[F] E), gramR R σ J X = gramR R σ J Y → IsUnit (gramR R σ J X).det → ∃ h : HA R σ J, actW R σ J h X = Y := by
  first | exact @GlobalTheory.CompanionTheory.SW.WittTuples.exists_actW_eq_of_gramR_eq | exact GlobalTheory.CompanionTheory.SW.WittTuples.exists_actW_eq_of_gramR_eq | (intros; apply GlobalTheory.CompanionTheory.SW.WittTuples.exists_actW_eq_of_gramR_eq <;> assumption)
end _root_.GlobalTheory.T
