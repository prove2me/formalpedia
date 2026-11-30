-- Prove2me | solution 1 for GlobalTheory.T.adelic_haar_invariant_unitary_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:26.306496+00:00
-- url     : https://prove2.me/submissions/b6bd6893-0208-4038-b731-997e41ca2ec6

import Mathlib
import Definitions.hex_21.hex_58.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarInvariantUnitaryAction
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_c8.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarInvariantUnitaryActionStatement
import Theorems.hex_94.hex_67.Thm_GlobalTheory_CompanionTheory_SW_HaarInv_actW_map_eq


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (μ : Measure (Fin 1 → Fin M → AF F ⊗[F] E)), μ.IsAddHaarMeasure → ∀ h : HA (AF F) σ J, μ.map (actW (AF F) σ J h) = μ := by
  first | exact @GlobalTheory.CompanionTheory.SW.HaarInv.actW_map_eq | exact GlobalTheory.CompanionTheory.SW.HaarInv.actW_map_eq | (intros; apply GlobalTheory.CompanionTheory.SW.HaarInv.actW_map_eq <;> assumption)
end _root_.GlobalTheory.T
