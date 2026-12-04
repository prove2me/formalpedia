-- Prove2me | solution 1 for GlobalTheory.T.witt_extension_rational_to_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:04:38.403305+00:00
-- url     : https://prove2.me/submissions/8ab8f9a0-0eb1-4d1b-9215-3cb0ea7e33d0

import Mathlib
import Definitions.hex_9b.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionRationalToAdelic
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_a2.hex_45.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionRationalToAdelicStatement
import Theorems.hex_42.hex_78.Thm_GlobalTheory_CompanionTheory_SW_TransA_trans_adelic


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (n : ℕ) (X : Fin n → Fin M → E) (Y : Fin n → Fin M → AF F ⊗[F] E), (gramE σ J X).det ≠ 0 → gramR (AF F) σ J Y = (gramE σ J X).map (inclR (AF F)) → ∃ h : HA (AF F) σ J, actW (AF F) σ J h (ratTup (AF F) X) = Y := by
  first | exact @GlobalTheory.CompanionTheory.SW.TransA.trans_adelic | exact GlobalTheory.CompanionTheory.SW.TransA.trans_adelic | (intros; apply GlobalTheory.CompanionTheory.SW.TransA.trans_adelic <;> assumption)
end _root_.GlobalTheory.T
