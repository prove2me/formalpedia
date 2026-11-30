-- Prove2me | solution 1 for GlobalTheory.T.adapted_gram_det_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:59:51.306244+00:00
-- url     : https://prove2.me/submissions/60276dd8-22af-4a08-8c1e-5f3ca38dca4e

import Mathlib
import Definitions.hex_dd.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedGramDetPositive
import Mathlib
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsAdapted
import Definitions.hex_c9.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GramDetNeZeroOfIndep
import Definitions.hex_d2.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedGramDetPositiveStatement
import Theorems.hex_a4.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_gramDet_pos_of_adapted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E L Ψ : Type) [Field E] [NumberField E] [Field L] [NumberField L] (V : Type) [AddCommGroup V] [Module L V] [Module (𝓞 L) V] [IsScalarTower (𝓞 L) L V] (A : LinPt E L Ψ V) (s : Ψ ⊕ Ψ) (r k : ℕ) (v : Fin r → V) (q : Fin k → A.Λ), IsOFamily A.ρ A.I v → A.IsAdapted s v q → (∀ i, (q i : V) ∈ A.eig s) → ∀ e : L →+* ℂ, 0 < A.gramDet e q := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.gramDet_pos_of_adapted | exact GlobalTheory.CompanionTheory.Ar.Cusp.gramDet_pos_of_adapted | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.gramDet_pos_of_adapted <;> assumption)
end _root_.GlobalTheory.T
