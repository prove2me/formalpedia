-- Prove2me | solution 1 for GlobalTheory.T.restrictedHeisenbergTheta_continuous_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:25.881641+00:00
-- url     : https://prove2.me/submissions/9979e5a5-8f85-4dd0-9b58-b84dc3b53368

import Mathlib
import Definitions.hex_d8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergThetaContinuousBounded
import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_ac.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedHeisenbergThetaContinuousBoundedStatement
import Theorems.hex_8d.hex_c1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ResCont_res_heisO_continuous_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C C' : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (μ : Measure (Mx D W.rank r)) (𝓨 : Set (Mx D W.rank r)), IsCovolOne (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.ratMx D W.rank r) μ 𝓨 → ∀ f, IsThetaFunO ψ V W f → Continuous (fun p : WO V' W × Mx D W.rank r => GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 (heisO ψ V W (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.isoPart V W C' p.2) f) p.1) ∧ ∃ M : ℝ, ∀ x u, ‖GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 (heisO ψ V W (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.isoPart V W C' u) f) x‖ ≤ M := by
  first | exact @GlobalTheory.IndefiniteRowSideFullHecke.ResCont.res_heisO_continuous_bounded | exact GlobalTheory.IndefiniteRowSideFullHecke.ResCont.res_heisO_continuous_bounded | (intros; apply GlobalTheory.IndefiniteRowSideFullHecke.ResCont.res_heisO_continuous_bounded <;> assumption)
end _root_.GlobalTheory.T
