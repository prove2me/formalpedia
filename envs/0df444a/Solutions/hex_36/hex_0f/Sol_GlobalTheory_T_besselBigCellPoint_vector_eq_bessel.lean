-- Prove2me | solution 1 for GlobalTheory.T.besselBigCellPoint_vector_eq_bessel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:07:50.799266+00:00
-- url     : https://prove2.me/submissions/002c8b30-1f57-42a1-bd22-17c0bae14077

import Mathlib
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselBigCellPointVectorEqBessel
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_74.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BesselBigCellPointVectorEqBesselStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_40.hex_b9.Thm_GlobalTheory_vec_bigPt_eq_bessel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (H : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (c : Fin (P.r + 1) → ℂ), (¬ ((∀ a, c a ≠ 0) ∧ TBB.TTp p < Complex.normSq (c (Fin.last P.r))) → p.V H (TBB.bigPt P.r c) = 0) ∧ (((∀ a, c a ≠ 0) ∧ TBB.TTp p < Complex.normSq (c (Fin.last P.r))) → 0 < TBB.Gp p (TBB.bigPt P.r c) ∧ ∀ γ ∈ B.GV P.k P.r, Zhat P.k P.r p.T.base.z p.T.base.z' γ = D.ptMatN (TBB.bigPt P.r c) (P.r + 1) → D.IsDFrame p.T.base p.ν' p.m₀ γ → γ ∈ B.GPos p.T.base ∧ p.V H (TBB.bigPt P.r c) = B.JF p.T.base H γ) := by
  first | exact @GlobalTheory.vec_bigPt_eq_bessel | exact GlobalTheory.vec_bigPt_eq_bessel | (intros; apply GlobalTheory.vec_bigPt_eq_bessel <;> assumption)
end _root_.GlobalTheory.T
