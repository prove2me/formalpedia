-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_slice_int_cont__12b0e883261d
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:08:52.086228+00:00
-- url     : https://prove2.me/submissions/d4572dc5-2405-4994-b3d8-94a47fce1530

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Theorems.hex_0d.hex_83.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_dom
import Theorems.hex_b8.hex_25.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_psiStar_cont
import Theorems.hex_a2.hex_89.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_gaXi_cont__52c16cb7a92b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
theorem solution (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (hd : ∀ i, d i ≠ 0)
    (H : B.Mat k (p + ρ) → (Wq →L[ℂ] Wp)) (hHc : ContinuousOn H {x | x ∈ B.GV k (p + ρ) ∧ U.DjU k p ρ x ≠ 0})
    (z0 z0' : Fin (2 * (p + ρ) + k + 1) → ℂ) (Z : G.Mat 0) (γ : B.Mat k ρ) (hγ : γ ∈ B.GV k ρ) :
    Continuous (fun ξ : U.Xi k p 0 ρ σ => U.psiStar k ρ σ z0 z0' ξ • H (U.gaXi k ρ σ d ξ Z γ)) := by
  have h2 : Continuous (fun ξ : U.Xi k p 0 ρ σ => H (U.gaXi k ρ σ d ξ Z γ)) :=
    ContinuousOn.comp_continuous hHc (gaXi_contξ σ d Z γ) (fun ξ => gaXi_dom σ d hd ξ Z hγ)
  exact (psiStar_cont σ z0 z0').smul h2
