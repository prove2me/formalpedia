-- Prove2me | solution 1 for GlobalTheory.HatNF.PtBBasic.ptB_of_mulAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:00:50.506626+00:00
-- url     : https://prove2.me/submissions/f97933b0-0fda-419c-90fa-ddf8cf7797e0

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_bf.hex_1f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftOfFunctions
import Definitions.hex_c9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PointwiseBoundedRadialOpsClosureAndFunctions
import Theorems.hex_c3.hex_7e.Thm_GlobalTheory_HatNF_PtBBasic_nv_of_mulAt
import Theorems.hex_6d.hex_82.Thm_GlobalTheory_HatNF_PtBBasic_nv_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.PtBBasic
open Formalism.FourierDecayAlt.P.TLB
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace GlobalTheory.HatNF.PtBBasic
theorem _root_.solution {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq} (b : RA P Bs) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x ∈ Q.DomR P.k P.r Bs.z Bs.z', ∃ s : ℂ, MulAt x b.1 s ∧ ‖s‖ ≤ C) : PtB P Bs b := by
  refine ⟨C, hC, fun Φ x hx => ?_⟩
  obtain ⟨s, hs, hle⟩ := h x hx
  rw [nv_of_mulAt hs]
  exact mul_le_mul_of_nonneg_right hle (nv_nonneg Φ x)
end GlobalTheory.HatNF.PtBBasic
