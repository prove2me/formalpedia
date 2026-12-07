-- Prove2me | solution 2 for GlobalTheory.T.polynomial_lift_dual_operator_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:33.896135+00:00
-- url     : https://prove2.me/submissions/dbfd1ba1-03ac-471b-924d-acd25b89b3f0

import Mathlib
import Definitions.hex_61.hex_55.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombination
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_82.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolynomialLiftDualOperatorCombinationStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8f.hex_81.Thm_GlobalTheory_HatNF_MirrorLift_polyLift_rhv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (Bs : B.RealPlaceData P.k P.r Wp Wq) (X : Q.ActualOps P.k P.r Bs.z Bs.z' Bs.π Bs.π') (μ : Measure (Mt P.k P.r)) (L : LevelData (RA P Bs) P.r) (st : Start (RA P Bs)) (l0 : ℕ) (d : Q.NFData P (RA P Bs)), P5.IsData P Bs.z Bs.z' Bs.π Bs.π' X μ L st l0 → IsNF X d → ∀ y : ℝ, PolyLift P Bs (2 * P.r + P.k + 1) (8 * (P.r + 1) * (2 * P.r + P.k + 1)) (rhv d y) := by
  first | exact @GlobalTheory.HatNF.MirrorLift.polyLift_rhv | exact GlobalTheory.HatNF.MirrorLift.polyLift_rhv | (intros; apply GlobalTheory.HatNF.MirrorLift.polyLift_rhv <;> assumption)
end _root_.GlobalTheory.T
