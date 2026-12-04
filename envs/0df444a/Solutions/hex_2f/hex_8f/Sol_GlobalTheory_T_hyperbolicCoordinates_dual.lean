-- Prove2me | solution 1 for GlobalTheory.T.hyperbolicCoordinates_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:58:31.899296+00:00
-- url     : https://prove2.me/submissions/d61e00e6-a69a-46e2-a3be-feefdd0d0e70

import Mathlib
import Definitions.hex_d2.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesDual
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_e3.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperbolicCoordinatesDualStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_5f.hex_bd.Thm_P2M_GlobalTheory_KerStd_HypCoord_fOf_fOf__dual_614e6e044903


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime] (σ : MaximalUnramifiedExtension p →+* MaximalUnramifiedExtension p) (om oms : Fin (nP D p / 2) → MaximalUnramifiedExtension p) (R : Finset (OrbitPlaces.Pl D)) (N N' r : ℕ) (g h : OrbitPlaces.Pl D → Fin N → Fin N' → Fin r → MaximalUnramifiedExtension p), OrbitPlaces.OrbOK D p → OrbitPlaces.IsReps D p R → TrDual (nP D p) σ om oms → (∀ z a b i, σ (g z a b i) = h (posPl D p z 1) a b i) → (∀ w z a b a₁ b₁, ∑ i, h w a b i * g z a₁ b₁ i = if w = z ∧ a = a₁ ∧ b = b₁ then 1 else 0) → ∀ e e', ∑ i, σ (fOf D p σ om R g e i) * fOf' D p σ oms R g e' i = if e = e' then 1 else 0 := by
  first | exact @GlobalTheory.KerStd.HypCoord.fOf_fOf'_dual | exact GlobalTheory.KerStd.HypCoord.fOf_fOf'_dual | (intros; apply GlobalTheory.KerStd.HypCoord.fOf_fOf'_dual <;> assumption)
end _root_.GlobalTheory.T
