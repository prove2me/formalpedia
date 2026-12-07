-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.ProdSum.mulSupport_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:21.547663+00:00
-- url     : https://prove2.me/submissions/1248da16-f183-466c-83b9-4bf487defecf

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
import Theorems.hex_40.hex_d3.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_tu_of_notMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.ProdSum
open GlobalTheory.CompanionTheory.ThetaUnits
namespace GlobalTheory.CompanionTheory.FexTheta.ProdSum
theorem _root_.solution {Sv B : Finset Pl} {f : ∀ v : Pl, (Qv v)ˣ → ℂ}
    (hB : ∀ v ∉ B, v ∉ Sv ∧ f v 1 = 1) (m : Pl →₀ ℤ) (u : ∀ v : Sv, (Qv v.1)ˣ) {s : Finset Pl}
    (hs : B ⊆ s) (hm : ∀ v ∉ s, m v = 0) :
    Function.mulSupport (fun v => f v (tu Sv m u v)) ⊆ s := by
  intro v hv
  by_contra h
  have hvB : v ∉ B := fun hb => h (hs hb)
  refine hv ?_
  show f v (tu Sv m u v) = 1
  rw [tu_of_notMem m u (hB v hvB).1, hm v h, zpow_zero]
  exact (hB v hvB).2
end GlobalTheory.CompanionTheory.FexTheta.ProdSum
