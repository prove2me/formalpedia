-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.ProdSum.integral_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:38:05.188525+00:00
-- url     : https://prove2.me/submissions/bd2661c2-d716-4fb5-845d-266b61137561

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_1b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitMeasureFiniteCompactSupport
import Definitions.hex_2d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIntegralUnitShift
import Theorems.hex_b0.hex_2e.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_tu_of_mem
import Theorems.hex_40.hex_d3.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_tu_of_notMem
import Theorems.hex_2a.hex_bc.Thm_GlobalTheory_CompanionTheory_FexTheta_ProdSum_mulSupport_subset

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
theorem _root_.solution {Sv B : Finset Pl} {f : ∀ v : Pl, (Qv v)ˣ → ℂ} (hSB : Sv ⊆ B)
    (hB : ∀ v ∉ B, v ∉ Sv ∧ f v 1 = 1) (m : Pl →₀ ℤ) (hm : ∀ v ∉ B, m v = 0) :
    ∫ u, ∏ᶠ v, f v (tu Sv m u v) ∂muU Sv = ∏ v ∈ B, gL Sv f v (m v) := by
  classical
  have e : ∀ u : ∀ v : Sv, (Qv v.1)ˣ, ∏ᶠ v, f v (tu Sv m u v) =
      (∏ v ∈ B \ Sv, f v (unifUnit (Qv v) ^ (m v))) *
        ∏ v : Sv, f v.1 (unifUnit (Qv v.1) ^ (m v.1) * u v) := by
    intro u
    rw [finprod_eq_prod_of_mulSupport_subset _ (mulSupport_subset hB m u subset_rfl hm),
      ← Finset.prod_sdiff hSB]
    congr 1
    · exact Finset.prod_congr rfl fun v hv => by rw [tu_of_notMem m u (Finset.mem_sdiff.mp hv).2]
    · rw [← Finset.prod_coe_sort Sv]
      exact Finset.prod_congr rfl fun v _ => by rw [tu_of_mem m u v.2]
  simp_rw [e]
  rw [integral_const_mul]
  unfold muU
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun v : Sv => fun x : (Qv v.1)ˣ => f v.1 (unifUnit (Qv v.1) ^ (m v.1) * x)),
    ← Finset.prod_sdiff hSB]
  congr 1
  · exact Finset.prod_congr rfl fun v hv => by
      rw [gL, if_neg (Finset.mem_sdiff.mp hv).2]
  · rw [← Finset.prod_coe_sort Sv]
    exact Finset.prod_congr rfl fun v _ => by rw [gL, if_pos v.2]
end GlobalTheory.CompanionTheory.FexTheta.ProdSum
