-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.conj_mem_unipotentCompactG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:04.912338+00:00
-- url     : https://prove2.me/submissions/9c603acf-1bd5-48da-91d9-cf71ff4715c4

import Mathlib
import Definitions.hex_c5.hex_64.Def_GroundTheory_AutomorphicForms_GeometricLemmaCompact
import Definitions.hex_1c.hex_4e.Def_GroundTheory_AutomorphicForms_GeometricLemmaAverage
import Definitions.hex_c4.hex_92.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellGroups
import Theorems.hex_a2.hex_91.Thm_GroundTheory_Automorphic_Parabolic_conj_mem_unipotentRadical
import Theorems.hex_15.hex_13.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentCompactG
import Theorems.hex_ce.hex_25.Thm_GroundTheory_Automorphic_Parabolic_rankTorus_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {γ : Fin n → ℕ}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {k u : GL (Fin n) F} (hk : k ∈ levi F n γ)
    (hk' : k ∈ integralGL F n) {e : ℕ} (hu : u ∈ unipotentCompactG γ e) :
    k * u * k⁻¹ ∈ unipotentCompactG γ e := by
  obtain ⟨huN, hu'⟩ := mem_unipotentCompactG.1 hu
  refine mem_unipotentCompactG.2 ⟨conj_mem_unipotentRadical (levi_le_blockUpper hk) huN, ?_⟩
  have hc := rankTorus_commute (β := γ) e hk
  have hcomm : Commute (rankTorus F n γ e) k := hc
  have h2 : k⁻¹ * (rankTorus F n γ e)⁻¹ = (rankTorus F n γ e)⁻¹ * k⁻¹ := (hcomm.inv_inv).eq.symm
  have : rankTorus F n γ e * (k * u * k⁻¹) * (rankTorus F n γ e)⁻¹ =
      k * (rankTorus F n γ e * u * (rankTorus F n γ e)⁻¹) * k⁻¹ := by
    calc rankTorus F n γ e * (k * u * k⁻¹) * (rankTorus F n γ e)⁻¹
        = (rankTorus F n γ e * k) * u * (k⁻¹ * (rankTorus F n γ e)⁻¹) := by group
      _ = (k * rankTorus F n γ e) * u * ((rankTorus F n γ e)⁻¹ * k⁻¹) := by rw [hc, h2]
      _ = k * (rankTorus F n γ e * u * (rankTorus F n γ e)⁻¹) * k⁻¹ := by group
  rw [this]
  exact (integralGL F n).mul_mem ((integralGL F n).mul_mem hk' hu') ((integralGL F n).inv_mem hk')
end GroundTheory.Automorphic.Parabolic
