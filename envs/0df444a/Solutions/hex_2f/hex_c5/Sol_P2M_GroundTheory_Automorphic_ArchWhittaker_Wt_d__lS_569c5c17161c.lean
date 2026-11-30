-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lS_569c5c17161c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:20:15.670948+00:00
-- url     : https://prove2.me/submissions/8450a9db-5057-4a02-bb4a-b017452f1568

import Mathlib
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_3d.hex_68.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_WronskianEqZeroOfModerate
import Definitions.hex_aa.hex_46.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_HasDerivAtCompLog
import Theorems.hex_ef.hex_d3.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_isSm_d__322bde858a82
import Theorems.hex_50.hex_61.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_smul
import Theorems.hex_90.hex_69.Thm_GroundTheory_Automorphic_ArchWhittaker_Wt_sub
import Theorems.hex_a8.hex_ca.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_Wt_d__lE_7dcc62e10634
import Theorems.hex_a1.hex_6d.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__lW_of_mem_38d76d499ba4
import Theorems.hex_1e.hex_0a.Thm_P2M_GroundTheory_Automorphic_ArchWhittaker_d__lS_3dec2e92649f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace Complex MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Real InnerProductSpace ContDiff
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {σ : UnitaryRep FiltrationCocycleLiftCriterion H} {l : hGL2.smoothVectors (πσ σ) →ₗ[ℂ] ℂ}
variable (hl : hGL2.IsSmoothContinuous (πσ σ) l) {ψ : ℝ → ℂ} {β : ℂ} (hψ : HasDerivAt ψ β 0)
  (hW : ∀ (x : ℝ) (w : H), IsSm σ w → lT σ l (σ (nMat x) w) = ψ x * lT σ l w)
include hl hψ hW
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution {k : ℤ} {u : H} (hu : IsSm σ u) (hk : u ∈ weightSpace σ k) (t : ℝ) :
    Wt σ l (dπ σ lS u) t = (2 * β * Real.exp (2 * t) - (k : ℂ) * I) * Wt σ l u t := by
  rw [dπ_lS, ← Complex.coe_smul, Wt_sub ((hGL2.smoothVectors (πσ σ)).smul_mem _ (isSm_dπ σ hu lE))
    (isSm_dπ σ hu lW), Wt_smul (isSm_dπ σ hu lE), Wt_dπ_lE hl hψ hW hu, dπ_lW_of_mem hu hk,
    Wt_smul hu]
  push_cast
  ring
end GroundTheory.Automorphic.ArchWhittaker
