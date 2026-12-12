-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfVB.GenInv.lift_restr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:21:43.122523+00:00
-- url     : https://prove2.me/submissions/d6d2d35d-6401-4449-b098-4882022deba2

import Mathlib
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_2f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftReductionZeroOfMaximalStatement
import Definitions.hex_e2.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralizedInverseOfLiftLocal
import Theorems.hex_59.hex_f8.Thm_GlobalTheory_CompanionTheory_PerfVB_GenInv_proj_ker
import Theorems.hex_ba.hex_96.Thm_GlobalTheory_CompanionTheory_PerfVB_GenInv_apply_mem_smul_top
import Theorems.hex_d2.hex_8c.Thm_GlobalTheory_CompanionTheory_PerfVB_GenInv_restr_proj
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfVB GlobalTheory.CompanionTheory.PerfVB.GenInv
variable {A : Type} [CommRing A] {M M' : Type} [AddCommGroup M] [Module A M]
  [AddCommGroup M'] [Module A M']
namespace GlobalTheory.CompanionTheory.PerfVB.GenInv
theorem _root_.solution [IsLocalRing A] (b : M →ₗ[A] M') (σ : M' →ₗ[A] A) (x₀ : M)
    (h : σ (b x₀) = 1) (hb : Lift b) : Lift (restr b σ) := by
  intro J t hJ ht z hz
  obtain ⟨x, hx, hxz⟩ := hb J t hJ ht z (apply_mem_smul_top (LinearMap.ker σ).subtype _ hz)
  refine ⟨proj (σ ∘ₗ b) x₀ h x, ?_, ?_⟩
  · rw [restr_proj]
    exact apply_mem_smul_top (proj σ (b x₀) h) _ hx
  · have e : proj (σ ∘ₗ b) x₀ h x - z = proj (σ ∘ₗ b) x₀ h (x - z) := by
      rw [map_sub, proj_ker]
    rw [e]
    exact apply_mem_smul_top _ _ hxz
end GlobalTheory.CompanionTheory.PerfVB.GenInv
