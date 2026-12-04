-- Prove2me | solution 1 for DiscreteGroups.sglob.DzLc.sum_unip_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:11:50.777964+00:00
-- url     : https://prove2.me/submissions/208c5a15-4fb7-4c56-8567-c89cd51f7e77

import Mathlib
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_5d.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_DzLcFin
import Theorems.hex_07.hex_62.Thm_DiscreteGroups_sglob_DzLc_sum_rho_eq_zero
import Theorems.hex_33.hex_49.Thm_DiscreteGroups_sglob_DzLc_res_eq
import Theorems.hex_e3.hex_ec.Thm_GlobalTheory_GLp_ParLabel_res_eq
import Theorems.hex_91.hex_97.Thm_GlobalTheory_GLq_Opp_res_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzLc
variable {g : ℕ} [Fact g.Prime]
namespace DiscreteGroups.sglob.DzLc
theorem _root_.solution {n a : ℕ} (τ : FDRep ℂ (Gn g n)) (hτ : IsCusp τ.character) (h0 : 0 < a) (ha : a < n) :
    ∑ u : GlobalTheory.FiniteGL.unipRadical (ZMod g) (GlobalTheory.FiniteGL.twoBlocks n a), τ.ρ (u : Gn g n) = 0 := by
  refine sum_rho_eq_zero τ _ ?_
  have hres := hτ.2.2 a h0 ha
  rw [res_eq ha] at hres
  refine (mul_eq_zero.1 hres).resolve_left ?_
  have : (g : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : g.Prime).ne_zero
  exact inv_ne_zero (pow_ne_zero _ this)
end DiscreteGroups.sglob.DzLc
