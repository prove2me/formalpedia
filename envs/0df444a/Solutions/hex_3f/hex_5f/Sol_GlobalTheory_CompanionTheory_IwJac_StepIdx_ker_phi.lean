-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwJac.StepIdx.ker_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T02:12:36.332715+00:00
-- url     : https://prove2.me/submissions/302a4e5f-497a-4ac2-863f-249dfbdb113f

import Mathlib
import Definitions.hex_94.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagPairs
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureCballZpow
import Definitions.hex_48.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationRelIndexEqResidueCardPow
import Theorems.hex_e9.hex_93.Thm_GlobalTheory_CompanionTheory_IwJac_StepIdx_phi_eq_one_iff
import Theorems.hex_3d.hex_ad.Thm_GlobalTheory_CompanionTheory_IwJac_StepIdx_deep_succ
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_6a.hex_01.Thm_GlobalTheory_CompanionTheory_IwJac_mem_filt
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix ValuativeRel GlobalTheory.CompanionTheory.IwJac
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwJac GlobalTheory.CompanionTheory.IwJac.StepIdx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwJac.StepIdx
theorem _root_.solution {ϖ : kˣ} (h : ord k ϖ = 1) {x : Fin n → ℤ} (hx : StrictAnti x) (d : ℕ) :
    (phi h hx d).ker = (filt ϖ x (d + 1)).subgroupOf (filt ϖ x d) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hg
    have hi : phi h hx d g⁻¹ = 1 := by rw [map_inv, hg, inv_one]
    exact mem_filt.2 ⟨g.2.1, deep_succ h hx g hg, deep_succ h hx g⁻¹ hi⟩
  · intro hg
    refine (phi_eq_one_iff h hx d g).2 fun p => ?_
    exact (mem_filt.1 hg).2.1 _ _ (pair_lt p) (by have := pair_eq p; omega)
end GlobalTheory.CompanionTheory.IwJac.StepIdx
