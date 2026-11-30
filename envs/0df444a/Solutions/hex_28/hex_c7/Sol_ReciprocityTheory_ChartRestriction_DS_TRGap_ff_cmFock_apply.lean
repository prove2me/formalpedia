-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.ff_cmFock_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:49:51.847345+00:00
-- url     : https://prove2.me/submissions/ce2ade0e-7c71-482a-9440-bc1d6e05b7c4

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle
import Theorems.hex_df.hex_4f.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_adPhys_apply_single
import Theorems.hex_4a.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cmFock_eq_cmV
import Theorems.hex_20.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_cmV_eq_sum
import Theorems.hex_8f.hex_b4.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_ff_cmV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {k : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Kset ε) (i a : Fin n) (f : Fock n) :
    ff ε k (cmFock i a f) = ∑ x, star (adMat ε k x (i, a)) • cmFock x.1 x.2 (ff ε k f) := by
  have h := LinearMap.congr_fun (ff_cmV hk (Pi.single (i, a) 1)) f
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply] at h
  rw [cmFock_eq_cmV i a, h, cmV_eq_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [LinearMap.smul_apply, adPhys_apply_single]
end ReciprocityTheory.ChartRestriction.DS.TRGap
