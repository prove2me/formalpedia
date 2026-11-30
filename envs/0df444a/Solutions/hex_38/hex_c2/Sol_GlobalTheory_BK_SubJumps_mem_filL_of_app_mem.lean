-- Prove2me | solution 1 for GlobalTheory.BK.SubJumps.mem_filL_of_app_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:59:58.434779+00:00
-- url     : https://prove2.me/submissions/3bbcf335-91d9-4f17-b048-ad16971c41e2

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_f8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerEAddSmulMemEisensteinShiftGraded
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemAnalyticFiltrationIffLatticeFiltrationAdd
import Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemLOfEPowSmulMem
import Definitions.hex_76.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinJumpsSubsetOfSplitMono
import Theorems.hex_1d.hex_4c.Thm_GlobalTheory_BK_SubJumps_smul_mem_of_invL
import Theorems.hex_9a.hex_5c.Thm_GlobalTheory_BK_SubJumps_shiftE_le
import Theorems.hex_48.hex_c0.Thm_GlobalTheory_BK_SubJumps_shiftE_zero
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_BK_SubJumps_cst_ne_zero
import Theorems.hex_da.hex_ea.Thm_GlobalTheory_BK_SubJumps_app_proj
import Theorems.hex_ac.hex_c8.Thm_GlobalTheory_BK_SubJumps_proj_mem_shiftE_Lan
import Theorems.hex_48.hex_fb.Thm_GlobalTheory_BK_SubJumps_proj_sub_mem
import Theorems.hex_52.hex_54.Thm_GlobalTheory_BK_SubJumps_proj_mem_shiftE_Man
import Theorems.hex_79.hex_31.Thm_GlobalTheory_BK_SubJumps_mem_of_app_mem
import Theorems.hex_e5.hex_b6.Thm_GlobalTheory_BK_SubJumps_mem_shiftE_Man_of_Lan
import Theorems.hex_7d.hex_56.Thm_GlobalTheory_BK_SubJumps_mem_shiftE_one_of_mem
import Theorems.hex_e2.hex_9e.Thm_GlobalTheory_BK_SubJumps_filL_le_ext
import Theorems.hex_41.hex_32.Thm_GlobalTheory_BK_FilAn_exists_mem_filL_of_mem_inf
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_41.hex_57.Thm_GlobalTheory_BK_PhiMod_Mext_mono
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_48.hex_38.Thm_GlobalTheory_BK_mem_shiftE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.SubJumps
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a]
  [TameDescentExponentData K l e a] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {η H : ℕ}
namespace GlobalTheory.BK.SubJumps
theorem _root_.solution (D₀ : BKDat O K l e a ι η H) (D₁ : BKDat O K l e a κ η H)
    (F : Hom D₀.toPhiMod D₁.toPhiMod) (n : ℕ)
    (hΛ : ∀ τ : ZMod a, ∃ Λ : Matrix ι κ K⟦X⟧, (∀ i k, Λ i k ∈ A O K) ∧
      Λ * F.mat τ = (l : K) ^ n • (1 : Matrix ι ι K⟦X⟧))
    (k : ℤ) {x : Vec K a ι} (hx : x ∈ D₀.ext (invL l (A O K))) (hF : F.app x ∈ D₁.filL k) :
    x ∈ D₀.filL k := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hF
  obtain ⟨-, hyM⟩ := Submodule.mem_inf.1 hy
  have hxL : x ∈ D₀.ext (Rpi O K l e) := D₀.ext_mono (invL_A_le_Rpi l e) hx
  have hyM' : y ∈ shiftE l e k (D₁.Mext (Rpi O K l e)) :=
    mem_shiftE.2 (D₁.Mext_mono (invL_A_le_Rpi l e) (mem_shiftE.1 hyM))
  have hz' : z ∈ shiftE l e 1 (D₁.ext (Rpi O K l e)) :=
    mem_shiftE.2 (D₁.ext_mono (invL_A_le_Rpi l e) (mem_shiftE.1 hz))
  set N : ℕ := (k + η).toNat
  have h1 := proj_mem_shiftE_Man D₁ N k hyM'
  have h3 := mem_shiftE_Man_of_Lan D₁ (k := k) (by omega) (proj_mem_shiftE_Lan D₁ N hz')
  have hw : F.app (proj D₀.toPhiMod N x) ∈ shiftE l e k (D₁.Mext (Rpi O K l e)) := by
    rw [app_proj, ← hyz, map_add]
    exact add_mem h1 h3
  have hw' := mem_of_app_mem F n hΛ k hw
  have hs := proj_sub_mem D₀ N hxL
  have hwL : proj D₀.toPhiMod N x ∈ D₀.ext (Rpi O K l e) := by
    have h4 := shiftE_le (invL_A_le_Rpi l e) (D₀.ext (Rpi O K l e)) (show (0 : ℤ) ≤ 1 by omega) hs
    rw [shiftE_zero] at h4
    simpa using add_mem h4 (smul_mem_of_invL (invL_A_le_Rpi l e) _ (cst (K := K) l e N) hxL)
  obtain ⟨y', hy', hwy'⟩ :=
    FilAn.exists_mem_filL_of_mem_inf D₀.toPhiMod k (Submodule.mem_inf.2 ⟨hwL, hw'⟩)
  have hv : cst (K := K) l e N • x - y' ∈ shiftE l e 1 (D₀.ext (Rpi O K l e)) := by
    have := sub_mem hwy' hs
    convert this using 1
    abel
  have hvL : cst (K := K) l e N • x - y' ∈ D₀.ext (invL l (A O K)) :=
    sub_mem (smul_mem_of_invL le_rfl _ _ hx) (filL_le_ext _ _ hy')
  have hv' := mem_shiftE_one_of_mem D₀ hvL hv
  have hc : cst (K := K) l e N • x ∈ D₀.filL k := by
    have := add_mem hy' (Submodule.mem_sup_right hv' : _ ∈ D₀.filL k)
    simpa using this
  have := smul_mem_of_invL le_rfl _ (cst (K := K) l e N)⁻¹ hc
  rwa [smul_smul, inv_mul_cancel₀ (cst_ne_zero N), one_smul] at this
end GlobalTheory.BK.SubJumps
