-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.BoundB.zval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:04:20.526063+00:00
-- url     : https://prove2.me/submissions/1f4ff33e-7c84-46ba-82ba-90c4888011c2

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfFixedMemSpanTranslates
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Mathlib
import Definitions.hex_3b.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EigenvectorLiftOfSurjectionStatement
import Definitions.hex_b5.hex_d0.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_BoundB
import Theorems.hex_60.hex_27.Thm_CompanionTheory_RgGu_NR_BoundB_leviProj_Zt
import Theorems.hex_b2.hex_9d.Thm_P2M_CompanionTheory_RgGu_NR_BoundB_conj_mem__c8dc61168c99
import Theorems.hex_d6.hex_36.Thm_CompanionTheory_RgGu_NR_BoundB_fixval
import Theorems.hex_67.hex_e3.Thm_CompanionTheory_RgGu_NR_BoundB_law
import Theorems.hex_be.hex_3d.Thm_CompanionTheory_RgGu_NR_BoundB_act
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_d5.hex_7c.Thm_GlobalTheory_LGrp_LeviDatum_IndSpace_law
import Theorems.hex_2f.hex_a3.Thm_GroundTheory_Automorphic_Parabolic_unipotentRadical_le_blockUpper
import Theorems.hex_09.hex_61.Thm_P2M_GroundTheory_Automorphic_Parabolic_congruenceSubgroup_iwahoriFactorization__1a3f2202716c
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil ValuativeRel Matrix
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.BoundB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.RgGu.NR.BoundB
theorem _root_.solution {d : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (Levi k fun _ : Fin 2 => Fin d) W) (t : kˣ) (c : ℂ) (htv : valuation k (t : k) ≤ 1)
    (hc : ∀ w, τ ![Matrix.GeneralLinearGroup.scalar (Fin d) t, 1] w = c • w) {m : ℕ} (hm : 1 ≤ m)
    (v : IndSp (blk2 d) τ) (hv : v ∈ fixed (parInd (blk2 d) τ) (GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k (d + d) m))
    (κ : GL (Fin (d + d)) k) (hκ : κ ∈ GroundTheory.Automorphic.GLnLocal.congruenceSubgroup k (d + d) m) :
    (parInd (blk2 d) τ (Zt d t) v).1.1 κ =
      ((deltaHalf k (fun _ : Fin 2 => Fin d) ![Matrix.GeneralLinearGroup.scalar (Fin d) t, 1] : ℂ) * c) • v.1.1 1 := by
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ :=
    GroundTheory.Automorphic.Parabolic.congruenceSubgroup_iwahoriFactorization' (blk (blk2 d)) hm κ hκ
  obtain ⟨hxK, hxN⟩ := Subgroup.mem_inf.1 hx
  obtain ⟨hyK, hyL⟩ := Subgroup.mem_inf.1 hy
  have hxyK := Subgroup.mul_mem _ hxK hyK
  have hxyP : x * y ∈ parab k (blk2 d) := by
    have h1 := GroundTheory.Automorphic.Parabolic.unipotentRadical_le_blockUpper hxN
    have h2 := GroundTheory.Automorphic.Parabolic.levi_le_blockUpper hyL
    exact (GroundTheory.Automorphic.Iwasawa.blockUpper k (d + d) (blk (blk2 d))).mul_mem h1 h2
  have hzc := conj_mem' d t htv hz
  have e1 : x * y * z * Zt d t = (x * y) * Zt d t * ((Zt d t)⁻¹ * z * Zt d t) := by group
  rw [act, e1, fixval τ _ v hv _ _ hzc]
  have e2 : (x * y) * Zt d t = ((⟨x * y, hxyP⟩ : parab k (blk2 d)) : GL (Fin (d + d)) k) * Zt d t := rfl
  rw [e2, law]
  have e3 : v.1.1 (Zt d t) = ((deltaHalf k (fun _ : Fin 2 => Fin d)
      ![Matrix.GeneralLinearGroup.scalar (Fin d) t, 1] : ℂ) * c) • v.1.1 1 := by
    have := law τ ⟨Zt d t, Zt_mem d t⟩ 1 v
    rw [mul_one] at this
    rw [this, leviProj_Zt, hc, smul_smul]
  rw [e3, map_smul, smul_comm, ← law, mul_one]
  have e4 : v.1.1 (x * y) = v.1.1 1 := by
    have := fixval τ _ v hv 1 (x * y) hxyK
    rwa [one_mul] at this
  rw [e4]
end CompanionTheory.RgGu.NR.BoundB
