-- Prove2me | solution 1 for Formalism.L2.AlgTh.scalar_constant_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T14:53:36.40859+00:00
-- url     : https://prove2.me/submissions/8d4c0621-311f-4ecc-b301-52b78904749e

import Definitions.hex_d5.hex_ee.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementD
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_0d.hex_bd.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_ScalarConst
import Theorems.hex_0e.hex_df.Thm_Formalism_L2_AlgTh_SC_mem_cLat
import Theorems.hex_c5.hex_d9.Thm_Formalism_L2_AlgTh_SC_relIdx_cLat
import Theorems.hex_db.hex_44.Thm_Formalism_L2_AlgTh_SC_relIdx_ne_of_le
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_50.hex_8b.Thm_Formalism_L2_Th1_F_IsogenySigmaQuotient_exists_const
import Theorems.hex_f7.hex_7a.Thm_Formalism_L2_Th1_F_PeriodLatticeBasisLemmas_exists_const
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_2f.hex_60.Thm_Formalism_L2_Th1_H_UC_exists_const
import Theorems.hex_8d.hex_09.Thm_Formalism_L2_Th1_H_alphaQRules
import Theorems.hex_ed.hex_2b.Thm_Formalism_L2_Th1_H_interReps
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_36.hex_ba.Thm_Formalism_L2_Th1_H_unitaryEighth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.Th1.H
open SC
namespace Formalism.L2.AlgTh
theorem _root_.solution : ScalarConst := by
  intro dK n _ _ h Λ hH hP hL hSD hSC hLine p hp π hππ hne hπΛ hπbΛ huw' Sa hSa θ hθ hθ0
  obtain ⟨u, w, huΛ, hwΛ, huw⟩ := huw'
  set α := alphaQ (Real.sqrt dK / 2) (matH h) with hα
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hπ0 : π ≠ 0 := fun h0 => hp0 (by rw [← hππ, h0, zero_mul])
  have hπb0 : conj π ≠ 0 := fun h0 => hp0 (by rw [← hππ, h0, mul_zero])
  have hnsq : Complex.normSq π = p := by
    have := Complex.mul_conj π
    exact_mod_cast this.symm.trans hππ
  have hnsqb : Complex.normSq (conj π) = p := by rw [Complex.normSq_conj, hnsq]
  set d := conj π / π with hd
  have hd0 : d ≠ 0 := div_ne_zero hπb0 hπ0
  have hdπ : d * π = conj π := div_mul_cancel₀ _ hπ0
  have hdd : d * conj d = 1 := by
    rw [hd, map_div₀, Complex.conj_conj, div_mul_div_comm, mul_comm (conj π) π,
      div_self (mul_ne_zero hπ0 hπb0)]
  have he0 : (1 - π / conj π) ≠ 0 := by
    intro h0
    apply hne
    have h1 : π / conj π = 1 := by linear_combination -h0
    exact ((div_eq_one_iff_eq hπb0).1 h1).symm
  let δ : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) := LinearEquiv.smulOfNeZero ℂ (n → ℂ) d hd0
  let Ae : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) := LinearEquiv.smulOfNeZero ℂ (n → ℂ) (1 - π / conj π) he0
  have hδ : ∀ x, δ x = d • x := fun x => rfl
  have hδs : ∀ x, δ.symm x = d⁻¹ • x := fun x => by
    apply δ.injective
    rw [LinearEquiv.apply_symm_apply, hδ, smul_smul, mul_inv_cancel₀ hd0, one_smul]
  have hδlin : (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) = d • LinearMap.id := LinearMap.ext fun x => by
    simp [hδ]
  have hδΛ : imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) Λ = cLat d Λ := by rw [cLat, hδlin]
  have hisomxy : ∀ x y, matH h (δ x) (δ y) = matH h x y := by
    intro x y
    simp only [hδ, map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, smul_eq_mul]
    rw [← mul_assoc, mul_comm (conj d) d, hdd, one_mul]
  have hisom : IsIsom (matH h) (matH h) (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) := fun x y => hisomxy x y
  have hαinv : ∀ x, α (δ x) = α x := fun x =>
    alphaQRules.1 (n → ℂ) (n → ℂ) (matH h) (matH h) _ hisom (Real.sqrt dK / 2) x
  have hsemi' : IsSemiChar (matH h) (imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) Λ) α := by
    constructor
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hy
      have e1 : (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)).toAddMonoidHom x = δ x := rfl
      rw [e1, hαinv]
      exact hSC.1 x hx
    · intro y hy y' hy'
      obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hy
      obtain ⟨x', hx', rfl⟩ := AddSubgroup.mem_map.1 hy'
      have e1 : (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)).toAddMonoidHom x = δ x := rfl
      have e2 : (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)).toAddMonoidHom x' = δ x' := rfl
      have e3 : altE (matH h) (δ x) (δ x') = altE (matH h) x x' := by
        simp only [altE, hisomxy]
      rw [e1, e2, ← map_add, hαinv, hαinv, hαinv, e3]
      exact hSC.2 x hx x' hx'

  have hπle : cLat π Λ ≤ Λ := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_cLat.1 hy
    exact hπΛ x hx
  have hπble : cLat (conj π) Λ ≤ Λ := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := mem_cLat.1 hy
    exact hπbΛ x hx
  have hcb : cLat (conj π) Λ = imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) (cLat π Λ) := by
    ext y
    rw [mem_cLat, imgLat, AddSubgroup.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨π • x, mem_cLat.2 ⟨x, hx, rfl⟩, by
        show δ (π • x) = _
        rw [hδ, smul_smul, hdπ]⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := mem_cLat.1 hz
      exact ⟨x, hx, by
        show _ = δ (π • x)
        rw [hδ, smul_smul, hdπ]⟩
  have hπbleδ : cLat (conj π) Λ ≤ imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) Λ := by
    rw [hcb]
    exact AddSubgroup.map_mono hπle
  have hinter : ∀ y ∈ imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) Λ, y ∈ Λ → y ∈ cLat (conj π) Λ := by
    intro y hy hyΛ
    rw [hδΛ] at hy
    obtain ⟨x, hx, rfl⟩ := mem_cLat.1 hy
    refine mem_cLat.2 ⟨u • x + w • (d • x), Λ.add_mem (huΛ x hx) (hwΛ _ hyΛ), ?_⟩
    simp only [smul_smul, ← add_smul]
    congr 1
    linear_combination d * huw - u * hdπ

  have hidxπ : relIdx (cLat π Λ) Λ = p ^ Fintype.card n := by
    have h1 := relIdx_cLat Λ hL π hπ0 hπΛ
    rw [hnsq] at h1
    exact_mod_cast h1
  have hidxπb : relIdx (cLat (conj π) Λ) Λ = p ^ Fintype.card n := by
    have h1 := relIdx_cLat Λ hL (conj π) hπb0 hπbΛ
    rw [hnsqb] at h1
    exact_mod_cast h1
  have hmapidx : relIdx (cLat (conj π) Λ) (imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) Λ)
      = p ^ Fintype.card n := by
    rw [hcb, ← hidxπ]
    unfold relIdx imgLat
    exact AddSubgroup.relIndex_map_map_of_injective _ _ (fun a b hab => δ.injective hab)
  have hpn0 : p ^ Fintype.card n ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hidx1 : relIdx (imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) Λ) Λ ≠ 0 :=
    relIdx_ne_of_le hπbleδ (by rw [hidxπb]; exact hpn0)
  have hidx2 : relIdx Λ (imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) Λ) ≠ 0 :=
    relIdx_ne_of_le hπble (by rw [hmapidx]; exact hpn0)
  have hcay : ∀ x, Ae x = x - δ.symm x := by
    intro x
    rw [hδs, hd, inv_div]
    show (1 - π / conj π) • x = _
    rw [sub_smul, one_smul]
  have hU : UnitaryData (matH h) Λ α δ Ae :=
    { herm := hH, pos := hP, selfDual := hSD, semi := hSC, isom := hisom, semi' := hsemi',
      inv := fun x _ => hαinv x, idx₁ := hidx1, idx₂ := hidx2, cay := hcay }
  have hReps : IsReps Λ (imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) Λ) Sa := by
    refine ⟨fun x hx => by rw [hδΛ]; exact hSa.1 x hx, fun x hx y hy hxy => hSa.2.1 x hx y hy ?_,
      fun y hy => ?_⟩
    · refine hinter _ ?_ hxy
      rw [hδΛ]
      exact (cLat d Λ).sub_mem (hSa.1 x hx) (hSa.1 y hy)
    · rw [hδΛ] at hy
      obtain ⟨x, hx, hyx⟩ := hSa.2.2 y hy
      exact ⟨x, hx, hπble hyx⟩
  have hcard : Sa.card = p ^ Fintype.card n := by
    have h2 : relIdx (cLat (conj π) Λ) (cLat d Λ) = p ^ Fintype.card n := by
      rw [← hδΛ, hmapidx]
    rw [(repsExist (n → ℂ) _ _ (by rw [h2]; exact hpn0)).2 Sa hSa, h2]
  have hrel : relIdx Λ (imgLat (δ : (n → ℂ) →ₗ[ℂ] (n → ℂ)) Λ) = p ^ Fintype.card n := by
    rw [← (repsExist (n → ℂ) _ _ hidx2).2 Sa hReps, hcard]
  obtain ⟨c, hc⟩ := UC.exists_const hL hU hLine
  have hcθ := hc θ hθ
  have hc8 := unitaryEighth (n → ℂ) (matH h) Λ α δ Ae hL hU hLine θ hθ hθ0 c hcθ
  refine ⟨hcard, c, ?_, fun z => ?_⟩
  · rw [hc8, hδlin, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fintype_fun_eq_card]
    ring
  · have e1 : θ ((π / conj π) • z) = pullInv δ θ z := by
      show _ = θ (δ.symm z)
      rw [hδs, hd, inv_div]
    rw [e1, hcθ, Pi.smul_apply, smul_eq_mul,
      interReps (n → ℂ) (matH h) hH Λ _ α hsemi' θ hθ.2 Sa hReps z, hrel, sumU, Nat.cast_pow, mul_assoc]
end Formalism.L2.AlgTh
