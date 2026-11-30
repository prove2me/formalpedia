-- Prove2me | solution 1 for GlobalTheory.ParahoricVec.leftChar_eq_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:18.969817+00:00
-- url     : https://prove2.me/submissions/e486eaac-f203-44a5-a183-fd298a4f66c7

import Mathlib
import Definitions.hex_19.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsParahoricVec
import Definitions.hex_4c.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_StandardOrderExtendedBasisApplyLowBlock
import Definitions.hex_89.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsBiequivariant
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_StepData_exists_diag_blocks
import Theorems.hex_b1.hex_4a.Thm_GlobalTheory_StepData_mem_parahoric
import Theorems.hex_58.hex_d0.Thm_GlobalTheory_StepData_parahoric_lam
import Theorems.hex_24.hex_7b.Thm_GlobalTheory_StepData_valuation_det_of_mem_KO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL GlobalTheory.StepData ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ParahoricVec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r t : ℕ}
local notation "e₀" => stdSum (rfl : r + t = r + t)
local notation "E₀" => two (stdSum (rfl : r + t = r + t))
namespace GlobalTheory.ParahoricVec
theorem _root_.solution (χ : kˣ →* ℂˣ) (hχ : IsTame χ) (p : parab k (two (stdSum (rfl : r + t = r + t))))
    (j : (lev r t χ hχ).J) (h : (p : GL (Fin (r + t)) k) = j) : leftChar r t χ p = (lev r t χ hχ).lam j := by
  have hj : (reGL (stdSum (rfl : r + t = r + t))).symm (j : GL (Fin (r + t)) k) ∈
      (parahoric (Fin r) (Fin t) χ hχ).J := j.2
  obtain ⟨hK, hC⟩ := mem_parahoric.1 hj
  obtain ⟨⟨g, hg, hgv⟩, D, hD, hDv⟩ := exists_diag_blocks hK hC
  have eA : leviProj k (two (stdSum (rfl : r + t = r + t))) p false = g := by
    apply Units.ext
    rw [hgv, ← h]
    ext a b
    rfl
  have eD : leviProj k (two (stdSum (rfl : r + t = r + t))) p true = D := by
    apply Units.ext
    rw [hDv, ← h]
    ext a b
    rfl
  have hl : (lev r t χ hχ).lam j = χ (GeneralLinearGroup.det D) :=
    parahoric_lam (⟨_, hj⟩ : (parahoric (Fin r) (Fin t) χ hχ).J) D hDv
  rw [hl]
  show deltaHalf k (Two (Fin r) (Fin t)) (leviProj k _ p) *
    χ (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : r + t = r + t))) p true)) = _
  rw [deltaHalf_apply, Fintype.prod_bool, eA, eD]
  have h1 := isUnram_absPow k ((modExp (Two (Fin r) (Fin t)) true : ℂ) / 2) _ (valuation_det_of_mem_KO hD)
  have h2 := isUnram_absPow k ((modExp (Two (Fin r) (Fin t)) false : ℂ) / 2) _ (valuation_det_of_mem_KO hg)
  rw [h1, h2, one_mul, one_mul]
end GlobalTheory.ParahoricVec
