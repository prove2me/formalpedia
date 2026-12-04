-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FCount.thL_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:51:25.903481+00:00
-- url     : https://prove2.me/submissions/67321d92-f0ea-456e-a4d2-d3c576b18a11

import Definitions.hex_1c.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCount
import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
import Definitions.hex_8e.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FiberCountTh
import Theorems.hex_52.hex_cf.Thm_Formalism_L2_SG_Pf_FCount_clsOf_mul
import Theorems.hex_0a.hex_d1.Thm_P2M_Formalism_L2_SG_Pf_FCount_permSign_mul_self__b48353f9348c
import Theorems.hex_32.hex_30.Thm_Formalism_L2_SG_Pf_FCount_sgnP_int
import Theorems.hex_2c.hex_7d.Thm_Formalism_L2_SG_Pf_FCount_sgnP_last
import Theorems.hex_56.hex_f3.Thm_Formalism_L2_SG_Pf_FCount_one_int
import Theorems.hex_2f.hex_b7.Thm_Formalism_L2_SG_Pf_LocOrbCut_intLow_inv
import Theorems.hex_b0.hex_7a.Thm_Formalism_L2_SG_Pf_LocOrbCut_intUp_inv
import Theorems.hex_f4.hex_7c.Thm_Formalism_L2_SG_Pf_LocOrbCut_lowUni_of
import Theorems.hex_57.hex_1d.Thm_Formalism_L2_SG_Pf_LocOrbCut_upUni_of
import Theorems.hex_b0.hex_37.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_last_of_low
import Theorems.hex_37.hex_10.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_last_of_up
import Theorems.hex_39.hex_e8.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_mul_of_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.Pf.PCount
open Classical ValuativeRel
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp)
namespace Formalism.L2.SG.Pf.FCount
theorem _root_.solution (T T' : ℕ) (p : PlF D) (w : Point D.host.E (D.R.rS + 1)) (Y Y' : MatP D p)
    (h : Y ∈ kkOrb M p (Y' * sgnP p)) : thL M δ T T' p w Y = thL M δ T T' p w Y' := by
  obtain ⟨l, ρ, hl, hρ, rfl⟩ := h
  unfold thL
  set C : MatP D p := Matrix.of fun a b =>
    if a = Fin.last D.R.rS ∧ b = Fin.last D.R.rS then cornerSh δ T T' p w else 0 with hCdef
  have hC1 : l * C * ρ = C :=
    Formalism.L2.SG.Pf.LocOrbSumPf.mul_of_mul l ρ _ (Formalism.L2.SG.Pf.LocOrbSumPf.last_of_low l hl.1 hl.2.1)
      (Formalism.L2.SG.Pf.LocOrbSumPf.last_of_up ρ hρ.1 hρ.2.1)
  have hC2 : C * sgnP p = C := by
    have := Formalism.L2.SG.Pf.LocOrbSumPf.mul_of_mul (1 : MatP D p) (sgnP p) (cornerSh δ T T' p w)
      (Formalism.L2.SG.Pf.LocOrbSumPf.last_of_low 1 (fun a => Matrix.one_apply_eq a)
        (fun a b h => Matrix.one_apply_ne (ne_of_lt h))) (sgnP_last p)
    rw [Matrix.one_mul] at this
    exact this
  have e : l * (Y' * sgnP p) * ρ + C = l * ((Y' + C) * sgnP p) * ρ := by
    rw [add_mul, mul_add, add_mul, hC2, hC1]
  rw [e]
  have hli := Formalism.L2.SG.Pf.LocOrbCut.intLow_inv (M p) hl
  have hρi := Formalism.L2.SG.Pf.LocOrbCut.intUp_inv (M p) hρ
  have dl : l.det = 1 := Formalism.DoubleCosetMeasures.isLowUni_det _ (Formalism.L2.SG.Pf.LocOrbCut.lowUni_of (M p) hl)
  have dρ : ρ.det = 1 := Formalism.DoubleCosetMeasures.isUpUni_det _ (Formalism.L2.SG.Pf.LocOrbCut.upUni_of (M p) hρ)
  have ul : IsUnit l.det := by rw [dl]; exact isUnit_one
  have uρ : IsUnit ρ.det := by rw [dρ]; exact isUnit_one
  rw [clsOf_mul (M p) ((Y' + C) * sgnP p) l l⁻¹ ρ ρ⁻¹ hl.2.2 hli.2.2 hρ.2.2 hρi.2.2
    (Matrix.mul_nonsing_inv l ul) (Matrix.nonsing_inv_mul l ul) (Matrix.mul_nonsing_inv ρ uρ)
    (Matrix.nonsing_inv_mul ρ uρ) (Formalism.L2.SG.Pf.LocOrbSumPf.last_of_low l hl.1 hl.2.1)
    (Formalism.L2.SG.Pf.LocOrbSumPf.last_of_up ρ⁻¹ hρi.1 hρi.2.1)]
  have e2 : (Y' + C) * sgnP p = 1 * (Y' + C) * sgnP p := by rw [Matrix.one_mul]
  rw [e2, clsOf_mul (M p) (Y' + C) 1 1 (sgnP p) (sgnP p) (one_int M p) (one_int M p) (sgnP_int M p)
    (sgnP_int M p) (Matrix.mul_one 1) (Matrix.mul_one 1) (permSign_mul_self₂ p) (permSign_mul_self₂ p)
    (Formalism.L2.SG.Pf.LocOrbSumPf.last_of_low 1 (fun a => Matrix.one_apply_eq a)
      (fun a b h => Matrix.one_apply_ne (ne_of_lt h))) (sgnP_last p)]
end Formalism.L2.SG.Pf.FCount
