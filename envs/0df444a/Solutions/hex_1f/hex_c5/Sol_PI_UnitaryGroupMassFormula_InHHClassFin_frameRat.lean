-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InHHClassFin.frameRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:43:56.036084+00:00
-- url     : https://prove2.me/submissions/b9fef04c-6e07-4e31-ab5d-d3d9b4f9f467

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_6a.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_RtUnitaryOf
import Theorems.hex_9a.hex_90.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_rt_inj
import Theorems.hex_38.hex_41.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_rt_unitary_of
import Theorems.hex_4c.hex_21.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_rt_det_ne
import Theorems.hex_c9.hex_e7.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_rt_sig_eq
import Theorems.hex_60.hex_4a.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_rt_uMat
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin IsDedekindDomain
open scoped TensorProduct
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
namespace PI.UnitaryGroupMassFormula.InHHClassFin
theorem _root_.solution : FrameRat := by
  intro I S fr Φ hΦ
  have hBiB : fr.Bi.map (rtι I) * fr.B.map (rtι I) = 1 := by
    rw [← Matrix.map_mul, fr.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  ext y
  rw [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨γ, rfl⟩ := MonoidHom.mem_range.1 hh
    obtain ⟨γ0, hγ0, -, hfin⟩ := (Subgroup.mem_inf.1 γ.2).1
    set z := Φ.toMonoidHom (iotaFS I S γ) with hz
    have h1 := hΦ z
    rw [hz, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h1
    have h2 : I.fmat ((iotaFS I S γ : HfinS I S) : I.Gf) =
        (γ0 : Matrix (Fin I.n) (Fin I.n) I.E).map (rtι I) := hfin
    set yM : Matrix (Fin fr.k) (Fin fr.k) (rtA I) :=
      ((z : GL (Fin fr.k) (rtA I)) : Matrix (Fin fr.k) (Fin fr.k) (rtA I)) with hyM
    set M := fr.Bi * (γ0 : Matrix (Fin I.n) (Fin I.n) I.E) * fr.B with hMdef
    have hM : M.map (rtι I) =
        Matrix.fromBlocks (1 : Matrix (Fin fr.m) (Fin fr.m) (rtA I)) 0 0 yM := by
      rw [hMdef, Matrix.map_mul, Matrix.map_mul, ← h2, h1]
      unfold psiMat
      simp only [Matrix.mul_assoc]
      rw [hBiB, Matrix.mul_one, ← Matrix.mul_assoc, hBiB, Matrix.one_mul]
      rfl
    have hYm : M.toBlocks₂₂.map (rtι I) = yM := by
      have := congrArg Matrix.toBlocks₂₂ hM
      rw [Matrix.toBlocks_fromBlocks₂₂] at this
      rw [← this]
      ext i j
      rfl
    have hdet : M.toBlocks₂₂.det ≠ 0 := rt_det_ne I _ (z : GL (Fin fr.k) (rtA I)) hYm.symm
    refine Subgroup.mem_map.2 ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, ?_, ?_⟩
    · show cT (I.cm.sig : I.E →+* I.E) M.toBlocks₂₂ * fr.J' * M.toBlocks₂₂ = fr.J'
      rw [rt_sig_eq]
      apply rt_unitary_of
      rw [hYm]
      exact z.2
    · ext i j
      change (M.toBlocks₂₂.map (rtι I)) i j = yM i j
      rw [hYm]
  · intro hy
    obtain ⟨γ', hγ', hyγ⟩ := Subgroup.mem_map.1 hy
    set g := Φ.symm y with hg
    have h1 := hΦ y
    have hyv : ((y : GL (Fin fr.k) (rtA I)) : Matrix (Fin fr.k) (Fin fr.k) (rtA I)) =
        (γ' : Matrix (Fin fr.k) (Fin fr.k) I.E).map (rtι I) := by
      rw [← hyγ]; rfl
    set γ0m := fr.B * Matrix.fromBlocks (1 : Matrix (Fin fr.m) (Fin fr.m) I.E) 0 0
      (γ' : Matrix (Fin fr.k) (Fin fr.k) I.E) * fr.Bi with hγ0m
    have hγ0 : γ0m.map (rtι I) = I.fmat (g : I.Gf) := by
      rw [h1, hyv, hγ0m]
      unfold psiMat
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.fromBlocks_map,
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_zero _ (map_zero _),
        Matrix.map_zero _ (map_zero _)]
    have hdet : γ0m.det ≠ 0 := rt_det_ne I _ ((g : I.Gf) : GL (Fin I.n) (rtA I)) hγ0.symm
    set γ0 := Matrix.GeneralLinearGroup.mkOfDetNeZero γ0m hdet with hγ0def
    have hγv : (γ0 : Matrix (Fin I.n) (Fin I.n) I.E) = γ0m := rfl
    have hU : γ0 ∈ UJ (starRingEnd I.E) I.J := by
      show cT (starRingEnd I.E) (γ0 : Matrix (Fin I.n) (Fin I.n) I.E) * I.J *
        (γ0 : Matrix (Fin I.n) (Fin I.n) I.E) = I.J
      rw [hγv]
      apply rt_unitary_of
      rw [hγ0]
      exact (g : I.Gf).2
    have hfix : ∀ s ∈ S, γ0m *ᵥ s = s := by
      intro s hs
      have := g.2 s hs
      rw [← hγ0] at this
      funext i
      apply rt_inj I
      exact (RingHom.map_mulVec (rtι I) γ0m s i).trans (congrFun this i)
    let x : I.GA := (fun v => rtReal I γ0 hU v, (g : I.Gf))
    have hx : x ∈ GamS I S := by
      refine Subgroup.mem_inf.2 ⟨⟨γ0, hU, fun v => rfl, ?_⟩, Subgroup.mem_prod.2 ⟨?_, g.2⟩⟩
      · show I.fmat (g : I.Gf) = _
        rw [hγv, hγ0]
      · intro v s hs
        show Formalism.MainNotions.S.uMat (rtReal I γ0 hU v) *ᵥ rv I v s = rv I v s
        rw [rt_uMat, rv, Matrix.mulVec_mulVec,
          show (I.P v)⁻¹ * (γ0 : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) * I.P v * (I.P v)⁻¹ =
            (I.P v)⁻¹ * (γ0 : Matrix (Fin I.n) (Fin I.n) I.E).map (I.φ v) by
            rw [Matrix.mul_assoc, Formalism.MainNotions.LeviCoordinates.rrg_P_mul_inv, Matrix.mul_one],
          ← Matrix.mulVec_mulVec]
        congr 1
        funext i
        have e := RingHom.map_mulVec (I.φ v) (γ0 : Matrix (Fin I.n) (Fin I.n) I.E) s i
        rw [hγv, hfix s hs] at e
        rw [hγv]
        exact e.symm
    exact ⟨g, MonoidHom.mem_range.2 ⟨⟨x, hx⟩, Subtype.ext rfl⟩, by simp [hg]⟩
end PI.UnitaryGroupMassFormula.InHHClassFin
