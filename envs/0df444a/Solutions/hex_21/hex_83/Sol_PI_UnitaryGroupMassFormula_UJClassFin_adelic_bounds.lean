-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.UJClassFin.adelic_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:37:34.251058+00:00
-- url     : https://prove2.me/submissions/fa09831e-30fb-4aa9-b678-3415748a80f2

import Definitions.hex_e6.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_HermASingleLeft
import Definitions.hex_08.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryClassFiniteness_AdelicBounds
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d6.hex_29.Thm_P2M_PI_UnitaryGroupMassFormula_UJClassFin_mulVec_single__bf9be0aca3c7
import Theorems.hex_50.hex_0c.Thm_PI_UnitaryGroupMassFormula_UJClassFin_Oh_mul
import Theorems.hex_89.hex_af.Thm_PI_UnitaryGroupMassFormula_UJClassFin_den_mat
import Theorems.hex_a7.hex_3f.Thm_PI_UnitaryGroupMassFormula_UJClassFin_finMat_unitary
import Theorems.hex_9f.hex_6d.Thm_PI_UnitaryGroupMassFormula_UJClassFin_hermA_Oh
import Theorems.hex_f1.hex_94.Thm_PI_UnitaryGroupMassFormula_UJClassFin_hermA_add_left
import Theorems.hex_d2.hex_12.Thm_PI_UnitaryGroupMassFormula_UJClassFin_hermA_neg_left
import Theorems.hex_fc.hex_ef.Thm_PI_UnitaryGroupMassFormula_UJClassFin_hermA_single_left
import Theorems.hex_a0.hex_9f.Thm_PI_UnitaryGroupMassFormula_UJClassFin_hermA_smul_left
import Theorems.hex_87.hex_30.Thm_PI_UnitaryGroupMassFormula_UJClassFin_hermA_unitary
import Theorems.hex_b4.hex_50.Thm_PI_UnitaryGroupMassFormula_UJClassFin_hermA_vinc
import Theorems.hex_6c.hex_5b.Thm_PI_UnitaryGroupMassFormula_UJClassFin_hermA_zero_left
import Theorems.hex_8e.hex_f3.Thm_PI_UnitaryGroupMassFormula_UJClassFin_incl_mem_Oh
import Theorems.hex_70.hex_59.Thm_PI_UnitaryGroupMassFormula_UJClassFin_low_nat
import Theorems.hex_61.hex_df.Thm_PI_UnitaryGroupMassFormula_UJClassFin_low_vec
import Theorems.hex_43.hex_9c.Thm_PI_UnitaryGroupMassFormula_UJClassFin_mat_den
import Theorems.hex_71.hex_fb.Thm_PI_UnitaryGroupMassFormula_UJClassFin_oh_inter
import Theorems.hex_d7.hex_e9.Thm_PI_UnitaryGroupMassFormula_UJClassFin_one_mem_Oh
import Theorems.hex_b8.hex_2e.Thm_PI_UnitaryGroupMassFormula_UJClassFin_posDefOfDefiniteSignature_holds
import Theorems.hex_4c.hex_b1.Thm_PI_UnitaryGroupMassFormula_UJClassFin_rational_points_dense
import Theorems.hex_97.hex_e9.Thm_PI_UnitaryGroupMassFormula_UJClassFin_sigR_Oh
import Theorems.hex_16.hex_b3.Thm_PI_UnitaryGroupMassFormula_UJClassFin_single_mem
import Theorems.hex_8d.hex_04.Thm_PI_UnitaryGroupMassFormula_UJClassFin_tmul_mem_Oh
import Theorems.hex_79.hex_20.Thm_PI_UnitaryGroupMassFormula_UJClassFin_up_Oh
import Theorems.hex_e7.hex_06.Thm_PI_UnitaryGroupMassFormula_UJClassFin_up_nat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped TensorProduct ComplexOrder
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.UJClassFin
open PI.UJClassFin
namespace PI.UnitaryGroupMassFormula.UJClassFin
theorem _root_.solution : AdelBounds := by
  intro F E _ _ _ _ _ _ σ M J L _h1 _h2 h3 h4 h5
  classical
  obtain ⟨k, hk, hkL⟩ := low_nat L h5
  obtain ⟨u, hu, huL⟩ := up_nat L h4
  obtain ⟨dJ, hdJ, hdJi⟩ := mat_den J
  have hJdet : J.det ≠ 0 := by
    intro h0
    obtain ⟨τ⟩ := (inferInstance : Nonempty (E →+* ℂ))
    have hu' := (Matrix.isUnit_iff_isUnit_det _).1 (posDefOfDefiniteSignature_holds M _ (h3 τ)).isUnit
    have e : (J.map τ).det = τ J.det := (RingHom.map_det τ J).symm
    rw [e, h0, map_zero] at hu'
    exact not_isUnit_zero hu'
  obtain ⟨dI, hdI, hdIi⟩ := mat_den J⁻¹
  refine ⟨u * u * dJ, k * (dI * (u * u * dJ) * k), k * u, by positivity, by positivity, by positivity,
    fun h => ?_⟩
  set D := u * u * dJ with hDdef
  set g' := finMat σ J h⁻¹ with hg'def
  set g := finMat σ J h with hgdef
  have hgg' : g * g' = 1 := by rw [hgdef, hg'def, ← finMat_mul, mul_inv_cancel, finMat_one]
  have hg'g : g' * g = 1 := by rw [hgdef, hg'def, ← finMat_mul, inv_mul_cancel, finMat_one]
  have hU : cT (sigR (Af F) σ) g * JR (Af F) J * g = JR (Af F) J := finMat_unitary σ J h
  have hvs : ∀ (c : E) (x : Fin M → E), vinc (F := F) (c • x) = inclR (F := F) (Af F) c • vinc (F := F) x := by
    intro c x
    funext i
    simp [vinc, map_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro x hx e he
    show g'.mulVec (vinc ((((k * u : ℕ) : E) * e) • x)) ∈ latHat F E L
    have hw : g'.mulVec (vinc x) ∈ latHat F E L := hx
    rw [hvs, Matrix.mulVec_smul]
    have : inclR (F := F) (Af F) (((k * u : ℕ) : E) * e) • g'.mulVec (vinc x) =
        k • (fun i => inclR (F := F) (Af F) e * (u • (g'.mulVec (vinc x)) i)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, nsmul_eq_mul, Nat.cast_mul]
      ring
    rw [this]
    exact low_vec L hkL fun i => Oh_mul (incl_mem_Oh he) (up_Oh L huL hw i)
  ·
    obtain ⟨m, hm, hmO⟩ := den_mat g'
    refine ⟨k * m, Nat.mul_pos hk hm, fun i e he => ?_⟩
    show g'.mulVec (vinc (Pi.single i (((k * m : ℕ) : E) * e))) ∈ latHat F E L
    have hv : vinc (F := F) (Pi.single i (((k * m : ℕ) : E) * e)) =
        Pi.single i (inclR (F := F) (Af F) (((k * m : ℕ) : E) * e)) := by
      funext l
      show inclR (F := F) (Af F) ((Pi.single i (((k * m : ℕ) : E) * e) : Fin M → E) l) = _
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [hv, mulVec_single']
    have : (fun l => g' l i * inclR (F := F) (Af F) (((k * m : ℕ) : E) * e)) =
        k • (fun l => (m • g' l i) * inclR (F := F) (Af F) e) := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, nsmul_eq_mul, Nat.cast_mul]
      ring
    rw [this]
    exact low_vec L hkL fun l => Oh_mul (hmO l i) (incl_mem_Oh he)
  ·
    intro x hx y hy
    have hX : g'.mulVec (vinc x) ∈ latHat F E L := hx
    have hY : g'.mulVec (vinc y) ∈ latHat F E L := hy
    have e1 : hermA σ J (vinc (F := F) x) (vinc y) = hermA σ J (g'.mulVec (vinc x)) (g'.mulVec (vinc y)) := by
      rw [← hermA_unitary σ J g hU (g'.mulVec (vinc x)) (g'.mulVec (vinc y)), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hgg', Matrix.one_mulVec,
        Matrix.one_mulVec]
    have e2 : D • hermA σ J (g'.mulVec (vinc x)) (g'.mulVec (vinc y)) ∈ Oh F E :=
      hermA_Oh σ J hdJi (up_Oh L huL hX) (up_Oh L huL hY)
    apply oh_inter (F := F)
    rw [map_mul, map_natCast, ← nsmul_eq_mul, ← hermA_vinc, e1]
    exact e2
  ·
    intro y hy
    set Z := g'.mulVec (vinc (F := F) y) with hZdef
    have d1 : ∀ W ∈ latHat F E (abelian₂ σ J L h), D • hermA σ J W (vinc y) ∈ Oh F E := by
      intro W hW
      induction hW using AddSubgroup.closure_induction with
      | mem W hW =>
        obtain ⟨a, ha, x, hx, rfl⟩ := hW
        have e3 : (fun i => a ⊗ₜ[F] x i) = (a ⊗ₜ[F] (1 : E)) • vinc (F := F) x := by
          funext i
          simp [vinc, inclR, Algebra.TensorProduct.tmul_mul_tmul]
        rw [e3, hermA_smul_left, hermA_vinc]
        have e4 : D • (sigR (Af F) σ (a ⊗ₜ[F] (1 : E)) * inclR (F := F) (Af F) (PI.HermLatFin.herm (σ : E →+* E) J x y)) =
            sigR (Af F) σ (a ⊗ₜ[F] (1 : E)) * inclR (F := F) (Af F) ((D : E) * PI.HermLatFin.herm (σ : E →+* E) J x y) := by
          rw [nsmul_eq_mul, map_mul, map_natCast]
          ring
        rw [e4]
        exact Oh_mul (sigR_Oh σ (tmul_mem_Oh ha isIntegral_one)) (incl_mem_Oh (hy x hx))
      | zero => rw [hermA_zero_left, smul_zero]; exact zero_mem _
      | add W W' _ _ h1 h2 => rw [hermA_add_left, smul_add]; exact add_mem h1 h2
      | neg W _ h1 => rw [hermA_neg_left, smul_neg]; exact neg_mem h1
    have hRD := rational_points_dense F E σ M J L h4 h5 h
    have d2 : ∀ V ∈ latHat F E L, D • hermA σ J V Z ∈ Oh F E := by
      intro V hV
      have hgV : g.mulVec V ∈ latHat F E (abelian₂ σ J L h) :=
        (hRD (g.mulVec V)).1 (by rwa [← hg'def, Matrix.mulVec_mulVec, hg'g, Matrix.one_mulVec])
      have := d1 _ hgV
      have e5 : vinc (F := F) y = g.mulVec Z := by
        rw [hZdef, Matrix.mulVec_mulVec, hgg', Matrix.one_mulVec]
      rwa [e5, hermA_unitary σ J g hU] at this
    have d3 : ∀ i, (D * k) • ((JR (Af F) J).mulVec Z) i ∈ Oh F E := by
      intro i
      have hV : (Pi.single i (k • (1 : Af F ⊗[F] E)) : Fin M → Af F ⊗[F] E) ∈ latHat F E L :=
        single_mem L hkL one_mem_Oh i
      have := d2 _ hV
      rw [hermA_single_left, map_nsmul, map_one] at this
      have e6 : (D * k) • ((JR (Af F) J).mulVec Z) i =
          D • ((k • (1 : Af F ⊗[F] E)) * ((JR (Af F) J).mulVec Z) i) := by
        rw [smul_mul_assoc, one_mul, mul_smul]
      rw [e6]
      exact this
    have hJinv : (J⁻¹).map (inclR (F := F) (Af F)) * JR (Af F) J = 1 := by
      rw [JR, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (Ne.isUnit hJdet)]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have d4 : ∀ l, (dI * D * k) • Z l ∈ Oh F E := by
      intro l
      have hZ : Z = ((J⁻¹).map (inclR (F := F) (Af F))).mulVec ((JR (Af F) J).mulVec Z) := by
        rw [Matrix.mulVec_mulVec, hJinv, Matrix.one_mulVec]
      have e7 : (dI * D * k) • Z l = ∑ i, (inclR (F := F) (Af F) ((dI : E) * J⁻¹ l i)) *
          ((D * k) • ((JR (Af F) J).mulVec Z) i) := by
        conv_lhs => rw [hZ]
        rw [Matrix.mulVec, dotProduct, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.map_apply, nsmul_eq_mul, Nat.cast_mul, map_mul, map_natCast]
        ring
      rw [e7]
      exact AddSubgroup.sum_mem _ fun i _ => Oh_mul (incl_mem_Oh (hdIi l i)) (d3 i)
    show g'.mulVec (vinc (((k * (dI * D * k) : ℕ) : E) • y)) ∈ latHat F E L
    have hv : vinc (F := F) (((k * (dI * D * k) : ℕ) : E) • y) = (k * (dI * D * k)) • vinc (F := F) y := by
      funext i
      simp [vinc, map_mul, map_natCast, nsmul_eq_mul]
    rw [hv, Matrix.mulVec_smul, mul_smul]
    exact low_vec L hkL fun l => d4 l
end PI.UnitaryGroupMassFormula.UJClassFin
