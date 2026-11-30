-- Prove2me | Definitions.hex_13.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_DifferentiableConjConj
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_DifferentiableConjConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T16:31:00.416515+00:00
-- url     : https://prove2.me/theorems/135e8b4e-ebaa-5b51-8154-b5b2e65c8429
-- title:
--   Differentiable Conj Conj
-- statement:
--   Definitions and structural lemmas for Differentiable Conj Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/DifferentiableConjConj.lean

import Definitions.hex_4c.hex_f9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_LatticeTraceImaginaryPart
import Definitions.hex_9f.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_Pin4
import Definitions.hex_0d.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusLinv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_21.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Linv_Lmap
import Theorems.hex_0b.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Lmap_Linv
import Theorems.hex_b5.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_pin1
import Theorems.hex_0d.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_pin2
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Complex
  ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi MonObj
open scoped ComplexConjugate CategoryTheory.Obj
theorem differentiable_conj_conj {n : ℕ} {f : (Fin n → ℂ) → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (fun z => star (f (star z))) := by
  intro x
  have hL : HasFDerivAt f (fderiv ℂ f (star x)) (star x) := (hf (star x)).hasFDerivAt
  set L := fderiv ℂ f (star x) with hLdef
  let D : (Fin n → ℂ) →L[ℂ] ℂ :=
    { toFun := fun v => star (L (star v))
      map_add' := fun v w => by simp only [star_add, map_add]
      map_smul' := fun c v => by
        simp only [star_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply]
      cont := continuous_star.comp (L.continuous.comp continuous_star) }
  have h1 : HasFDerivAt (fun z : Fin n → ℂ => star z)
      ((starL' ℝ : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) x :=
    (starL' ℝ : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)).hasFDerivAt
  have h2 : HasFDerivAt f (L.restrictScalars ℝ) (star x) := hL.restrictScalars ℝ
  have h3 : HasFDerivAt (fun w : ℂ => star w) ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (f (star x)) :=
    (starL' ℝ : ℂ ≃L[ℝ] ℂ).hasFDerivAt
  have h4 := h3.comp x (h2.comp x h1)
  have hD : ((starL' ℝ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ).comp ((L.restrictScalars ℝ).comp
      ((starL' ℝ : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)) : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))) = D.restrictScalars ℝ :=
    ContinuousLinearMap.ext fun v => rfl
  have h5 : HasFDerivAt (fun z : Fin n → ℂ => star (f (star z))) (D.restrictScalars ℝ) x :=
    h4.congr_fderiv hD
  exact (hasFDerivAt_of_restrictScalars ℝ h5 (rfl : D.restrictScalars ℝ = D.restrictScalars ℝ)).differentiableAt
section Theta
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom} (W : UnfAt U k x)
theorem ex_periodic (a : (W.F.Di (W.ik k)).La) (z : Fin W.g → ℂ) :
    W.F.ex (W.ik k) W.Pm (z + W.Pm a) = W.F.ex (W.ik k) W.Pm z := by
  rw [W.F.ex_add _ _ W.per, (W.F.ex_ker _ _ W.per _).mpr ⟨a, rfl⟩, _root_.mul_one]
theorem primeSpectrum_eq (p q : PrimeSpectrum ℂ) : p = q := by
  first
  | exact Subsingleton.elim p q
  | exact PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm)
theorem exists_chart_pt {X : Scheme.{0}} (L : LB X) (hL : L.IsLB) (y : Sp ℂ ⟶ X) : ∃ j, ⊤ ≤ y ⁻¹ᵁ L.U j := by
  let p0 : Sp ℂ := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℂ)
  have hmem : y p0 ∈ (⨆ i, L.U i : X.Opens) := by rw [hL.cover]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
  refine ⟨j, fun q _ => ?_⟩
  have : q = p0 := primeSpectrum_eq q p0
  rw [this]
  exact hj
theorem exists_gx_pt (z : Fin W.g → ℂ) : ∃ pt : Sp ℂ ⟶ Gx (U.un k x).x,
    pt ≫ gxFst (U.un k x).x = (W.F.ex (W.ik k) W.Pm z).left ∧ pt ≫ gxSnd (U.un k x).x = 𝟙 (Sp ℂ) := by
  let b : Over.mk (U.un k x).x ⟶ Xo.univ.t.G :=
    Over.homMk (W.F.ex (W.ik k) W.Pm z).left ((Over.w (W.F.ex (W.ik k) W.Pm z)).trans W.pt.symm)
  refine ⟨(CartesianMonoidalCategory.lift (𝟙 (Over.mk (U.un k x).x)) b).left, ?_, ?_⟩
  · exact (Over.comp_left _ _ _ _ _).symm.trans
      (congrArg (fun q => Over.Hom.left q) (CartesianMonoidalCategory.lift_snd _ _))
  · exact (Over.comp_left _ _ _ _ _).symm.trans
      (congrArg (fun q => Over.Hom.left q) (CartesianMonoidalCategory.lift_fst _ _))
theorem theta_add (Wu : UnitAt W) (a : (W.F.Di (W.ik k)).La) (z : Fin W.g → ℂ) :
    Wu.θ (z + W.Pm a) = Wu.χl (W.Pm a) * cexp (Real.pi * hermForm Wu.Hm z (W.Pm a) +
      Real.pi / 2 * hermForm Wu.Hm (W.Pm a) (W.Pm a)) * Wu.θ z := by
  obtain ⟨j, hj⟩ := exists_chart_pt Xo.univ.t.PP.L Xo.univ.t.PP.isLB (W.F.ex (W.ik k) W.Pm z).left
  obtain ⟨pt, h1, h2⟩ := exists_gx_pt W z
  have hj' : ⊤ ≤ (W.F.ex (W.ik k) W.Pm (z + W.Pm a)).left ⁻¹ᵁ Xo.univ.t.PP.L.U j := by
    rw [ex_periodic]
    exact hj
  have e1 := Wu.c7 j z pt h1 h2 hj
  have e2 := Wu.c7 j (z + W.Pm a) pt (by rw [ex_periodic]; exact h1) h2 hj'
  have e3 := (Wu.c6 a j z).2 hj
  have hne := Wu.c3 j (z + W.Pm a) hj'
  have key : Wu.θ (z + W.Pm a) * Wu.fr j (z + W.Pm a) =
      (Wu.χl (W.Pm a) * cexp (Real.pi * hermForm Wu.Hm z (W.Pm a) +
        Real.pi / 2 * hermForm Wu.Hm (W.Pm a) (W.Pm a)) * Wu.θ z) * Wu.fr j (z + W.Pm a) := by
    rw [← e2, e1, e3]
    ring
  exact mul_right_cancel₀ hne key
theorem theta_ne (Wu : UnitAt W) : ∃ z, Wu.θ z ≠ 0 := by
  by_contra h
  push Not at h
  have := Wu.c9
  simp [h] at this
end Theta
section Sec
attribute [local instance] Classical.propDecidable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
  {U : Unf Xo c σ r} (hU : IsUnf U) (hσ : GoodEmb c σ) {k : U.Comp} {x : (U.X k).dom}
  (W : UnfAt U k x) (A : ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1)
def sT (Wu : UnitAt W) : (Fin 1 → ReciprocityTheory.ChartRestriction.G.I2.Vsp A.T.dim) → ℂ :=
  fun w => star (Wu.θ (star (Linv hU hσ W A (w 0))))
theorem sT_mem (hx : (U.X k).IsOrtho x.1) (Wu : UnitAt W) (hθ : Differentiable ℂ Wu.θ)
    (h4 : ∀ a, ((A.T.eps (A.φ ((W.φ k a : (U.X k).Λ) : Fin r → E)) : ℤ) : ℂ) = Wu.χl (W.Pm a)) :
    sT hU hσ W A Wu ∈ A.T.Sec 1 1 := by
  refine ⟨?_, fun gm hgm v => ?_⟩
  · have hL : Differentiable ℂ (fun w : Fin 1 → ReciprocityTheory.ChartRestriction.G.I2.Vsp A.T.dim => Linv hU hσ W A (w 0)) :=
      ((LinearMap.toContinuousLinearMap (Linv hU hσ W A)).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ReciprocityTheory.ChartRestriction.G.I2.Vsp A.T.dim) 0)).differentiable
    exact (differentiable_conj_conj hθ).comp hL
  · obtain ⟨v0, hv0, hφ⟩ := (A.lat (gm 0)).mp (hgm 0)
    obtain ⟨a, ha⟩ : ∃ a, ((W.φ k a : (U.X k).Λ) : Fin r → E) = v0 :=
      ⟨(W.φ k).symm ⟨v0, hv0⟩, by simp⟩
    have hgm0 : gm 0 = Lmap hU hσ W A (star (W.Pm a)) := by
      rw [← hφ, ← ha, pin1 hU hσ W A hx a]
    have hLinv : Linv hU hσ W A (gm 0) = star (W.Pm a) := by
      rw [hgm0, Linv_Lmap hU hσ W A hx]
    have hv : v 0 = Lmap hU hσ W A (Linv hU hσ W A (v 0)) := (Lmap_Linv hU hσ W A hx _).symm
    obtain ⟨z, hz⟩ : ∃ z, z = star (Linv hU hσ W A (v 0)) := ⟨_, rfl⟩
    have hHC1 : ReciprocityTheory.ChartRestriction.G.I2.HC v gm = star (hermForm Wu.Hm z (W.Pm a)) := by
      simp only [ReciprocityTheory.ChartRestriction.G.I2.HC, Fin.sum_univ_one]
      rw [hv, hgm0, pin2 hU hσ W A hx Wu, star_star, ← hz]
    have hHC2 : ReciprocityTheory.ChartRestriction.G.I2.HC gm gm = star (hermForm Wu.Hm (W.Pm a) (W.Pm a)) := by
      simp only [ReciprocityTheory.ChartRestriction.G.I2.HC, Fin.sum_univ_one]
      rw [hgm0, pin2 hU hσ W A hx Wu, star_star]
    have heps : ((A.T.eps (gm 0) : ℤ) : ℂ) = Wu.χl (W.Pm a) := by
      rw [← h4 a, ha, hφ]
    have hreal : star (Wu.χl (W.Pm a)) = Wu.χl (W.Pm a) := by
      rw [← heps]
      simp
    show star (Wu.θ (star (Linv hU hσ W A ((v + gm) 0)))) = _ * _ * star (Wu.θ (star (Linv hU hσ W A (v 0))))
    rw [Pi.add_apply, map_add, hLinv, star_add, star_star, ← hz, theta_add W Wu a z, hHC1, hHC2,
      Fin.prod_univ_one, pow_one, heps, star_mul', star_mul', hreal]
    congr 2
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_add, map_mul, map_div₀, Complex.conj_ofReal, Complex.star_def, Nat.cast_one, _root_.one_mul,
      map_ofNat]
    ring
theorem sT_ne (hx : (U.X k).IsOrtho x.1) (Wu : UnitAt W) : sT hU hσ W A Wu ≠ 0 := by
  obtain ⟨z, hz⟩ := theta_ne W Wu
  intro h
  have := congrFun h (fun _ => Lmap hU hσ W A (star z))
  simp only [sT, Linv_Lmap hU hσ W A hx, star_star, Pi.zero_apply, star_eq_zero] at this
  exact hz this
def Aθ (hx : (U.X k).IsOrtho x.1) (Wu : UnitAt W) (hθ : Differentiable ℂ Wu.θ)
    (h4 : ∀ a, ((A.T.eps (A.φ ((W.φ k a : (U.X k).Λ) : Fin r → E)) : ℤ) : ℂ) = Wu.χl (W.Pm a)) :
    ReciprocityTheory.ChartRestriction.G.I2.TorusAt (U.X k) x.1 :=
  { A with s := sT hU hσ W A Wu, s_mem := sT_mem hU hσ W A hx Wu hθ h4, s_ne := sT_ne hU hσ W A hx Wu }
end Sec
end ReciprocityTheory.ChartRestriction.G.PullbackSections


