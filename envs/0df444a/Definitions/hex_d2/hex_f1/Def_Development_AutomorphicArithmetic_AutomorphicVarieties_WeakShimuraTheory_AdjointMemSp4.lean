-- Prove2me | Definitions.hex_d2.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdjointMemSp4
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:28:57.268262+00:00
-- url     : https://prove2.me/theorems/d2f16f94-db71-5890-8910-e66038dcee7b
-- title:
--   Adjoint Mem Sp4
-- statement:
--   Definitions and structural lemmas for Adjoint Mem Sp4, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/AdjointMemSp4.lean

import Definitions.hex_df.hex_0f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_SpaceMap
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_85.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ContinuousCoboundaries2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_54.hex_33.Thm_UpperTheory_V_GradeZeroInterpolatingElement_grp
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
noncomputable section
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
namespace UpperTheory.V.Ws
section Frame
variable {O Γ Γb : Type} [CommRing O] [Group Γ] [Group Γb] (Φ : Fr O Γ)
abbrev Fr.noMu : Fr O Γ := { Φ with Mu := fun _ => ∅ }
def Fr.loc (π : Γ →* Γb) (v : Φ.ι) : Φ.Gv v →* Γb := π.comp (Φ.Gv v).subtype
structure Fr.Quo [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Γb] (π : Γ →* Γb) : Prop where
  cont : Continuous π
  onto : Function.Surjective π
  ker : π.ker = (Subgroup.normalClosure Φ.N).topologicalClosure
end Frame
section Ad
variable {Γ k : Type} [Group Γ] [CommRing k]
theorem adjoint_mem_sp4 {r : Γ →* M4 k} (h : ∀ g, ∃ ν, IsGSp ν (r g)) (g : Γ) {X : M4 k} (hX : X ∈ sp4 k) :
    r g * X * r g⁻¹ ∈ sp4 k := by
  obtain ⟨hmul, -, -, -, -, -, hinv, -⟩ := grp k
  obtain ⟨ν, hν⟩ := h g
  obtain ⟨ν', hν'⟩ := h g⁻¹
  have e1 : r g * r g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have e2 : r g⁻¹ * r g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have a1 := hinv ν _ _ hν e1
  have a2 := hinv ν' _ _ hν' e2
  have a3 : adj (r g⁻¹) * adj (r g) = 1 := by
    obtain ⟨-, -, -, -, h1, -⟩ := grp k
    rw [← hmul, e1, h1]
  have hX' : adj X = -X := hX
  show adj _ = -_
  have a4 : (ν' * ν) • (1 : M4 k) = 1 := by
    rw [a1, a2, smul_mul_assoc, mul_smul_comm, e1, smul_smul] at a3
    exact a3
  rw [hmul, hmul, hX', a1, a2]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, mul_neg, smul_neg, mul_assoc]
  rw [← one_mul (r g * (X * r g⁻¹)), ← smul_mul_assoc, mul_comm ν ν', a4]
def adSp (r : Γ →* M4 k) (h : ∀ g, ∃ ν, IsGSp ν (r g)) : Representation k Γ (sp4 k) where
  toFun s :=
    { toFun := fun Y => ⟨r s * Y.1 * r s⁻¹, adjoint_mem_sp4 h s Y.2⟩
      map_add' := fun Y Y' => Subtype.ext (by simp [mul_add, add_mul])
      map_smul' := fun c Y => Subtype.ext (by simp) }
  map_one' := LinearMap.ext fun Y => Subtype.ext (by simp)
  map_mul' s t := LinearMap.ext fun Y => Subtype.ext (by simp [mul_assoc])
def bor (n : M4 k) : Submodule k (sp4 k) where
  carrier := {X | IsUp (adj n * X.1 * n)}
  add_mem' {X Y} hX hY i j h := by
    rw [Submodule.coe_add, mul_add, add_mul, Matrix.add_apply, hX i j h, hY i j h, add_zero]
  zero_mem' i j _ := by simp
  smul_mem' c X hX i j h := by
    rw [Submodule.coe_smul, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, hX i j h, smul_zero]
def nil (n : M4 k) : Submodule k (sp4 k) where
  carrier := {X | ∀ i j, i ≤ j → (adj n * X.1 * n) i j = 0}
  add_mem' {X Y} hX hY i j h := by
    rw [Submodule.coe_add, mul_add, add_mul, Matrix.add_apply, hX i j h, hY i j h, add_zero]
  zero_mem' i j _ := by simp
  smul_mem' c X hX i j h := by
    rw [Submodule.coe_smul, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, hX i j h, smul_zero]
variable (k) in

def tor : Submodule k (sp4 k) where
  carrier := {X | X.1.IsDiag}
  add_mem' hX hY := hX.add hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' c _ hX := hX.smul c
end Ad
section Cone
variable {k G W V : Type} [CommRing k] [Group G] [TopologicalSpace G] [AddCommGroup W] [Module k W]
  {Gv : V → Type} [∀ v, Group (Gv v)]
def TanC (loc : ∀ v, Gv v →* G) (ρ : Representation k G W) (b n : V → Submodule k W) (g0 : G) (t : Submodule k W) :
    Submodule k ((G → W) × (V → W)) :=
  Fr.Z1C loc ρ b ⊓ Submodule.prod (t.comap (LinearMap.proj g0)) (Submodule.pi Set.univ n)
end Cone
section Weak
variable {Γ V : Type} [Group Γ] {Gv : V → Type} [∀ v, Group (Gv v)] (loc : ∀ v, Gv v →* Γ)
structure WP {R : Type} [CommRing R] (ν : Γ → R) (r : Γ →* M4 R) (n : V → M4 R) : Prop where
  mult : ∀ g, IsGSp (ν g) (r g)
  sp : ∀ v, IsGSp 1 (n v)
  flag : ∀ v s, IsUp (adj (n v) * r (loc v s) * n v)
variable [TopologicalSpace Γ] [∀ v, TopologicalSpace (Gv v)] {Λ : Type} [CommRing Λ] (ν : Γ →* Λˣ)
  {R : Type} [CommRing R] [Algebra Λ R] (r : Γ →* M4 R) (n : V → M4 R)
  {A : Type} [CommRing A] [Algebra Λ A] [IsLocalRing A] (p : A →ₐ[Λ] R)
def WLift : Prop :=
  ∃ (r' : Γ →* M4 A) (n' : V → M4 A), WP loc (fun g => algebraMap Λ A (ν g)) r' n' ∧
    (∀ i j, AdicCont (maximalIdeal A) fun g => r' g i j) ∧ (∀ g, (r' g).map p = r g) ∧ ∀ v, (n' v).map p = n v
structure SL where
  rt : Γ → M4 A
  rt_cont : ∀ i j, AdicCont (maximalIdeal A) fun g => rt g i j
  rt_mult : ∀ g, IsGSp (algebraMap Λ A (ν g)) (rt g)
  rt_map : ∀ g, (rt g).map p = r g
  nt : V → M4 A
  nt_sp : ∀ v, IsGSp 1 (nt v)
  nt_map : ∀ v, (nt v).map p = n v
  t : ∀ v, Gv v → M4 A
  t_cont : ∀ v i j, AdicCont (maximalIdeal A) fun s => t v s i j
  t_mult : ∀ v s, IsGSp (algebraMap Λ A (ν (loc v s))) (t v s)
  t_up : ∀ v s, IsUp (t v s)
  t_map : ∀ v s, (t v s).map p = adj (n v) * r (loc v s) * n v
variable {loc ν r n p}
def SL.om (D : SL loc ν r n p) (s t : Γ) : M4 A := D.rt s * D.rt t - D.rt (s * t)
def SL.de (D : SL loc ν r n p) (v : V) (s : Gv v) : M4 A := D.rt (loc v s) - D.nt v * D.t v s * adj (D.nt v)
end Weak
def Obs (Λ : Type) [CommRing Λ] [IsLocalRing Λ] (R : Type) [CommRing R] [Algebra Λ R] (V : Type) [AddCommGroup V]
    [Module (ResidueField Λ) V]
    (Q : ∀ (A' : Type) [CommRing A'] [Algebra Λ A'] [IsCO Λ A'], (A' →ₐ[Λ] R) → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra Λ A] [IsCO Λ A] (p : A →ₐ[Λ] R), Function.Surjective p →
    maximalIdeal A * RingHom.ker p = ⊥ →
    ∀ (κ : Type) [Fintype κ] (ε : κ → A), RingHom.ker p = Ideal.span (Set.range ε) →
      (∀ c : κ → Λ, ∑ u, c u • ε u = 0 → ∀ u, c u ∈ maximalIdeal Λ) →
      ∃ o : κ → V, ∀ c : κ → Λ, ∑ u, residue Λ (c u) • o u = 0 →
        ∀ (A' : Type) [CommRing A'] [Algebra Λ A'] [IsCO Λ A'] (p' : A →ₐ[Λ] A') (p'' : A' →ₐ[Λ] R) (η : A'),
          Function.Surjective p' → p''.comp p' = p → (∀ x ∈ maximalIdeal A', x * η = 0) → p'' η = 0 →
          (∀ u, p' (ε u) = c u • η) → Q A' p''
def HasPres (Λ R : Type) [CommRing Λ] [CommRing R] [Algebra Λ R] (a b : ℕ) : Prop :=
  ∃ (π : MvPowerSeries (Fin a) Λ →ₐ[Λ] R) (f : Fin b → MvPowerSeries (Fin a) Λ), Function.Surjective π ∧
    RingHom.ker π = Ideal.span (Set.range f)
def MuGen {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (H : Subgroup Γ) (M : Set Γ) (ζ : Γ) : Prop :=
  ζ ∈ M ∧ ∀ s ∈ M, ∃ n : ℕ, s * (ζ ^ n)⁻¹ ∈ (⁅H, H⁆ : Subgroup Γ).topologicalClosure
end UpperTheory.V.Ws
end


