-- Prove2me | Definitions.hex_76.hex_fc.Def_Formalism_LocalToGlobal_ProjectiveLattices_AdelicContinuousOfUniform
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_AdelicContinuousOfUniform
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:34:33.688146+00:00
-- url     : https://prove2.me/theorems/76fc67c2-d87c-5b78-8eea-d6b806d78ae2
-- title:
--   Adelic Continuous Of Uniform
-- statement:
--   Definitions and structural lemmas for Adelic Continuous Of Uniform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/AdelicContinuousOfUniform.lean

import Definitions.hex_7b.hex_37.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadLeaves
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_13.hex_9f.Thm_Formalism_L2_Pj_ppx_le_cov
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
namespace Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section BC
theorem bcSp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spMap g ≫ spMap f = spMap (g.comp f) := by
  unfold spMap
  rw [← Spec.map_comp]
  rfl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
def bcPm {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X) : Gx (spMap ψ ≫ x) ⟶ Gx x :=
  pullback.lift (pullback.fst (Over.mk (spMap ψ ≫ x)).hom Xo.univ.t.G.hom ≫ spMap ψ)
    (pullback.snd (Over.mk (spMap ψ ≫ x)).hom Xo.univ.t.G.hom)
    (by rw [Category.assoc]; exact pullback.condition)
theorem bcPm_snd {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X) :
    bcPm ψ x ≫ (snd (Over.mk x) Xo.univ.t.G).left = (snd (Over.mk (spMap ψ ≫ x)) Xo.univ.t.G).left := by
  rw [Over.snd_left, Over.snd_left]
  exact pullback.lift_snd _ _ _
theorem appLE_comp_pullback {A B C : Scheme.{0}} (P : A ⟶ B) (q : B ⟶ C) (q' : A ⟶ C) (hq : P ≫ q = q') (W : C.Opens)
    (V1 : B.Opens) (V2 : A.Opens) (h1 : V1 ≤ q ⁻¹ᵁ W) (h2 : V2 ≤ P ⁻¹ᵁ V1) (h3 : V2 ≤ q' ⁻¹ᵁ W) (u : Γ(C, W)) :
    (P.appLE V1 V2 h2).hom ((q.appLE W V1 h1).hom u) = (q'.appLE W V2 h3).hom u := by
  subst hq
  rw [← CommRingCat.comp_apply]
  first
    | rw [Scheme.Hom.appLE_comp_appLE]
    | rw [Scheme.appLE_comp_appLE]
theorem ppxG {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X) (i j : Fin 1 → Xo.univ.t.PP.L.ι) :
    (((PPx x).g i j : Γ(Gx x, (PPx x).U i ⊓ (PPx x).U j))) =
      ((snd (Over.mk x) Xo.univ.t.G).left.appLE (Xo.univ.t.PP.L.U (i 0) ⊓ Xo.univ.t.PP.L.U (j 0))
        ((PPx x).U i ⊓ (PPx x).U j)
        (fun p hp => ⟨Set.mem_iInter.1 hp.1 0, Set.mem_iInter.1 hp.2 0⟩)).hom
        (Xo.univ.t.PP.L.g (i 0) (j 0) : Γ(Xo.univ.t.G.left, _)) := by
  simp only [PPx, ReciprocityTheory.ChartRestriction.G.Out.LPow, LB.LinComb, Fin.prod_univ_one, zpow_one]
  rfl
def bcS {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) (x : Sp S ⟶ Xo.X) (s : LB.Sec (PPx x)) :
    LB.Sec (PPx (spMap ψ ≫ x)) where
  f i := ((bcPm ψ x).appLE _ _ (ppx_le_cov (bcPm ψ x) (bcPm_snd ψ x) i)).hom (s.f i)
  compat i j := by
    have hi := ppx_le_cov (bcPm ψ x) (bcPm_snd ψ x) i
    have hj := ppx_le_cov (bcPm ψ x) (bcPm_snd ψ x) j
    have hij : (PPx (spMap ψ ≫ x)).U i ⊓ (PPx (spMap ψ ≫ x)).U j ≤
        bcPm ψ x ⁻¹ᵁ ((PPx x).U i ⊓ (PPx x).U j) := fun p hp => ⟨hi hp.1, hj hp.2⟩
    have e := congrArg ((bcPm ψ x).appLE _ _ hij).hom (s.compat i j)
    rw [map_mul] at e
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      Scheme.Hom.map_appLE] at e
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map, Scheme.Hom.appLE_map]
    rw [e]
    congr 1
    refine (congrArg (fun w => ((bcPm ψ x).appLE _ _ hij).hom w) (ppxG x i j)).trans
      (Eq.trans ?_ (ppxG (spMap ψ ≫ x) i j).symm)
    exact appLE_comp_pullback _ _ _ (bcPm_snd ψ x) _ _ _ _ _ _ _
theorem bcTan {S T : Type} [CommRing S] [CommRing T] (ψ : S →+* T) {x : Sp S ⟶ Xo.X}
    {v : Sp (DualNumber S) ⟶ Xo.univ.t.G.left} (h : IsTanAt x v) :
    IsTanAt (spMap ψ ≫ x) (spMap (dualMap ψ) ≫ v) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, h1, ← Category.assoc, ← Category.assoc, bcSp, bcSp]
    congr 2
    ext a <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
  · rw [← Category.assoc, bcSp]
    have e : (TrivSqZeroExt.fstHom T T T).toRingHom.comp (dualMap ψ) =
        ψ.comp (TrivSqZeroExt.fstHom S S S).toRingHom :=
      RingHom.ext fun a => by simp [dualMap]
    rw [e, ← bcSp, Category.assoc, h2]
    first
      | exact congrArg CommaMorphism.left (comp_one (Over.homMk (U := Over.mk (spMap ψ ≫ x)) (V := Over.mk x) (spMap ψ) rfl) : _)
      | exact congrArg CommaMorphism.left (Hom.comp_one (Over.homMk (U := Over.mk (spMap ψ ≫ x)) (V := Over.mk x) (spMap ψ) rfl) : _)
      | exact congrArg CommaMorphism.left (MonObj.comp_one (Over.homMk (U := Over.mk (spMap ψ ≫ x)) (V := Over.mk x) (spMap ψ) rfl) : _)
      | exact congrArg CommaMorphism.left (Mon_Class.comp_one (Over.homMk (U := Over.mk (spMap ψ ≫ x)) (V := Over.mk x) (spMap ψ) rfl) : _)
      | simp [Hom.one_def]
theorem bcEig {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T] (ψ : S →ₐ[c.F] T)
    (τ : E →+* ℂ) {v : Sp (DualNumber S) ⟶ Xo.univ.t.G.left} (h : IsEigAt c τ v) :
    IsEigAt c τ (spMap (dualMap ψ.toRingHom) ≫ v) := by
  intro a
  rw [Category.assoc, h a, ← Category.assoc, ← Category.assoc, bcSp, bcSp]
  congr 2
  refine RingHom.ext fun d => TrivSqZeroExt.ext ?_ ?_ <;>
    simp [dualMap, epsMul, TrivSqZeroExt.algebraMap_eq_inl, smul_eq_mul, map_mul, AlgHom.commutes]
theorem bcOver {S T : Type} [CommRing S] [Algebra c.F S] [CommRing T] [Algebra c.F T] (ψ : S →ₐ[c.F] T)
    {x : Sp S ⟶ Xo.X} (h : x ≫ Xo.s = sOf c S) : (spMap ψ.toRingHom ≫ x) ≫ Xo.s = sOf c T := by
  rw [Category.assoc, h]
  unfold sOf
  rw [bcSp]
  congr 1
  ext a
  simp
variable (Xo c) in

def BasBC (σ : c.F →+* ℂ) : Prop :=
  ∀ (p : TRing c.F) (y : FrPt Xo c p.R) (ψ : p.R →ₐ[c.F] CAt σ) (τ : E →+* ℂ)
    (w : Sp (DualNumber (CAt σ)) ⟶ Xo.univ.t.G.left),
    IsTanAt (spMap ψ.toRingHom ≫ y.x) w → IsEigAt c τ w →
      ∃! a : Fin (Dw.mult τ) → CAt σ,
        IsCombAt (spMap ψ.toRingHom ≫ y.x) (fun i => spMap (dualMap ψ.toRingHom) ≫ y.u τ i) a w
variable (Xo c) in

def GenBC (σ : c.F →+* ℂ) : Prop :=
  ∀ (p : TRing c.F) (y : FrPt Xo c p.R) (ψ : p.R →ₐ[c.F] CAt σ) (s' : LB.Sec (PPx (spMap ψ.toRingHom ≫ y.x))),
    ∃! a : CAt σ, ∀ i, s'.f i = scal (spMap ψ.toRingHom ≫ y.x) a i * (bcS ψ.toRingHom y.x y.s).f i
def bcPt {σ : c.F →+* ℂ} (hB : BasBC Xo c σ) (hG : GenBC Xo c σ) (p : TRing c.F) (y : FrPt Xo c p.R)
    (ψ : p.R →ₐ[c.F] CAt σ) : FrPt Xo c (CAt σ) where
  x := spMap ψ.toRingHom ≫ y.x
  x_over := bcOver ψ y.x_over
  u τ i := spMap (dualMap ψ.toRingHom) ≫ y.u τ i
  tan τ i := bcTan ψ.toRingHom (y.tan τ i)
  eig τ i := bcEig ψ τ (y.eig τ i)
  basis τ w hw he := hB p y ψ τ w hw he
  s := bcS ψ.toRingHom y.x y.s
  gen s' := hG p y ψ s'
end BC
section Loc
variable {D : D7} {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {Comp : Type}
def LocSplit (V : HSp D) (Kf : Subgroup (GA D V)) : Prop :=
  ∀ g₀ : GA D V, ∃ N ∈ 𝓝 g₀, ∃ a : GA D V → GA D V, ContinuousOn a N ∧ a g₀ = 1 ∧
    ∀ g ∈ N, a g ∈ GinfC V ∧ ∃ k ∈ Kf, g = g₀ * a g * k
def ArchCont (V : HSp D) {X : Comp → Data E r}
    (th : ∀ k, (X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) : Prop :=
  ∀ k τ, Continuous (archM V (th k τ))
def locFr (V : HSp D) {X : Comp → Data E r} (dict : GA D V → Σ k, Frame (X k).Ψ r)
    (th : ∀ k, (X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (hr : V.rank = r)
    (x0 : ∀ k, Frame (X k).Ψ r) (a : GA D V → GA D V) (g₀ g : GA D V) : Frame (X (dict g₀).1).Ψ r :=
  rmul (dict g₀).2 (archMat V th hr x0 (a g) (dict g₀).1)
end Loc
end Formalism.L2.Pj


