-- Prove2me | Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T04:37:04.279134+00:00
-- url     : https://prove2.me/theorems/761966ff-16e6-56c9-a986-efc38e02da4c
-- title:
--   Nonempty Equiv Multi Prod One
-- statement:
--   Definitions and structural lemmas for Nonempty Equiv Multi Prod One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NonemptyEquivMultiProdOne.lean

import Mathlib
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_18.hex_30.Thm_Formalism_DivisionValues_Rb_tw_tw
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_LocGL_clTwist_clTwist
import Theorems.hex_92.hex_8b.Thm_GlobalTheory_LocGL_clTwist_one
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_SmGL_IrrRep_nonempty_equiv_rep
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_SmGL_absPow_add
import Theorems.hex_cd.hex_bc.Thm_GlobalTheory_SmGL_det_eq_one_of_mem_unipRad
import Theorems.hex_f4.hex_24.Thm_GlobalTheory_SmGL_isCuspidal_detRep_one
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_64.hex_05.Thm_GlobalTheory_SmGL_isSmooth_twist
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_5c.hex_c9.Thm_GlobalTheory_SmGL_mem_unipRad
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory.Parabolic (Embeds isIrreducible_of_equiv mem_fixed)
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
section Invariance
variable {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]
def parIndEquiv (e : (Σ a, m a) ≃ n) {ρ : Representation ℂ (Levi k m) V} {σ : Representation ℂ (Levi k m) W}
    (φ : ρ.Equiv σ) : (parInd e ρ).Equiv (parInd e σ) :=
  equivOfBijective (parIndMap e φ.toIntertwiningMap) (Function.bijective_iff_has_inverse.2
    ⟨parIndMap e φ.symm.toIntertwiningMap,
      fun f => Subtype.ext (Subtype.ext (funext fun x => φ.symm_apply_apply (f.1.1 x))),
      fun f => Subtype.ext (Subtype.ext (funext fun x => φ.apply_symm_apply (f.1.1 x)))⟩)
def multiProdEquiv (e : (Σ a, m a) ≃ n) {X Y : α → Type} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
    [∀ a, AddCommGroup (Y a)] [∀ a, Module ℂ (Y a)] {π : ∀ a, Representation ℂ (GL (m a) k) (X a)}
    {σ : ∀ a, Representation ℂ (GL (m a) k) (Y a)} (φ : ∀ a, (π a).Equiv (σ a)) :
    (multiProd e π).Equiv (multiProd e σ) :=
  parIndEquiv e (piTensorEquiv φ)
theorem twKer_le_comap_intertwining {G : Type} [Group G] {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y]
    [Module ℂ Y] {ρ : Representation ℂ G X} {τ : Representation ℂ G Y} (f : ρ.IntertwiningMap τ) (N : Subgroup G) :
    twKer ρ N 1 ≤ (twKer τ N 1).comap f.toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  refine Submodule.subset_span ⟨u, f v, ?_⟩
  simp [Representation.IntertwiningMap.isIntertwining _ _ f]
theorem isCuspidal_of_equiv {π : Representation ℂ (GL n k) V} {σ : Representation ℂ (GL n k) W} (φ : π.Equiv σ)
    (h : IsCuspidal π) : IsCuspidal σ := by
  refine ⟨fun w => ?_, fun s d e hne => ?_⟩
  · have key : ∀ g, φ.symm (σ g w) = π g (φ.symm w) := fun g =>
      Representation.IntertwiningMap.isIntertwining _ _ φ.symm.toIntertwiningMap g w
    have hset : {g : GL n k | σ g w = w} = {g | π g (φ.symm w) = φ.symm w} := by
      ext g
      simp only [Set.mem_setOf_eq]
      constructor
      · intro hg
        rw [← key, hg]
      · intro hg
        apply EquivLike.injective φ.symm
        rw [key, hg]
    rw [hset]
    exact h.1 _
  · have h2 : twKer π (unipRad k e) 1 = ⊤ := Submodule.Quotient.subsingleton_iff.1 (h.2 s d e hne)
    refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun w _ => ?_)
    have hw := twKer_le_comap_intertwining φ.toIntertwiningMap (unipRad k e) (h2 ▸ Submodule.mem_top : φ.symm w ∈ twKer π (unipRad k e) 1)
    rw [Submodule.mem_comap] at hw
    simpa using hw
theorem isCuspidal_twist {π : Representation ℂ (GL n k) V} (h : IsCuspidal π) {χ : kˣ →* ℂˣ} (hχ : IsSmoothChar χ) :
    IsCuspidal (twist π (detChar n χ)) := by
  refine ⟨isSmooth_twist h.1 hχ.detChar, fun s d e hne => ?_⟩
  have h2 : twKer π (unipRad k e) 1 = ⊤ := Submodule.Quotient.subsingleton_iff.1 (h.2 s d e hne)
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 ?_)
  rw [← h2]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u, v, rfl⟩
  refine Submodule.subset_span ⟨u, v, ?_⟩
  simp [twist_apply, detChar_apply, det_eq_one_of_mem_unipRad k u.2]
theorem isSmoothChar_absPow (s : ℂ) : IsSmoothChar (absPow k s) := isSmoothChar_of_isUnram (isUnram_absPow k s)
end Invariance
variable (k) in

abbrev IrrGL : Type 1 := Σ n : ℕ, IrrCl (GL (Fin n) k)
namespace IrrGL
abbrev rep (x : IrrGL k) : Representation ℂ (GL (Fin x.1) k) x.2.rep.V := x.2.rep.ρ
def of {N : ℕ} (π : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth π) (hi : π.IsIrreducible) : IrrGL k :=
  ⟨N, (⟨V, π, hs, hi⟩ : IrrRep _).cl⟩
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in

@[simp] theorem of_rep (x : IrrGL k) : of x.rep x.2.rep.smooth x.2.rep.irr = x := Sigma.ext rfl (heq_of_eq (IrrCl.cl_rep _))
def equivOf {N : ℕ} (π : Representation ℂ (GL (Fin N) k) V) (hs : IsSmooth π) (hi : π.IsIrreducible) :
    π.Equiv (of π hs hi).rep := equivRep ⟨V, π, hs, hi⟩
def tw (x : IrrGL k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : IrrGL k :=
  ⟨x.1, clTwist x.2 (detChar _ χ) hχ.detChar⟩
def nu (x : IrrGL k) (s : ℂ) : IrrGL k := x.tw (absPow k s) (isSmoothChar_absPow s)
def ofChar (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : IrrGL k := ⟨1, (IrrRep.det (Fin 1) χ hχ).cl⟩
def IsCusp (x : IrrGL k) : Prop := 0 < x.1 ∧ IsCuspidal x.rep
def Inert (x y : IrrGL k) : Prop := ∃ (μ : kˣ →* ℂˣ) (hμ : IsUnram μ), y = x.tw μ (isSmoothChar_of_isUnram hμ)
def IsUnramChar (x : IrrGL k) : Prop := ∃ (μ : kˣ →* ℂˣ) (hμ : IsUnram μ), x = ofChar μ (isSmoothChar_of_isUnram hμ)
@[simp] theorem tw_fst (x : IrrGL k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : (x.tw χ hχ).1 = x.1 := rfl
@[simp] theorem nu_fst (x : IrrGL k) (s : ℂ) : (x.nu s).1 = x.1 := rfl
def twEquiv (x : IrrGL k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    (twist x.rep (detChar _ χ)).Equiv (x.tw χ hχ).rep := equivRep (irrTwist x.2.rep _ hχ.detChar)
theorem clTwist_congr {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (c : IrrCl G)
    {χ ψ : G →* ℂˣ} (h : χ = ψ) (hχ : IsSmoothChar χ) (hψ : IsSmoothChar ψ) : clTwist c χ hχ = clTwist c ψ hψ := by
  subst h
  rfl
theorem detChar_mul' (m : Type) [Fintype m] [DecidableEq m] (χ ψ : kˣ →* ℂˣ) :
    detChar m (χ * ψ) = detChar m χ * detChar m ψ := by
  ext g
  simp [detChar_apply]
theorem tw_tw (x : IrrGL k) (χ ψ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) (hψ : IsSmoothChar ψ) :
    (x.tw χ hχ).tw ψ hψ = x.tw (χ * ψ) (hχ.mul hψ) := by
  obtain ⟨N, c⟩ := x
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact (clTwist_clTwist _ _ _ _ _).trans (clTwist_congr _ (detChar_mul' _ χ ψ).symm _ _)
theorem tw_one (x : IrrGL k) (h : IsSmoothChar (1 : kˣ →* ℂˣ)) : x.tw 1 h = x := by
  refine Sigma.ext rfl (heq_of_eq ?_)
  show clTwist x.2 _ _ = x.2
  have h1 : detChar (Fin x.1) (1 : kˣ →* ℂˣ) = 1 := by
    ext g
    simp [detChar_apply]
  exact (clTwist_congr _ h1 _ isSmoothChar_one).trans (clTwist_one _ _)
theorem tw_congr' (x : IrrGL k) {χ ψ : kˣ →* ℂˣ} (h : χ = ψ) (hχ : IsSmoothChar χ) (hψ : IsSmoothChar ψ) :
    x.tw χ hχ = x.tw ψ hψ := by
  subst h
  rfl
@[simp] theorem nu_nu (x : IrrGL k) (s t : ℂ) : (x.nu s).nu t = x.nu (s + t) := by
  show (x.tw _ _).tw _ _ = x.tw _ _
  rw [tw_tw]
  exact tw_congr' _ (absPow_add k s t).symm _ _
@[simp] theorem nu_zero (x : IrrGL k) : x.nu 0 = x := (tw_congr' x (absPow_zero k) _ isSmoothChar_one).trans (tw_one x _)
theorem IsCusp.tw {x : IrrGL k} (h : x.IsCusp) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : (x.tw χ hχ).IsCusp := ⟨h.1, isCuspidal_of_equiv (x.twEquiv χ hχ) (isCuspidal_twist h.2 hχ)⟩
theorem IsCusp.nu {x : IrrGL k} (h : x.IsCusp) (s : ℂ) : (x.nu s).IsCusp := h.tw _ _
theorem isCusp_ofChar (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : (ofChar χ hχ).IsCusp := ⟨one_pos, isCuspidal_of_equiv (IrrRep.nonempty_equiv_rep (IrrRep.det (Fin 1) χ hχ)).some.symm
  (isCuspidal_detRep_one hχ)⟩
end IrrGL
def prodIrr {h N : ℕ} (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N) :
    Representation ℂ (GL (Fin N) k) (IndSp (stdBlocks (fun a => (x a).1) hd) (piTensor fun a => (x a).rep)) :=
  multiProd (stdBlocks (fun a => (x a).1) hd) fun a => (x a).rep
def prodIrrEquiv {h N : ℕ} {d : Fin h → ℕ} (hd : ∑ a, d a = N) {X : Fin h → Type} [∀ a, AddCommGroup (X a)]
    [∀ a, Module ℂ (X a)] (π : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)) (hs : ∀ a, IsSmooth (π a))
    (hi : ∀ a, (π a).IsIrreducible) :
    (multiProd (stdBlocks d hd) π).Equiv (prodIrr (fun a => IrrGL.of (π a) (hs a) (hi a)) hd) :=
  multiProdEquiv _ fun a => IrrGL.equivOf (π a) (hs a) (hi a)
def HasSupport {n : Type} [Fintype n] [DecidableEq n] (π : Representation ℂ (GL n k) V) (s : Multiset (IrrGL k)) : Prop :=
  ∃ (h : ℕ) (x : Fin h → IrrGL k), Finset.univ.val.map x = s ∧ IsCuspSupport π (fun a => (x a).1) fun a => (x a).rep
section Support
variable {n : Type} [Fintype n] [DecidableEq n] {π : Representation ℂ (GL n k) V} {s : Multiset (IrrGL k)}
end Support
end GlobalTheory.LocGL
namespace GlobalTheory.SmGL.Segment
open GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def first (Δ : Segment k) : IrrGL k := ⟨Δ.d, Δ.start⟩
theorem isCusp_first (Δ : Segment k) : Δ.first.IsCusp := by
  obtain ⟨σ, hσ, hc⟩ := Δ.cusp
  exact ⟨Δ.d_pos, isCuspidal_of_equiv (cl_eq_iff_rep.1 hσ).some hc⟩
def ofFirst (ρ : IrrGL k) (hρ : ρ.IsCusp) (l : ℕ) (hl : 0 < l) : Segment k :=
  ⟨ρ.1, hρ.1, ρ.2, ⟨ρ.2.rep, ρ.2.cl_rep, hρ.2⟩, l, hl⟩
@[simp] theorem first_ofFirst (ρ : IrrGL k) (hρ : ρ.IsCusp) (l : ℕ) (hl : 0 < l) : (ofFirst ρ hρ l hl).first = ρ := rfl
@[simp] theorem len_ofFirst (ρ : IrrGL k) (hρ : ρ.IsCusp) (l : ℕ) (hl : 0 < l) : (ofFirst ρ hρ l hl).len = l := rfl
def single (ρ : IrrGL k) (hρ : ρ.IsCusp) : Segment k := ofFirst ρ hρ 1 one_pos
def icc (ρ : IrrGL k) (hρ : ρ.IsCusp) (c d : ℤ) (h : c ≤ d) : Segment k :=
  ofFirst (ρ.nu c) (hρ.nu c) (d - c + 1).toNat (by omega)
def term (Δ : Segment k) (a : Fin Δ.len) : IrrGL k := Δ.first.nu (a : ℕ)
def carrier (Δ : Segment k) : Set (IrrGL k) := Set.range Δ.term
def ms (Δ : Segment k) : Multiset (IrrGL k) := Finset.univ.val.map Δ.term
def deg (Δ : Segment k) : ℕ := Δ.len * Δ.d
def tw (Δ : Segment k) (χ : kˣ →* ℂˣ) (hχ : IsSmoothChar χ) : Segment k :=
  ofFirst (Δ.first.tw χ hχ) (Δ.isCusp_first.tw χ hχ) Δ.len Δ.len_pos
def nu (Δ : Segment k) (s : ℂ) : Segment k := Δ.tw (absPow k s) (isSmoothChar_absPow s)
def Linked (Δ Δ' : Segment k) : Prop :=
  (∃ Γ : Segment k, Γ.carrier = Δ.carrier ∪ Δ'.carrier) ∧ ¬ Δ.carrier ⊆ Δ'.carrier ∧ ¬ Δ'.carrier ⊆ Δ.carrier
def Precedes (Δ Δ' : Segment k) : Prop := Linked Δ Δ' ∧ ∃ j : ℕ, 0 < j ∧ Δ'.first = Δ.first.nu j
@[simp] theorem card_ms (Δ : Segment k) : Δ.ms.card = Δ.len := by
  simp [Segment.ms]
@[simp] theorem carrier_single (ρ : IrrGL k) (hρ : ρ.IsCusp) : (single ρ hρ).carrier = {ρ} := by
  show Set.range (fun a : Fin 1 => ρ.nu ((a : ℕ) : ℂ)) = {ρ}
  rw [Set.range_unique]
  simp
@[simp] theorem ms_single (ρ : IrrGL k) (hρ : ρ.IsCusp) : (single ρ hρ).ms = {ρ} := by
  show Finset.univ.val.map (fun a : Fin 1 => ρ.nu ((a : ℕ) : ℂ)) = {ρ}
  simp
end GlobalTheory.SmGL.Segment
namespace GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N h : ℕ}
def msupp (𝔪 : Multiset (Segment k)) : Multiset (IrrGL k) := 𝔪.bind Segment.ms
def Unlinked (𝔪 𝔫 : Multiset (Segment k)) : Prop := ∀ Δ ∈ 𝔪, ∀ Δ' ∈ 𝔫, ¬ Δ.Linked Δ'
def TotallyUnlinked (𝔪 : Multiset (Segment k)) : Prop := Unlinked 𝔪 𝔪
def IsOrderedForm (Δ : Fin h → Segment k) (𝔪 : Multiset (Segment k)) : Prop :=
  Finset.univ.val.map Δ = 𝔪 ∧ ∀ i j, i < j → ¬ (Δ i).Precedes (Δ j)
def IsZSeg (Δ : Segment k) (π : Representation ℂ (GL (Fin N) k) V) : Prop :=
  ∃ hd : ∑ a, (Δ.term a).1 = N, IsSocle π (prodIrr Δ.term hd)
def IsLSeg (Δ : Segment k) (π : Representation ℂ (GL (Fin N) k) V) : Prop :=
  ∃ hd : ∑ a, (Δ.term a).1 = N, IsCosocle π (prodIrr Δ.term hd)
def ZFactors (𝔪 : Multiset (Segment k)) (x : Fin h → IrrGL k) : Prop :=
  ∃ Δ : Fin h → Segment k, IsOrderedForm Δ 𝔪 ∧ ∀ i, IsZSeg (Δ i) (x i).rep
def LFactors (𝔪 : Multiset (Segment k)) (x : Fin h → IrrGL k) : Prop :=
  ∃ Δ : Fin h → Segment k, IsOrderedForm Δ 𝔪 ∧ ∀ i, IsLSeg (Δ i) (x i).rep
def IsZ (𝔪 : Multiset (Segment k)) (π : Representation ℂ (GL (Fin N) k) V) : Prop :=
  ∃ (h : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), ZFactors 𝔪 x ∧ IsSocle π (prodIrr x hd)
def IsL (𝔪 : Multiset (Segment k)) (π : Representation ℂ (GL (Fin N) k) V) : Prop :=
  ∃ (h : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), LFactors 𝔪 x ∧ IsCosocle π (prodIrr x hd)
def spehFactor (x : IrrGL k) (d : ℕ) (i : Fin d) : IrrGL k := x.nu (((d : ℂ) - 1) / 2 - (i : ℕ))
def IsSpeh (x : IrrGL k) (d : ℕ) (π : Representation ℂ (GL (Fin N) k) V) : Prop :=
  ∃ hd : ∑ a, (spehFactor x d a).1 = N, IsCosocle π (prodIrr (spehFactor x d) hd)
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in

theorem unipB_mul_apply (u v : unipB k (Fin N)) {i j : Fin N} (hij : (j : ℕ) = i + 1) :
    ((u * v : unipB k (Fin N)) : GL (Fin N) k).val i j = (u : GL (Fin N) k).val i j + (v : GL (Fin N) k).val i j := by
  have hu := mem_unipRad.1 u.2
  have hv := mem_unipRad.1 v.2
  have lo : ∀ g : GL (Fin N) k, g ∈ parab k (points (Fin N)) → ∀ p q : Fin N, q < p →
      (g : Matrix (Fin N) (Fin N) k) p q = 0 :=
    fun g hg p q hpq => mem_parab.1 hg p q (by simpa [blk, points] using hpq)
  have di : ∀ g : GL (Fin N) k, (∀ (a : Fin N) (i j : Unit), (g : Matrix (Fin N) (Fin N) k) (points (Fin N) ⟨a, i⟩)
      (points (Fin N) ⟨a, j⟩) = (1 : Matrix Unit Unit k) i j) → ∀ p, (g : Matrix (Fin N) (Fin N) k) p p = 1 :=
    fun g hg p => by simpa using hg p () ()
  have hij' : i ≠ j := fun h => by rw [h] at hij; omega
  rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_add i j hij' fun l hl => ?_]
  · rw [di _ hu.2 i, di _ hv.2 j]
    ring
  · by_cases h1 : l < i
    · rw [lo _ hu.1 i l h1, zero_mul]
    · have h2 : (j : ℕ) < l := by
        have := Fin.val_ne_of_ne hl.1
        have := Fin.val_ne_of_ne hl.2
        rw [Fin.lt_def] at h1
        omega
      rw [lo _ hv.1 l j (Fin.lt_def.2 h2), mul_zero]
def whitChar (ψ : AddChar k Circle) (N : ℕ) : unipB k (Fin N) →* ℂˣ where
  toFun u := Circle.toUnits (ψ (∑ p : Fin N × Fin N with (p.2 : ℕ) = p.1 + 1, (u : GL (Fin N) k).val p.1 p.2))
  map_one' := by
    rw [Finset.sum_eq_zero, AddChar.map_zero_eq_one, map_one]
    intro p hp
    exact Matrix.one_apply_ne fun e => by have := (Finset.mem_filter.1 hp).2; rw [e] at this; omega
  map_mul' u v := by
    rw [← map_mul, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
    exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun p hp => unipB_mul_apply u v (Finset.mem_filter.1 hp).2))
def IsGenericFor (ψ : AddChar k Circle) (π : Representation ℂ (GL (Fin N) k) V) : Prop :=
  Nontrivial (TwJacquet π (unipB k (Fin N)) (whitChar ψ N))
def IsGeneric (π : Representation ℂ (GL (Fin N) k) V) : Prop :=
  ∃ ψ : AddChar k Circle, Continuous ψ ∧ ψ ≠ 1 ∧ IsGenericFor ψ π
section Equiv
variable {π : Representation ℂ (GL (Fin N) k) V} {σ : Representation ℂ (GL (Fin N) k) W} {Δ : Segment k}
  {𝔪 : Multiset (Segment k)}
end Equiv
def segProdEquiv (Δ : Segment k) (hd : ∑ a, (Δ.term a).1 = N) :
    (multiProd (stdBlocks (fun _ : Fin Δ.len => Δ.d) hd) (segTerm Δ.start.rep.ρ Δ.len)).Equiv (prodIrr Δ.term hd) :=
  multiProdEquiv _ fun _ => Δ.first.twEquiv _ (isSmoothChar_absPow _)
end GlobalTheory.LocGL


