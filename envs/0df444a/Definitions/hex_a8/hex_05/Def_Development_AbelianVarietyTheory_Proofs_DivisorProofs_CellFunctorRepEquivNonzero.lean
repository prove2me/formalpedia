-- Prove2me | Definitions.hex_a8.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorRepEquivNonzero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorRepEquivNonzero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:22:37.124586+00:00
-- url     : https://prove2.me/theorems/a8050e8e-f38e-5ae5-ba94-f02c175a9e81
-- title:
--   Cell Functor Rep Equiv Nonzero
-- statement:
--   Definitions and structural lemmas for Cell Functor Rep Equiv Nonzero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorRepEquivNonzero.lean

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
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
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_SmGL_SizeMatrix_nonempty_rows
import Theorems.hex_4d.hex_4f.Thm_GlobalTheory_SmGL_absPow_neg
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_cd.hex_bc.Thm_GlobalTheory_SmGL_det_eq_one_of_mem_unipRad
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_SmGL_det_parab
import Theorems.hex_6f.hex_96.Thm_GlobalTheory_SmGL_isSmoothChar_of_isUnram
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
import Theorems.hex_69.hex_68.Thm_GlobalTheory_SmGL_parInd_law
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_SmGL_relDeltaHalf_apply
import Theorems.hex_6d.hex_79.Thm_GlobalTheory_SmGL_relEmb_apply
import Theorems.hex_59.hex_19.Thm_GlobalTheory_SmGL_relJac_mk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
namespace GlobalTheory.CellDetSecond
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def valEquiv {β : Type} {n : β → ℕ} {t : ℕ} (a₀ : β) (ha₀ : n a₀ = t) (h0 : ∀ j, j ≠ a₀ → n j = 0) :
    (Σ j, Fin (n j)) ≃ Fin t where
  toFun p := ⟨p.2.val, by
    by_cases hp : p.1 = a₀
    · have h1 := p.2.2
      have h2 : n p.1 = t := hp ▸ ha₀
      omega
    · have h1 := p.2.2
      have h2 := h0 _ hp
      omega⟩
  invFun x := ⟨a₀, ⟨x.val, by have := x.2; omega⟩⟩
  left_inv p := by
    obtain ⟨a, s⟩ := p
    by_cases ha : a = a₀
    · subst ha
      rfl
    · have h1 := s.2
      have h2 := h0 _ ha
      omega
  right_inv x := rfl
theorem mem_parab_of_single {R : Type} [CommRing R] {β : Type} [LinearOrder β] {n : β → ℕ} {t : ℕ}
    (e : (Σ j, Fin (n j)) ≃ Fin t) (a₀ : β) (h0 : ∀ j, j ≠ a₀ → n j = 0) (x : GL (Fin t) R) :
    x ∈ parab R e := by
  refine mem_parab_iff.2 fun a b i j hab => ?_
  by_cases ha : a = a₀
  · have hb : b ≠ a₀ := fun e => by rw [e, ha] at hab; exact lt_irrefl _ hab
    exact absurd j.2 (by have := j.2; have := h0 b hb; omega)
  · exact absurd i.2 (by have := i.2; have := h0 a ha; omega)
theorem extTensor_detRep_apply {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    (χ ψ : kˣ →* ℂˣ) (x : GL n k × GL n' k) (v : ℂ ⊗[ℂ] ℂ) :
    extTensor (detRep n χ) (detRep n' ψ) x v =
      ((χ (Matrix.GeneralLinearGroup.det x.1) * ψ (Matrix.GeneralLinearGroup.det x.2) : ℂˣ) : ℂ) • v := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | tmul u w =>
    rw [extTensor_tmul]
    simp only [detRep, ofChar_apply, detChar_apply, Units.val_mul]
    rw [← smul_eq_mul, ← smul_eq_mul (a := ((ψ _ : ℂˣ) : ℂ)), TensorProduct.smul_tmul_smul]
  | add u w hu hw => rw [map_add, hu, hw, smul_add]
def equivOfBij {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (f : ρ.IntertwiningMap σ)
    (hf : Function.Bijective f) : ρ.Equiv σ :=
  Representation.Equiv.mk (LinearEquiv.ofBijective f.toLinearMap hf) f.isIntertwining'
theorem card_two_false' (a b : Type) [Fintype a] [Fintype b] :
    Fintype.card (Two a b false) = Fintype.card a := rfl
theorem card_two_true' (a b : Type) [Fintype a] [Fintype b] :
    Fintype.card (Two a b true) = Fintype.card b := rfl
def sizeSecond (u v : ℕ) : SizeMatrix (Two (Fin (u + 1)) (Fin v)) (Two (Fin (u + v)) (Fin 1)) :=
  ⟨fun i j => cond i (cond j 0 v) (cond j 1 u), by
    refine ⟨fun i => ?_, fun j => ?_⟩
    · cases i <;> simp [Fintype.sum_bool, card_two_false', card_two_true'] <;> omega
    · cases j <;> simp [Fintype.sum_bool, card_two_false', card_two_true'] <;> omega⟩
def colFalse (u v : ℕ) : (Σ i, Fin ((sizeSecond u v).1 i false)) ≃ Fin (u + v) :=
  (Equiv.sigmaCongrRight (β₂ := Two (Fin u) (Fin v)) fun i => match i with
    | false => Equiv.refl (Fin u)
    | true => Equiv.refl (Fin v)).trans (two (stdSum rfl))
def colEq (u v : ℕ) : ∀ j, (Σ i, Fin ((sizeSecond u v).1 i j)) ≃ Two (Fin (u + v)) (Fin 1) j
  | false => colFalse u v
  | true => valEquiv (n := fun i => (sizeSecond u v).1 i true) false rfl
      (fun i hi => by cases i <;> simp_all [sizeSecond])
def rowEq (u v : ℕ) : ∀ i, (Σ j, Fin ((sizeSecond u v).1 i j)) ≃ Two (Fin (u + 1)) (Fin v) i :=
  (sizeSecond u v).nonempty_rows.some
theorem blk_colFalse (u v : ℕ) (x : Fin (u + v)) :
    blk (colFalse u v) x = blk (two (stdSum (rfl : u + v = u + v))) x := by
  simp only [blk, colFalse, Equiv.symm_trans_apply]
  rcases (two (stdSum (rfl : u + v = u + v))).symm x with ⟨a, y⟩
  rfl
theorem mem_relParab_colEq {u v : ℕ} (x : Levi k (Two (Fin (u + v)) (Fin 1))) :
    x ∈ relParab k (colEq u v) ↔ x false ∈ parab k (two (stdSum (rfl : u + v = u + v))) := by
  constructor
  · intro h
    have h1 : x false ∈ parab k (colFalse u v) := h false trivial
    refine mem_parab.2 fun i j hij => mem_parab.1 h1 i j ?_
    rwa [blk_colFalse, blk_colFalse]
  · intro h j _
    cases j
    · refine mem_parab.2 fun i i' hij => mem_parab.1 h i i' ?_
      rwa [← blk_colFalse, ← blk_colFalse]
    · exact mem_parab_of_single _ false (fun i hi => by cases i <;> simp_all [sizeSecond]) _
theorem relProj_colEq_ff {u v : ℕ} (p : relParab k (colEq u v)) :
    (relProj k (colEq u v) p false false : GL (Fin u) k) =
      leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ false := by
  ext a b; rfl
theorem relProj_colEq_ft {u v : ℕ} (p : relParab k (colEq u v)) :
    (relProj k (colEq u v) p false true : GL (Fin v) k) =
      leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ true := by
  ext a b; rfl
theorem det_relProj_tf {u v : ℕ} (p : relParab k (colEq u v)) :
    GeneralLinearGroup.det (relProj k (colEq u v) p true false : GL (Fin 1) k) =
      GeneralLinearGroup.det (p.1 true) := by
  have h := det_parab k (colEq u v true) ⟨p.1 true, p.2 true trivial⟩
  rw [h, Fintype.prod_bool]
  have h0 : GeneralLinearGroup.det (leviProj k (colEq u v true) ⟨p.1 true, p.2 true trivial⟩ true) = 1 := by
    haveI : IsEmpty (Fin ((sizeSecond u v).1 true true)) := ⟨fun x => Fin.elim0 x⟩
    ext
    simp [Matrix.det_isEmpty]
  rw [h0, one_mul]
  rfl
abbrev rhoM (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) :
    Representation ℂ (Levi k (Two (Fin (u + 1)) (Fin v))) (ℂ ⊗[ℂ] ℂ) :=
  (extTensor (detRep (Fin (u + 1)) χ₁) (detRep (Fin v) χ₂)).comp
    (leviTwo k (Fin (u + 1)) (Fin v)).symm.toMonoidHom
theorem rhoM_apply (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (y : Levi k (Two (Fin (u + 1)) (Fin v)))
    (w : ℂ ⊗[ℂ] ℂ) :
    rhoM χ₁ χ₂ u v y w = ((χ₁ (GeneralLinearGroup.det (y false)) *
      χ₂ (GeneralLinearGroup.det (y true)) : ℂˣ) : ℂ) • w :=
  extTensor_detRep_apply χ₁ χ₂ _ w
theorem twKer_rhoM (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) :
    twKer (rhoM (k := k) χ₁ χ₂ u v) (relUnip k (rowEq u v)) 1 = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨n, w, rfl⟩
  have hd : ∀ i, GeneralLinearGroup.det ((n : Levi k (Two (Fin (u + 1)) (Fin v))) i) = 1 :=
    fun i => det_eq_one_of_mem_unipRad k (n.2 i trivial)
  simp only [MonoidHom.one_apply, Units.val_one, one_smul, sub_eq_zero]
  refine (rhoM_apply χ₁ χ₂ u v (n : Levi k (Two (Fin (u + 1)) (Fin v))) w).trans ?_
  simp [hd]
abbrev sigmaC (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) :=
  (twist ((relJac (rowEq u v) (rhoM (k := k) χ₁ χ₂ u v)).comp
        (swapBlocks k (fun i j => Fin ((sizeSecond u v).1 i j))))
      (relDeltaHalf k (fun j i => Fin ((sizeSecond u v).1 i j)))).comp (relProj k (colEq u v))
theorem sigmaC_mk_scalar : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (p : relParab k (colEq u v)) (w : ℂ ⊗[ℂ] ℂ),
    sigmaC χ₁ χ₂ u v p (Submodule.Quotient.mk w) =
    (((χ₁ * absPow k ((u : ℂ) / 2)) (GeneralLinearGroup.det (p.1 true)) *
      deltaHalf k (Two (Fin u) (Fin v))
        (leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩) *
      ((χ₁ * absPow k (-(1 / 2))) (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v)))
          ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ false)) *
        χ₂ (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v)))
          ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ true))) : ℂˣ) : ℂ) • Submodule.Quotient.mk w := by
  intro k _ _ _ _ χ₁ χ₂ u v p w
  have hb : ¬ (true < false) := by decide
  have m1 : modExp (fun i => Fin ((sizeSecond u v).1 i true)) true = -1 := by simp [modExp, Finset.sum_filter, sizeSecond, hb] <;> exact (Fintype.card_congr' rfl).trans (Fintype.card_fin _)
  have m2 : modExp (fun i => Fin ((sizeSecond u v).1 i true)) false = 0 := by simp [modExp, Finset.sum_filter, sizeSecond, hb] <;> exact (Fintype.card_congr' rfl).trans (Fintype.card_fin _)
  have m3 : modExp (fun i => Fin ((sizeSecond u v).1 i false)) true = -(u : ℤ) := by simp [modExp, Finset.sum_filter, sizeSecond, hb] <;> exact (Fintype.card_congr' rfl).trans (Fintype.card_fin _)
  have m4 : modExp (fun i => Fin ((sizeSecond u v).1 i false)) false = v := by simp [modExp, Finset.sum_filter, sizeSecond, hb] <;> exact (Fintype.card_congr' rfl).trans (Fintype.card_fin _)
  have m5 : modExp (fun j => Fin ((sizeSecond u v).1 true j)) true = -(v : ℤ) := by simp [modExp, Finset.sum_filter, sizeSecond, hb] <;> exact (Fintype.card_congr' rfl).trans (Fintype.card_fin _)
  have m6 : modExp (fun j => Fin ((sizeSecond u v).1 true j)) false = 0 := by simp [modExp, Finset.sum_filter, sizeSecond, hb] <;> exact (Fintype.card_congr' rfl).trans (Fintype.card_fin _)
  have m7 : modExp (fun j => Fin ((sizeSecond u v).1 false j)) true = -(u : ℤ) := by simp [modExp, Finset.sum_filter, sizeSecond, hb] <;> exact (Fintype.card_congr' rfl).trans (Fintype.card_fin _)
  have m8 : modExp (fun j => Fin ((sizeSecond u v).1 false j)) false = 1 := by simp [modExp, Finset.sum_filter, sizeSecond, hb] <;> exact (Fintype.card_congr' rfl).trans (Fintype.card_fin _)
  have m9 : modExp (Two (Fin u) (Fin v)) false = v := by simp [modExp, Finset.sum_filter]
  have m10 : modExp (Two (Fin u) (Fin v)) true = -(u : ℤ) := by simp [modExp, Finset.sum_filter]
  have hs : ∀ i j, swapBlocks k (fun i j => Fin ((sizeSecond u v).1 i j)) (relProj k (colEq u v) p) i j =
      relProj k (colEq u v) p j i := fun _ _ => rfl
  have e0 : GeneralLinearGroup.det (relProj k (colEq u v) p true true) = 1 := by
    haveI : IsEmpty (Fin ((sizeSecond u v).1 true true)) := ⟨fun x => Fin.elim0 x⟩
    ext
    simp [Matrix.det_isEmpty]
  have d00 : GeneralLinearGroup.det (relProj k (colEq u v) p false false) =
      GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v)))
        ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ false) := by
    first | exact congrArg GeneralLinearGroup.det (relProj_colEq_ff p) | (rw [relProj_colEq_ff] <;> rfl)
  have d01 : GeneralLinearGroup.det (relProj k (colEq u v) p false true) =
      GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v)))
        ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ true) := by
    first | exact congrArg GeneralLinearGroup.det (relProj_colEq_ft p) | (rw [relProj_colEq_ft] <;> rfl)
  rw [MonoidHom.comp_apply, twist_apply, MonoidHom.comp_apply, relJac_mk, rhoM_apply, Submodule.Quotient.mk_smul,
    smul_smul, smul_smul]
  congr 1
  simp only [← Units.val_mul]
  congr 1
  rw [relDeltaHalf_apply, relDeltaHalf_apply, Fintype.prod_bool, Fintype.prod_bool]
  simp only [deltaHalf_apply, Fintype.prod_bool, relEmb_apply, det_leviEmb, m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, hs,
    e0, d00, d01, det_relProj_tf, map_one, mul_one, one_mul, map_mul, MonoidHom.mul_apply, Int.cast_zero, zero_div,
    absPow_zero, MonoidHom.one_apply, Int.cast_one, Int.cast_neg, Int.cast_natCast]
  simp only [neg_div, absPow_neg, MonoidHom.inv_apply, mul_inv, inv_inv]
  have key : ∀ (x y z q d f e : ℂˣ), x * y * (z * q) * (f * e * d) = f * z * (x * y) * (e * q * d) := by
    intro x y z q d f e
    ac_rfl
  exact key _ _ _ _ _ _ _
theorem inducing_mk (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (p : relParab k (colEq u v)) (w : ℂ ⊗[ℂ] ℂ) :
    sigmaC χ₁ χ₂ u v p (Submodule.Quotient.mk w) =
    (((χ₁ * absPow k ((u : ℂ) / 2)) (GeneralLinearGroup.det (p.1 true)) *
      deltaHalf k (Two (Fin u) (Fin v))
        (leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩) *
      ((χ₁ * absPow k (-(1 / 2))) (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v)))
          ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ false)) *
        χ₂ (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v)))
          ⟨p.1 false, (mem_relParab_colEq _).1 p.2⟩ true))) : ℂˣ) : ℂ) • Submodule.Quotient.mk w :=
  sigmaC_mk_scalar χ₁ χ₂ u v p w
abbrev rhoL (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) :
    Representation ℂ (Levi k (Two (Fin u) (Fin v))) (ℂ ⊗[ℂ] ℂ) :=
  (extTensor (detRep (Fin u) (χ₁ * absPow k (-(1 / 2)))) (detRep (Fin v) χ₂)).comp
    (leviTwo k (Fin u) (Fin v)).symm.toMonoidHom
def toFun (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ)
    (φ : IndSp (two (stdSum (rfl : u + v = u + v))) (rhoL (k := k) χ₁ χ₂ u v))
    (x : Levi k (Two (Fin (u + v)) (Fin 1))) :
    Jacquet (rhoM (k := k) χ₁ χ₂ u v) (relUnip k (rowEq u v)) :=
  (((χ₁ * absPow k ((u : ℂ) / 2)) (GeneralLinearGroup.det (x true)) : ℂˣ) : ℂ) •
    Submodule.Quotient.mk (φ.1.1 (x false))
theorem toFun_law (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ)
    (φ : IndSp (two (stdSum (rfl : u + v = u + v))) (rhoL (k := k) χ₁ χ₂ u v))
    (p : relParab k (colEq u v)) (x : Levi k (Two (Fin (u + v)) (Fin 1))) :
    toFun χ₁ χ₂ u v φ ((p : Levi k (Two (Fin (u + v)) (Fin 1))) * x) =
      sigmaC χ₁ χ₂ u v p (toFun χ₁ χ₂ u v φ x) := by
  have hq := (mem_relParab_colEq (p : Levi k (Two (Fin (u + v)) (Fin 1)))).1 p.2
  have h1 := parInd_law (two (stdSum (rfl : u + v = u + v))) (rhoL χ₁ χ₂ u v) φ ⟨_, hq⟩ (x false)
  have h2 : rhoL χ₁ χ₂ u v (leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨_, hq⟩) (φ.1.1 (x false)) =
      (((χ₁ * absPow k (-(1 / 2))) (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨_, hq⟩ false)) *
        χ₂ (GeneralLinearGroup.det
          (leviProj k (two (stdSum (rfl : u + v = u + v))) ⟨_, hq⟩ true)) : ℂˣ) : ℂ) • φ.1.1 (x false) :=
    extTensor_detRep_apply (χ₁ * absPow k (-(1 / 2))) χ₂ _ _
  unfold toFun
  rw [map_smul, inducing_mk]
  show (((χ₁ * absPow k ((u : ℂ) / 2)) (GeneralLinearGroup.det (p.1 true * x true)) : ℂˣ) : ℂ) •
    Submodule.Quotient.mk (φ.1.1 (p.1 false * x false)) = _
  rw [h1, h2]
  rw [map_mul, map_mul, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, smul_smul, smul_smul,
    smul_smul]
  congr 1
  simp only [Units.val_mul]
  ring
theorem toFun_smooth {χ₁ χ₂ : kˣ →* ℂˣ} (hχ₁ : IsSmoothChar χ₁) (u v : ℕ)
    (φ : IndSp (two (stdSum (rfl : u + v = u + v))) (rhoL (k := k) χ₁ χ₂ u v)) :
    (⟨toFun χ₁ χ₂ u v φ, fun p x => toFun_law χ₁ χ₂ u v φ p x⟩ :
      indSpace (relParab k (colEq u v)) (sigmaC χ₁ χ₂ u v)) ∈
        smoothPart (ind (relParab k (colEq u v)) (sigmaC χ₁ χ₂ u v)) := by
  have hc : IsSmoothChar (χ₁ * absPow k ((u : ℂ) / 2)) :=
    hχ₁.mul (isSmoothChar_of_isUnram (isUnram_absPow k _))
  have hd := (hc.detChar (n := Fin 1)).comp
    (Pi.evalMonoidHom (fun j => GL (Two (Fin (u + v)) (Fin 1) j) k) true) (continuous_apply true)
  have hφ : IsOpen {g : GL (Fin (u + v)) k | ind _ _ g φ.1 = φ.1} := φ.2
  refine mem_smoothPart_of_nhds (Filter.mem_of_superset
    (((hφ.preimage (continuous_apply false)).inter hd).mem_nhds ⟨by simp, by simp⟩) ?_)
  rintro y ⟨hy1, hy2⟩
  have hy2' : (χ₁ * absPow k ((u : ℂ) / 2)) (GeneralLinearGroup.det (y true)) = 1 := MonoidHom.mem_ker.1 hy2
  refine Subtype.ext (funext fun x => ?_)
  show toFun χ₁ χ₂ u v φ (x * y) = toFun χ₁ χ₂ u v φ x
  have h3 : φ.1.1 (x false * y false) = φ.1.1 (x false) :=
    congrArg (fun F => F.1 (x false)) (show ind _ _ (y false) φ.1 = φ.1 from hy1)
  unfold toFun
  rw [Pi.mul_apply, Pi.mul_apply, h3, map_mul, map_mul, hy2', mul_one]
def toCell {χ₁ χ₂ : kˣ →* ℂˣ} (hχ₁ : IsSmoothChar χ₁) (u v : ℕ) :
    IndSp (two (stdSum (rfl : u + v = u + v))) (rhoL (k := k) χ₁ χ₂ u v) →ₗ[ℂ]
      smoothPart (ind (relParab k (colEq u v)) (sigmaC (k := k) χ₁ χ₂ u v)) where
  toFun φ := ⟨⟨toFun χ₁ χ₂ u v φ, fun p x => toFun_law χ₁ χ₂ u v φ p x⟩, toFun_smooth hχ₁ u v φ⟩
  map_add' φ ψ := Subtype.ext (Subtype.ext (funext fun x => by
    show toFun χ₁ χ₂ u v (φ + ψ) x = toFun χ₁ χ₂ u v φ x + toFun χ₁ χ₂ u v ψ x
    simp only [toFun]
    rw [← smul_add, ← Submodule.Quotient.mk_add]
    rfl))
  map_smul' c φ := Subtype.ext (Subtype.ext (funext fun x => by
    show toFun χ₁ χ₂ u v (c • φ) x = c • toFun χ₁ χ₂ u v φ x
    simp only [toFun]
    rw [smul_comm, ← Submodule.Quotient.mk_smul]
    rfl))
abbrev CellSp (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) : Type :=
  smoothPart (ind (relParab k (colEq u v)) (sigmaC (k := k) χ₁ χ₂ u v))
def incl (u v : ℕ) : GL (Fin (u + v)) k →* Levi k (Two (Fin (u + v)) (Fin 1)) :=
  (leviTwo k (Fin (u + v)) (Fin 1)).toMonoidHom.comp (MonoidHom.inl _ _)
theorem incl_false (u v : ℕ) (x₁ : GL (Fin (u + v)) k) : incl u v x₁ false = x₁ := rfl
theorem incl_true (u v : ℕ) (x₁ : GL (Fin (u + v)) k) : incl u v x₁ true = 1 := rfl
def restr (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (Φ : CellSp (k := k) χ₁ χ₂ u v) (x₁ : GL (Fin (u + v)) k) :
    ℂ ⊗[ℂ] ℂ :=
  Submodule.quotEquivOfEqBot _ (twKer_rhoM (k := k) χ₁ χ₂ u v) (Φ.1.1 (incl u v x₁))
theorem mk_restr (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (Φ : CellSp (k := k) χ₁ χ₂ u v) (x₁ : GL (Fin (u + v)) k) :
    (Submodule.Quotient.mk (restr χ₁ χ₂ u v Φ x₁) :
      Jacquet (rhoM (k := k) χ₁ χ₂ u v) (relUnip k (rowEq u v))) = Φ.1.1 (incl u v x₁) :=
  (Submodule.quotEquivOfEqBot _ (twKer_rhoM (k := k) χ₁ χ₂ u v)).symm_apply_apply _
theorem restr_law (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ) (Φ : CellSp (k := k) χ₁ χ₂ u v)
    (q : parab k (two (stdSum (rfl : u + v = u + v)))) (x₁ : GL (Fin (u + v)) k) :
    restr χ₁ χ₂ u v Φ ((q : GL (Fin (u + v)) k) * x₁) =
      ((twist (rhoL (k := k) χ₁ χ₂ u v) (deltaHalf k (Two (Fin u) (Fin v)))).comp
        (leviProj k (two (stdSum (rfl : u + v = u + v))))) q (restr χ₁ χ₂ u v Φ x₁) := by
  have hmem : incl u v (q : GL (Fin (u + v)) k) ∈ relParab k (colEq u v) := (mem_relParab_colEq _).2 q.2
  have h1 : Φ.1.1 (incl u v (q : GL (Fin (u + v)) k) * incl u v x₁) =
      sigmaC χ₁ χ₂ u v ⟨_, hmem⟩ (Φ.1.1 (incl u v x₁)) := Φ.1.2 ⟨_, hmem⟩ (incl u v x₁)
  have h2 : rhoL χ₁ χ₂ u v (leviProj k (two (stdSum (rfl : u + v = u + v))) q) (restr χ₁ χ₂ u v Φ x₁) =
      (((χ₁ * absPow k (-(1 / 2))) (GeneralLinearGroup.det (leviProj k (two (stdSum (rfl : u + v = u + v))) q false)) *
        χ₂ (GeneralLinearGroup.det
          (leviProj k (two (stdSum (rfl : u + v = u + v))) q true)) : ℂˣ) : ℂ) • restr χ₁ χ₂ u v Φ x₁ :=
    extTensor_detRep_apply (χ₁ * absPow k (-(1 / 2))) χ₂ _ _
  rw [MonoidHom.comp_apply, twist_apply, h2, smul_smul]
  unfold restr
  rw [map_mul, h1, ← mk_restr χ₁ χ₂ u v Φ x₁, inducing_mk, map_smul]
  unfold restr
  rw [Submodule.quotEquivOfEqBot_apply_mk]
  congr 1
  simp only [Subtype.coe_mk, incl_true, incl_false, Subtype.coe_eta, map_one, one_mul, Units.val_mul]
def mapF {χ₁ χ₂ : kˣ →* ℂˣ} (hχ₁ : IsSmoothChar χ₁) (u v : ℕ) :
    (extTensor (prod₂ (detRep (Fin u) (χ₁ * absPow k (-(1 / 2)))) (detRep (Fin v) χ₂))
      (detRep (Fin 1) (χ₁ * absPow k ((u : ℂ) / 2)))).IntertwiningMap
    ((cellFunctor (rowEq u v) (colEq u v) (rhoM (k := k) χ₁ χ₂ u v)).comp
      (leviTwo k (Fin (u + v)) (Fin 1)).toMonoidHom) where
  toLinearMap := (toCell hχ₁ u v).comp (TensorProduct.rid ℂ _).toLinearMap
  isIntertwining' g := TensorProduct.ext' fun φ c => Subtype.ext (Subtype.ext (funext fun x => by
    show toFun χ₁ χ₂ u v (TensorProduct.rid ℂ _ (extTensor _ _ g (φ ⊗ₜ c))) x =
      toFun χ₁ χ₂ u v (TensorProduct.rid ℂ _ (φ ⊗ₜ c)) (x * leviTwo k (Fin (u + v)) (Fin 1) g)
    rw [extTensor_tmul, TensorProduct.rid_tmul, TensorProduct.rid_tmul]
    unfold toFun
    show (((χ₁ * absPow k ((u : ℂ) / 2)) (GeneralLinearGroup.det (x true)) : ℂˣ) : ℂ) •
        Submodule.Quotient.mk ((detRep (Fin 1) (χ₁ * absPow k ((u : ℂ) / 2)) g.2 c) • φ.1.1 (x false * g.1)) =
      (((χ₁ * absPow k ((u : ℂ) / 2)) (GeneralLinearGroup.det (x true * g.2)) : ℂˣ) : ℂ) •
        Submodule.Quotient.mk (c • φ.1.1 (x false * g.1))
    rw [detRep, ofChar_apply, detChar_apply, map_mul GeneralLinearGroup.det (x true) g.2,
      map_mul (χ₁ * absPow k ((u : ℂ) / 2)), Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
      smul_smul, smul_smul, Units.val_mul]
    congr 1
    ring))
end GlobalTheory.CellDetSecond
end


