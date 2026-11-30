-- Prove2me | Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:30:07.662804+00:00
-- url     : https://prove2.me/theorems/134b2e9e-b1ec-4ed8-8955-42c6ceebe3ea
-- title:
--   Model Lam PDef
-- statement:
--   Definitions and structural lemmas for Model Lam PDef, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ModelLamPDef.lean

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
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
namespace GlobalTheory.Mem.RowsRestModel
open Formalism.BasicNotions NumberField
variable {B : Base}
abbrev Eu (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)
structure Fits (C : Cols B) (d : C.Tup → ℕ) : Prop where
  mt0 : ∀ u, Nonempty ((C.mem u).P.Mt ≃ₗ[ℂ] Eu (d C.mu0))
  mtTw : ∀ u μ, Nonempty ((C.PTw u μ).Mt ≃ₗ[ℂ] Eu (d μ))
  herm : ∀ u (x y : (C.mem u).A.Mram), starRingEnd ℂ ((C.fm u).ipC 0 y x) = (C.fm u).ipC 0 x y
  pos : ∀ u (x : (C.mem u).A.Mram), 0 ≤ ((C.fm u).ipC 0 x x).re
  defn : ∀ u (x : (C.mem u).A.Mram), (C.fm u).ipC 0 x x = 0 → x = 0
def MuT (C : Cols B) (u : B.Word) : Type := (C.mem u).A.Mram
instance (C : Cols B) (u : B.Word) : AddCommGroup (MuT C u) := inferInstanceAs (AddCommGroup (C.mem u).A.Mram)
instance (C : Cols B) (u : B.Word) : Module ℂ (MuT C u) := inferInstanceAs (Module ℂ (C.mem u).A.Mram)
instance (C : Cols B) (u : B.Word) : FiniteDimensional ℂ (MuT C u) :=
  haveI := (C.mem u).A.Mu0_fd
  (Submodule.finiteDimensional_of_le (inf_le_left : (C.mem u).A.Mram ≤ (C.mem u).A.Mu0) :
    FiniteDimensional ℂ (C.mem u).A.Mram)
@[reducible] def core {C : Cols B} {d : C.Tup → ℕ} (h : Fits C d) (u : B.Word) : InnerProductSpace.Core ℂ (MuT C u) where
  inner x y := (C.fm u).ipC 0 (Subtype.val x) (Subtype.val y)
  conj_inner_symm x y := h.herm u x y
  re_inner_nonneg x := h.pos u x
  add_left x y z := by
    show (C.fm u).ipC 0 (x.1 + y.1) z.1 = (C.fm u).ipC 0 x.1 z.1 + (C.fm u).ipC 0 y.1 z.1
    simp [MemberForms.ipC, mul_add, Finset.sum_add_distrib]
  smul_left x y r := by
    show (C.fm u).ipC 0 (r • x.1) y.1 = starRingEnd ℂ r * (C.fm u).ipC 0 x.1 y.1
    simp only [MemberForms.ipC, Pi.smul_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  definite x hx := h.defn u x hx
def stdOLat (O : Type) [CommRing O] (φ : O →+* ℂ) (n : ℕ) : Rows.OLat O φ (Eu n) where
  gen := by classical exact Finset.univ.image (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  span_top := by
    classical
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Module.Basis.span_eq _
def stdJ {L : Type} [Field L] (σ : L →+* ℂ) (n : ℕ) : (Fin n → L) →ₛₗ[σ] Eu n where
  toFun x := WithLp.toLp 2 (fun i => σ (x i))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
theorem stdJ_single {L : Type} [Field L] (σ : L →+* ℂ) (n : ℕ) (i : Fin n) :
    stdJ σ n (Pi.single i 1) = (EuclideanSpace.basisFun (Fin n) ℂ).toBasis i := by
  ext k
  by_cases h : k = i
  · subst h; simp [stdJ]
  · simp [stdJ, h, Pi.single_eq_of_ne h]
theorem stdJ_basis {L : Type} [Field L] (σ : L →+* ℂ) (n : ℕ) {κ : Type} (b : Module.Basis κ L (Fin n → L)) :
    LinearIndependent ℂ (fun i => stdJ σ n (b i)) ∧
      Submodule.span ℂ (Set.range (fun i => stdJ σ n (b i))) = ⊤ := by
  constructor
  · letI : Algebra L ℂ := σ.toAlgebra
    have h : LinearIndependent ℂ (fun i => algebraMap L ℂ ∘ b i) :=
      linearIndependent_algebraMap_comp_iff.2 b.linearIndependent
    exact h.map' (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm.toLinearMap (LinearEquiv.ker _)
  · have h : ∀ x, stdJ σ n x ∈ Submodule.span ℂ (Set.range (fun i => stdJ σ n (b i))) := by
      intro x
      have hx : x ∈ Submodule.span L (Set.range b) := by rw [b.span_eq]; trivial
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul c y _ hy => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ hy
    rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [← stdJ_single σ]
    exact h _
def trunc (a b : ℕ) : Eu a →ₗ[ℂ] Eu b :=
  Matrix.toEuclideanLin (Matrix.of fun (i : Fin b) (k : Fin a) => if (i : ℕ) = k then (1 : ℂ) else 0)
theorem chain_lin {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} (C : ColumnChain R ι hc) (j : ℕ) :
    IsLinearMap ℂ (Formalism.ThetaLiftIndependence.chainOpM C.wt C.Kmap j) := by
  induction j with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ j ih =>
    refine ⟨fun x y => ?_, fun c x => ?_⟩
    · show C.Klin j _ = C.Klin j _ + C.Klin j _
      rw [ih.map_add, map_add]
    · show C.Klin j _ = c • C.Klin j _
      rw [ih.map_smul, map_smul]
def mdim (n e : ℕ) : ℕ → ℕ
  | 0 => n
  | _ + 1 => e
theorem mdim_m (R : Ranks) (n e : ℕ) : mdim n e R.m = e := by
  have := R.two_le_m
  obtain ⟨k, hk⟩ : ∃ k, R.m = k + 1 := ⟨R.m - 1, by omega⟩
  rw [hk]; rfl
def model {C : Cols B} {d : C.Tup → ℕ} (h : Fits C d) (n n₀ a : ℕ) : RowsRest B C where
  muAt _ := C.mu0
  muAt_conj _ := rfl
  muTw _ := C.muStar
  muTw_conj _ := rfl
  muAt_or _ := Or.inl rfl
  EE := Eu n
  Drows := n
  onb := EuclideanSpace.basisFun (Fin n) ℂ
  Dall := 2 * n
  delp := 1 / 2
  delp_le_one := by norm_num
  D_eq := by push_cast; ring
  EE0 := Eu n₀
  D0 := n₀
  onb0 := EuclideanSpace.basisFun (Fin n₀) ℂ
  FT := Unit
  ft _ := ()
  ft0 _ := ()
  Amb μ := Eu (d μ)
  Mult μ j := Eu (mdim n (d μ) j)
  multZero _ := LinearIsometryEquiv.refl ℂ (Eu n)
  multTop μ := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (mdim_m B.R n (d μ)))
  io μ j := trunc _ _
  Mtilde μ := stdOLat _ _ _
  eOp _ := LinearMap.id
  eOp_idem _ := rfl
  eOp_sa _ := fun _ _ => rfl
  Mu u := MuT C u
  instMu u := @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ (core h u)
  instMui u := InnerProductSpace.ofCore (core h u).toCore
  instMuf u := inferInstanceAs (FiniteDimensional ℂ (MuT C u))
  perCol u μ φ F := by
    classical
    exact if hμ : μ = C.mu0 then (C.mem u).P.PtilCol φ.1 ((h.mt0 u).some.symm (hμ ▸ F))
      else (C.PTw u μ).PtilCol (C.e0Tw u μ φ.1) ((h.mtTw u μ).some.symm F)
  Bu u φ F := (C.mem u).P.PtilCol φ.1 ((h.mt0 u).some.symm (trunc n (d C.mu0) F))
  ze _ _ := 1
  rowsRest_wordColumnUnit_baseTuple _ := rfl
  Mj _ := Eu a
  MjLat _ := stdOLat _ _ _
  kaBig _ _ _ := 1
  kaSmall _ _ _ := -1
  Mt _ _ := Eu a
  MtLat _ _ := stdOLat _ _ _
  MtL _ _ := Fin a → B.LL
  jMt _ _ := stdJ B.embLL a
  jMt_basis _ _ b := stdJ_basis _ _ b
  MtLat_sub _ _ x hx := by
    classical
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, stdJ_single _ _ i⟩
  eMt _ _ := LinearMap.id
  eMt_idem _ _ := rfl
  eMt_sa _ _ := fun _ _ => rfl
  eMt_LL _ _ x := ⟨x, rfl⟩
  thetaP _ _ := LinearMap.id
  isot _ _ := ⊤
  lamP _ _ _ := 1
  Ij _ _ _ := 0
  jw _ _ _ := 0
  etaJ _ _ := 0
  etaJ_nonneg _ _ := le_rfl
  shaLen _ _ := 1
  shaLen_nonneg _ _ := zero_le_one
  eMu u := LinearEquiv.refl ℂ (C.mem u).A.Mram
  eMt0 u := (h.mt0 u).some
  perCol_base_eq_PtilCol u φ F := by
    rw [dif_pos rfl]; rfl
  Bu_linL u F := by
    refine ⟨fun x y => ?_, fun c x => ?_⟩
    · show (C.mem u).P.Ptil (Formalism.ThetaLiftIndependence.chainOpM (C.mem u).C.wt (C.mem u).C.Kmap B.R.m (x.1 + y.1)) _ = _
      rw [(chain_lin _ _).map_add]
      simp [PeriodMap.Ptil, PeriodMap.PtilCol, ColumnChain.col]
    · show (C.mem u).P.Ptil (Formalism.ThetaLiftIndependence.chainOpM (C.mem u).C.wt (C.mem u).C.Kmap B.R.m (c • x.1)) _ = _
      rw [(chain_lin _ _).map_smul]
      simp [PeriodMap.Ptil, PeriodMap.PtilCol, ColumnChain.col]
  Bu_linR u φ := by
    refine ⟨fun x y => ?_, fun c x => ?_⟩ <;> simp [PeriodMap.Ptil, PeriodMap.PtilCol]
  eMtTw u μ := (h.mtTw u μ).some
  perCol_tie u μ hμ φ F := by
    rw [dif_neg hμ]; rfl
  eMu_isom _ _ _ := rfl
open GlobalTheory.MemberTorsor in

@[reducible] def tmem (B : Base) (u : B.Word) : Member B.R (Tau B.R) (B.hcW u) := by
  classical
  exact haveI : Fact (B.T u).Prime := ⟨B.T_prime u⟩
    ⟨chain B.R (Tau B.R) (B.hcW u) (B.T u),
      { atT B.R (Tau B.R) (B.hcW u) (B.T u) (card_Tau B.host) with
        duStar := B.duStar u, duStar_pos := B.duStar_pos u, Dstar := B.Dstar, Dstar_pos := B.Dstar_pos,
        GamP := B.GamP, one_lt_gammaP := B.one_lt_gammaP },
      period B.R (Tau B.R) (B.hcW u) (B.T u)⟩
open GlobalTheory.MemberTorsor in

def tcols (C : Cols B) : Cols B where
  mem := tmem B
  A_T _ := rfl
  A_duStar _ := rfl
  A_Dstar _ := rfl
  A_GamP _ := rfl
  clsLat _ i _ := letI := B.host.cmStar; (B.sp.X i).L0
  clsLat_lat _ i _ := letI := B.host.cmStar; (B.sp.X i).standardTuple_isLattice
  Tup := Bool
  mu0 := false
  muStar := true
  muStar' := true
  chTw u _ := (tmem B u).C
  memberColumns_twistedChain_base _ := rfl
  e0Tw _ _ := LinearEquiv.refl ℂ _
  PTw u _ := (tmem B u).P
  Dt := C.Dt
  detCls _ _ _ := 1
  muTil := C.muTil
  chiD := C.chiD
  UO := C.UO
  chiD_UO := C.chiD_UO
  e1Dt := C.e1Dt
  rest_detCharacter_on_unitary_eq := C.rest_detCharacter_on_unitary_eq
  relDet := C.relDet
  relDet_self := C.relDet_self
  relDet_mul := C.relDet_mul
  relDet_smul := C.relDet_smul
  rhoDet_eq_inv_muTilde_chiD_pow _ _ _ := by simp
  rhoDetPrime_eq_muTilde_mul_chi_pow _ _ _ := by simp
  fm u := by
    classical
    exact haveI : Fact (B.T u).Prime := ⟨B.T_prime u⟩
      { forms B.R (Tau B.R) (B.hcW u) (B.T u) (card_Tau B.host) B.LL B.embLL B.places with }
def lineEquiv : ℂ ≃ₗ[ℂ] Eu 1 := (stdOrthonormalBasis ℂ ℂ).repr.toLinearEquiv.trans
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (Module.finrank_self ℂ))).toLinearEquiv
end GlobalTheory.Mem.RowsRestModel
end


