-- Prove2me | Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:36:44.823242+00:00
-- url     : https://prove2.me/theorems/e91a5048-b4f0-5f3e-ab83-f9bcde9d6123
-- title:
--   Lift Weight Complex Point Eq Twist
-- statement:
--   Definitions and structural lemmas for Lift Weight Complex Point Eq Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LiftWeightComplexPointEqTwist.lean

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_c0.Thm_Formalism_L2_Indef_Tree_stdLat_isLatIn
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_69.hex_26.Thm_P2M_Formalism_L2_Indef_Tree_sc_one__93479485a0cc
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
namespace GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
section Roots
variable {K G : Type} [Field K] [NumberField K] [Group G] [Finite G]
omit [NumberField K] in

theorem isIntegral_char (χ : G →* Kˣ) (g : G) : IsIntegral ℤ ((χ g : Kˣ) : K) := by
  refine IsIntegral.of_pow (n := orderOf g) (orderOf_pos g) ?_
  rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  exact isIntegral_one
end Roots
section Twisted
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL] {n : ℕ}
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G : Type} [Group G] [Fintype G] (A : Arith.FormsL LL Ks (Fin n → LL) W G)
def twRep : Representation LL G (Fin n → LL) where
  toFun g := (((A.chi g)⁻¹ : LLˣ) : LL) • A.ρ g
  map_one' := by rw [map_one, map_one, inv_one, Units.val_one, one_smul]
  map_mul' g h := by
    rw [map_mul, map_mul, mul_inv, Units.val_mul, smul_mul_smul_comm]
def supLat : Submodule (𝓞 LL) (Fin n → LL) := Submodule.span (𝓞 LL) (A.MK : Set (Fin n → LL))
omit [Fintype G] in

theorem supLat_isLatIn (h1 : A.IsKsForm) (h2 : A.MKFull) : IsLatIn ⊤ (supLat A) := by
  constructor
  · obtain ⟨s, hs⟩ := h2.1
    refine ⟨s, le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 fun x hx => ?_)⟩
    · rw [← hs]; exact Submodule.subset_span
    · rw [← hs] at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span hx
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        have : a • x = (algebraMap (𝓞 Ks) (𝓞 LL) a) • x := by
          funext i
          simp only [Pi.smul_apply, Algebra.smul_def]
          rfl
        rw [this]; exact Submodule.smul_mem _ _ hx
  · obtain ⟨m, b, hb, -, -, -, htop⟩ := h1
    rw [eq_top_iff, ← htop]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    have hi := hb i
    rw [← h2.2] at hi
    refine Submodule.span_induction (p := fun x _ => x ∈ Submodule.span LL (supLat A : Set (Fin n → LL)))
      (fun x hx => Submodule.subset_span (Submodule.subset_span hx)) (Submodule.zero_mem _)
      (fun x y _ _ hx hy => Submodule.add_mem _ hx hy) (fun a x _ hx => ?_) hi
    rw [← algebraMap_smul LL a x]
    exact Submodule.smul_mem _ _ hx
theorem supLat_stable (h : A.MKStable) (g : G) :
    (supLat A).map ((twRep A g).restrictScalars (𝓞 LL)) ≤ supLat A := by
  unfold supLat
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have e : ((twRep A g).restrictScalars (𝓞 LL)) x =
      (⟨_, isIntegral_char A.chi⁻¹ g⟩ : 𝓞 LL) • A.ρ g x := rfl
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ((h g x).2 hx))
end Twisted
section Block
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
end Block
section Local
variable {k : Type} [Field k] {r n : ℕ}
def glCast (hr : r = n + 1) : GL (Fin (n + 1)) k ≃* GL (Fin r) k :=
  Units.mapEquiv (Matrix.reindexAlgEquiv k k (finCongr hr.symm)).toMulEquiv
theorem edgeSum_glCast (hr : r = n + 1) (h : GL (Fin (n + 1)) k) :
    edgeSum supEdge (glCast hr h) = supd (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k) := by
  subst hr
  show (∑ i : Fin (n + 1), ∑ j : Fin (n + 1), if j.val = i.val + 1 then
    (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k) i j else 0) = _
  unfold supd
  rw [Fin.sum_univ_castSucc]
  have h0 : (∑ j : Fin (n + 1), if j.val = (Fin.last n).val + 1 then
      (h : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (Fin.last n) j else 0) = 0 :=
    Finset.sum_eq_zero fun j _ => if_neg (by have := j.2; simp; omega)
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i.succ]
  · simp
  · intro j _ hj
    exact if_neg fun h => hj (Fin.ext (by simpa using h))
  · intro h
    exact absurd (Finset.mem_univ _) h
end Local
section Product
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] {kf : ι → Type}
  [∀ v, Field (kf v)] [∀ v, Fintype (kf v)] {n : ℕ}
end Product
scoped instance resField {E : Type} [Field E] [NumberField E] (PP : Pl E) : Field (kP PP) :=
  haveI := PP.isMaximal
  Ideal.Quotient.field PP.asIdeal
scoped instance resFintype {E : Type} [Field E] [NumberField E] (PP : Pl E) : Fintype (kP PP) :=
  haveI : Finite (kP PP) := Ideal.finiteQuotientOfFreeOfNeBot PP.asIdeal PP.ne_bot
  Fintype.ofFinite _
def rankPred (R : Ranks) : ℕ := R.k + R.m - 2
theorem rank_eq (R : Ranks) : R.r = rankPred R + 1 := by
  have := R.two_le_m
  unfold Ranks.r rankPred
  omega
section Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
abbrev Res (v : R.Pg) : Type := kP v.1
abbrev Mir : Type := ∀ v : R.Pg, mirabSub (Res R v) (rankPred D.R)
instance : Finite (Mir R) := inferInstance
def uni : Subgroup (Mir R) := Subgroup.pi Set.univ fun v => uniSub (Res R v) (rankPred D.R)
def mirToGL : Mir R →* G0 R.Pg D.R.r where
  toFun x v := glCast (rank_eq D.R) (x v : GL (Fin (rankPred D.R + 1)) (Res R v))
  map_one' := funext fun _ => map_one (glCast (rank_eq D.R))
  map_mul' _ _ := funext fun _ => map_mul (glCast (rank_eq D.R)) _ _
def mirIncl : Mir R →* G := R.eG.symm.toMonoidHom.comp (mirToGL R)
structure IsLevelChar (χ : ∀ v : R.Pg, AddChar (Res R v) (𝓞 D.what₂.LL)) : Prop where
  generic : IsGenericChar (Res R) χ
  val : ∀ u ∈ uni R, ∀ h : mirIncl R u ∈ F.P0,
    ((psiU (Res R) (rankPred D.R) χ _ u : 𝓞 D.what₂.LL) : D.what₂.LL) = ((F.ψ0⁻¹ ⟨mirIncl R u, h⟩ : D.what₂.LLˣ) : D.what₂.LL)
variable {R F}
variable (R F)
open Classical in

def levelChar : ∀ v : R.Pg, AddChar (Res R v) (𝓞 D.what₂.LL) :=
  if h : ∃ χ, IsLevelChar R F χ then h.choose else 1
variable {R F}
end Level
structure ChainArgs (K : Type) [Field K] [NumberField K] (J : Type) (nZ : J → ℕ) where

  Th1 : HeightOneSpectrum (𝓞 K) → ∀ j, Submodule (𝓞 K) (Fin (nZ j) → K)

  Th : HeightOneSpectrum (𝓞 K) → ∀ j, Submodule (𝓞 K) (Fin (nZ j) → K)

  ThK : HeightOneSpectrum (𝓞 K) → ∀ j, Submodule (𝓞 K) (Fin (nZ j) → K)

  Th0 : HeightOneSpectrum (𝓞 K) → ∀ j, Submodule (𝓞 K) (Fin (nZ j) → K)

  ThJ : HeightOneSpectrum (𝓞 K) → ∀ j, Submodule (𝓞 K) (Fin (nZ j) → K)

  X₃ : HeightOneSpectrum (𝓞 K) → ∀ j, Submodule (𝓞 K) (Fin (nZ j) → K)

  σ : HeightOneSpectrum (𝓞 K) → J → K

  a : HeightOneSpectrum (𝓞 K) → J → K

  E : HeightOneSpectrum (𝓞 K) → J → ℕ

  r1 : HeightOneSpectrum (𝓞 K) → J → ℝ

  r2 : HeightOneSpectrum (𝓞 K) → J → ℝ

  ε0 : HeightOneSpectrum (𝓞 K) → J → ℝ

  nnK : J → K

  Jp : J → ℕ → ℝ

  bp : ℝ

  Sc : ℝ

  eta : ℝ

  T : ℝ

  DF : ℝ

  X2 : ℝ

  x : ℝ

  eps : ℝ

  vd : ℝ

  de2 : ℝ

  Nc : ℝ

  wt : J → ℝ

  th : ℕ → ℝ

  ad : ℕ → ℝ
def ChainArgs.ofObj {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df}
    {P : Type} [Group P] [Finite P] {c : OnConst} (O : OnObj S P c) : ChainArgs K Bs.J O.nZ :=
  { O with }
section Objects
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
abbrev liftLvl : Lvl D.what₂.LL G := A.fam.lvlA F.P0 F.ψ0
abbrev liftSub (j : Fin D.R.m) (t : T) : Submodule D.what₂.LL (A.fam.L j t).S.Forms := (R.toCx F).zs.Zl j t
abbrev srcDim (j : Fin D.R.m) (t : T) : ℕ := (A.fam.L j t).S.lvlDim (A.fam.L j t).r (liftLvl F).P (liftLvl F).ψ
def goodOp (j : Fin D.R.m) : (Fin (R.nW j) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (R.nW j) → D.what₂.LL) :=
  (R.FW j).eOp fun g => (idemOf A.X).coeff g
def coordMap (j : Fin D.R.m) :
    (Fin (finrank D.what₂.LL (R.WL F false j)) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (R.nW j) → D.what₂.LL) :=
  Fintype.linearCombination D.what₂.LL (R.bL F false j)
def thetaMat (j : Fin D.R.m) (t : T) : Matrix (Fin (finrank D.what₂.LL (R.WL F false j)))
    (Fin ((A.fam.L j t).dZ (liftLvl F) (liftSub R F j t))) D.what₂.LL :=
  (R.toCx F).liftMat F.cr false j t
def thetaOp (j : Fin D.R.m) (t : T) : (Fin (srcDim F j t) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (R.nW j) → D.what₂.LL) :=
  coordMap R F j ∘ₗ (thetaMat R F j t * (A.fam.L j t).lPr (liftLvl F) (liftSub R F j t)).mulVecLin
def srcGood (j : Fin D.R.m) (t : T) : (Fin (srcDim F j t) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (srcDim F j t) → D.what₂.LL) :=
  ((A.fam.L j t).S.lvlOp (A.fam.L j t).r (liftLvl F).P (liftLvl F).ψ (idemOf A.X)).mulVecLin
def srcProj (j : Fin D.R.m) (t : T) : (Fin (srcDim F j t) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (srcDim F j t) → D.what₂.LL) :=
  ((A.fam.L j t).lE (liftLvl F) (liftSub R F j t) * (A.fam.L j t).lPr (liftLvl F) (liftSub R F j t)).mulVecLin
def srcLat (j : Fin D.R.m) (t : T) : Submodule (𝓞 D.what₂.LL) (Fin (srcDim F j t) → D.what₂.LL) :=
  (A.fam.L j t).S.lvlNab (A.fam.L j t).r (liftLvl F).P (liftLvl F).ψ
def onOf (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW) : OnObj ((R.toCx F).data F.cr false) (Mir R) c where
  nZ := R.nW
  ρ j := (twRep (R.FW j)).comp (mirIncl R)
  U := uni R
  ψ := psiU (Res R) (rankPred D.R) (levelChar R F) _
  V₀ j := (R.FW j).good fun g => (idemOf A.X).coeff g
  e := goodOp R
  Ms j := supLat (R.FW j)
  φ := coordMap R F
  Th1 := a.Th1
  Th := a.Th
  ThK := a.ThK
  Th0 := a.Th0
  ThJ := a.ThJ
  X₃ := a.X₃
  σ := a.σ
  a := a.a
  E := a.E
  r1 := a.r1
  r2 := a.r2
  pde := D.host.pde
  ε0 := a.ε0
  nX v j := srcDim F j (R.mu v)
  θ' v j := thetaOp R F j (R.mu v)
  eX v j := srcGood F j (R.mu v)
  pr v j := srcProj R F j (R.mu v)
  Mt v j := srcLat F j (R.mu v)
  nnK := a.nnK
  Jp := a.Jp
  k := D.R.k
  m := D.R.m
  f := D.R.f
  bp := a.bp
  Sc := a.Sc
  eta := a.eta
  T := a.T
  DF := a.DF
  X2 := a.X2
  x := a.x
  eps := a.eps
  vd := a.vd
  rr := D.R.r
  de2 := a.de2
  Nc := a.Nc
  wt := a.wt
  th := a.th
  ad := a.ad
  T2 := D.host.T2.card
  g1 := D.host.g 0
  g2 := D.host.g 1
  q1 := D.host.q
  sm := D.host.small
  dd := D.host.d
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
variable {R F}
variable {s : ℕ}
theorem leafSup (h : R.LIntegral) : LeafSup (onOf R F c a) :=
  fun j => ⟨supLat_isLatIn _ (h j).1 (h j).2.1, fun g => supLat_stable _ (h j).2.2 (mirIncl R g)⟩
end Objects
section Checks
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
variable (R) in

def supArgs : ChainArgs D.what₂.LL (Fin D.R.m) R.nW where
  Th1 _ j := supLat (R.FW j)
  Th _ j := supLat (R.FW j)
  ThK _ j := supLat (R.FW j)
  Th0 _ j := supLat (R.FW j)
  ThJ _ j := supLat (R.FW j)
  X₃ _ j := cut ((R.FW j).good fun g => (idemOf A.X).coeff g) (supLat (R.FW j))
  σ _ _ := 1
  a _ _ := 1
  E _ _ := 0
  r1 _ _ := 0
  r2 _ _ := 0
  ε0 _ _ := 0
  nnK _ := 1
  Jp _ _ := 0
  bp := 1
  Sc := 1
  eta := 1
  T := 1
  DF := 1
  X2 := 1
  x := 1
  eps := 1
  vd := 1
  de2 := 1
  Nc := 1
  wt _ := 1
  th _ := 0
  ad _ := 0
example (h : R.LIntegral) : LeafSpan (onOf R F c (supArgs R)) ∧ LeafLemmaS (onOf R F c (supArgs R)) :=
  have hs := leafSup (F := F) c (supArgs R) h
  ⟨fun _ _ => ⟨fun j => ⟨(hs j).1, (hs j).1⟩, fun j => ⟨(hs j).1, (hs j).1⟩⟩,
    fun _ _ => ⟨fun j => ⟨le_rfl, (hs j).2, one_ne_zero, (sc_one' _ _).ge⟩,
      fun j => ⟨le_rfl, (hs j).2, one_ne_zero, (sc_one' _ _).ge⟩⟩⟩
end Checks
example (K : Type) [Field K] [NumberField K] [StarRing K] (v0 : InfinitePlace K) :
    ∃ a : ChainArgs K Unit fun _ => 1, ∀ v, IsLatIn ⊤ (a.Th v ()) ∧ a.σ v () = 1 :=
  ⟨ChainArgs.ofObj (exampleObject K v0 ∅), fun _ => ⟨stdLat_isLatIn K 1, rfl⟩⟩
example (a : ℚ) (h : (!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0) :
    edgeSum supEdge (glCast (n := 1) rfl (Matrix.GeneralLinearGroup.mkOfDetNeZero _ h)) = a := by
  rw [edgeSum_glCast]
  simp [supd]
end GlobalTheory.OntoChain


