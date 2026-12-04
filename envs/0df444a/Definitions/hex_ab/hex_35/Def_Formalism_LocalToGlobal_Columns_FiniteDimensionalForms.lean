-- Prove2me | Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
-- name    : Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:32:10.955069+00:00
-- url     : https://prove2.me/theorems/ab3525bf-4f46-5872-b68b-7acdd4dd1024
-- title:
--   Finite Dimensional Forms
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FiniteDimensionalForms.lean

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dd.hex_62.Thm_Formalism_L2_Col_GSD_PosH_met
import Theorems.hex_15.hex_e8.Thm_Formalism_L2_Col_GSD_Rat_maj_eq
import Theorems.hex_11.hex_f1.Thm_Formalism_L2_Col_GSD_Rat_posH
import Theorems.hex_98.hex_6e.Thm_Formalism_L2_Col_GSD_evRep_apply
import Theorems.hex_21.hex_50.Thm_Formalism_L2_Col_GSD_evRep_injective
import Theorems.hex_1e.hex_f1.Thm_Formalism_L2_Col_GSD_gram_ipAt
import Theorems.hex_59.hex_95.Thm_Formalism_L2_Col_GSD_hB_apply
import Theorems.hex_23.hex_d1.Thm_Formalism_L2_Col_GSD_isSesq_ipAt
import Theorems.hex_36.hex_44.Thm_Formalism_L2_Col_GSD_mem_intOf
import Theorems.hex_02.hex_f1.Thm_Formalism_L2_Col_GSD_pairAt_add_left
import Theorems.hex_b4.hex_94.Thm_Formalism_L2_Col_GSD_pairAt_add_right
import Theorems.hex_b6.hex_bb.Thm_Formalism_L2_Col_GSD_pairAt_of_rat
import Theorems.hex_d0.hex_08.Thm_Formalism_L2_Col_GSD_pairAt_smul_left
import Theorems.hex_19.hex_8c.Thm_Formalism_L2_Col_GSD_pairAt_smul_right
import Theorems.hex_ca.hex_55.Thm_Formalism_L2_Col_GSD_posAt_ipAt
import Theorems.hex_a6.hex_dc.Thm_Formalism_L2_Col_csd_hasRatBasis
import Theorems.hex_fe.hex_19.Thm_Formalism_L2_Col_thl_posDef_sum
import Theorems.hex_f9.hex_0d.Thm_Formalism_L2_DIV_CSD_basis_rat
import Theorems.hex_0f.hex_c3.Thm_Formalism_L2_DIV_CSD_wt_pos
import Theorems.hex_0b.hex_34.Thm_Formalism_L2_DIV_frameOfSpec
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_normAt_eq_sqrt
import Theorems.hex_44.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_sesq_eq_sum
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
namespace GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFam K)
abbrev outSec : ∀ b, (F.mem b).Sec := fun b => (F.mem b).outSec
abbrev rep (c : F.Cl) : F.D c.1 := (F.mem c.1).outSec.rep c.2
def valAt (φ : F.Forms) (c : F.Cl) : F.V := ((φ c.1 : (F.mem c.1).EqFun) : F.D c.1 → F.V) (F.rep c)
def res (h : F.Ok) : F.Forms ≃ₗ[K] (F.toCSD h).Forms := F.resOf h F.outSec
def gramV : Matrix F.ιV F.ιV K := Matrix.of fun i j => F.pair (F.bV i) (F.bV j)
def pairAt (v : InfinitePlace K) (x y : F.V) : ℂ :=
  ∑ i, ∑ j, starRingEnd ℂ (v.embedding (F.bV.repr x i)) * v.embedding (F.gramV i j) * v.embedding (F.bV.repr y j)
def ipAt (h : F.Ok) (v : InfinitePlace K) (φ ψ : F.Forms) : ℂ :=
  letI : Fintype F.Cl := h.fintypeCl
  ∑ c : F.Cl, (((F.toCSD h).wt c : ℕ) : ℂ)⁻¹ * F.pairAt v (F.valAt φ c) (F.valAt ψ c)
structure Rat : Prop where
  pair_rat : ∀ i j, F.gramV i j ∈ cmMax K
  act_rat : ∀ (b : F.β) (g : F.G b) i j, F.bV.repr (F.ρ b g (F.bV j)) i ∈ cmMax K
  pos : ∀ v : InfinitePlace K, (F.gramV.map v.embedding).PosDef
def Free : Prop := ∀ b, (F.mem b).Free
abbrev hDim (h : F.Ok) : ℕ := (F.toCSD h).dim
def hB (h : F.Ok) : Basis (Fin (F.hDim h)) K F.Forms := (F.toCSD h).basis.map (F.res h).symm
abbrev hGram (h : F.Ok) : Matrix (Fin (F.hDim h)) (Fin (F.hDim h)) K := (F.toCSD h).H
def PosH (h : F.Ok) : Prop := ∀ v : InfinitePlace K, ((F.hGram h).map v.embedding).PosDef
@[reducible] def toH (h : F.Ok) (L : Submodule (𝓞 K) F.Forms) : HLat K where
  V := F.Forms
  ι := Fin (F.hDim h)
  b := F.hB h
  X := stdFrame (F.hGram h)
  L := L
abbrev hCoord (h : F.Ok) : F.Forms ≃ₗ[K] (Fin (F.hDim h) → K) := F.coordOf h F.outSec
def toHc (h : F.Ok) (L : Submodule (𝓞 K) F.Forms) : HLat K :=
  toHLat (stdFrame (F.hGram h)) (L.map ((F.hCoord h).toLinearMap.restrictScalars (𝓞 K)))
def delHc (h : F.Ok) : HLat K := toHLat (stdFrame (F.hGram h)) (F.toCSD h).delLat
def nabHc (h : F.Ok) : HLat K := toHLat (stdFrame (F.hGram h)) (F.toCSD h).nabLat
def subZ (h : F.Ok) (U : Submodule K F.Forms) : Submodule K (Fin (F.hDim h) → K) :=
  U.map (F.hCoord h).toLinearMap
def subEq (h : F.Ok) (U : Submodule K F.Forms) : U ≃ₗ[K] F.subZ h U := (F.hCoord h).submoduleMap U
abbrev subD (h : F.Ok) (U : Submodule K F.Forms) : ℕ := subDim (F.subZ h U)
def subB (h : F.Ok) (U : Submodule K F.Forms) : Basis (Fin (F.subD h U)) K U :=
  (subBasis (F.subZ h U)).map (F.subEq h U).symm
def subMat (h : F.Ok) (U : Submodule K F.Forms) : Matrix (Fin (F.hDim h)) (Fin (F.subD h U)) K :=
  subE (F.subZ h U)
@[reducible] def subH (h : F.Ok) (U : Submodule K F.Forms) (L : Submodule (𝓞 K) U) : HLat K where
  V := U
  ι := Fin (F.subD h U)
  b := F.subB h U
  X := restrFrame (F.subMat h U) (F.hGram h)
  L := L
def subIncl (h : F.Ok) (U : Submodule K F.Forms) (L : Submodule (𝓞 K) U) (L' : Submodule (𝓞 K) F.Forms) :
    (F.subH h U L).V →ₗ[K] (F.toH h L').V := U.subtype
def isoMat (h : F.Ok) (U : Submodule K F.Forms) (v : InfinitePlace K) :
    Matrix (Fin (F.hDim h)) (Fin (F.subD h U)) ℂ :=
  (stdFrame (F.hGram h) v)⁻¹ * (F.subMat h U).map v.embedding * restrFrame (F.subMat h U) (F.hGram h) v
theorem ipAt_eq_sum (h : F.Ok) (v : InfinitePlace K) (φ ψ : F.Forms) :
    F.ipAt h v φ ψ = ∑ b, (F.mem b).ipAt (h b) v (φ b) (ψ b) := by
  let _ : ∀ b, Fintype (F.mem b).Cl := fun b => (h b).fintypeCl
  unfold ipAt GSD.ipAt
  rw [Fintype.sum_sigma]
  rfl
variable {F} in
theorem Rat.mem (R : F.Rat) (b : F.β) : (F.mem b).Rat := ⟨R.pair_rat, R.act_rat b, R.pos⟩
variable {F} in
theorem Rat.toCSDOf (R : F.Rat) (h : F.Ok) (s : ∀ b, (F.mem b).Sec) : (F.toCSDOf h s).Rat where
  pair_rat := R.pair_rat
  act_rat := fun c γ i j => R.act_rat c.1 (γ : F.G c.1) i j
  pos := R.pos
theorem hB_equivFun (h : F.Ok) (φ : F.Forms) : (F.hB h).equivFun φ = F.hCoord h φ := by
  funext i
  simp [hB, coordOf, res]
theorem hB_apply (h : F.Ok) (i : Fin (F.hDim h)) : F.res h (F.hB h i) = (F.toCSD h).basis i := by
  simp [hB]
variable {F}
theorem PosH.met {h : F.Ok} (hp : F.PosH h) (v : InfinitePlace K) :
    metOf (stdFrame (F.hGram h) v) = (F.hGram h).map v.embedding := (frameOfSpec _ _ (hp v)).2
variable (F)
def isoHc (h : F.Ok) (L : Submodule (𝓞 K) F.Forms) : Formalism.L2.GlobalTheoryTheory.HLatOps.Iso (F.toH h L) (F.toHc h L) where
  e := F.hCoord h
  map_L := rfl
  norm := fun v x => by
    show normAt (Pi.basisFun K (Fin (F.hDim h))) (stdFrame (F.hGram h)) v (F.hCoord h x) =
      normAt (F.hB h) (stdFrame (F.hGram h)) v x
    rw [thl_normAt_coord (F.hB h), hB_equivFun]
variable {F}
variable (F)
theorem pairAt_add_left (v : InfinitePlace K) (x x' y : F.V) :
    F.pairAt v (x + x') y = F.pairAt v x y + F.pairAt v x' y := by
  simp only [pairAt, map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
theorem pairAt_add_right (v : InfinitePlace K) (x y y' : F.V) :
    F.pairAt v x (y + y') = F.pairAt v x y + F.pairAt v x y' := by
  simp only [pairAt, map_add, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
theorem pairAt_smul_left (v : InfinitePlace K) (a : K) (x y : F.V) :
    F.pairAt v (a • x) y = starRingEnd ℂ (v.embedding a) * F.pairAt v x y := by
  simp only [pairAt, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]
theorem pairAt_smul_right (v : InfinitePlace K) (a : K) (x y : F.V) :
    F.pairAt v x (a • y) = v.embedding a * F.pairAt v x y := by
  simp only [pairAt, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem valAt_add (φ ψ : F.Forms) (c : F.Cl) : F.valAt (φ + ψ) c = F.valAt φ c + F.valAt ψ c := rfl
theorem valAt_smul (a : K) (φ : F.Forms) (c : F.Cl) : F.valAt (a • φ) c = a • F.valAt φ c := rfl
theorem isSesq_ipAt (h : F.Ok) : IsSesq (fun v (φ ψ : F.Forms) => F.ipAt h v φ ψ) := by
  intro v
  refine ⟨fun x x' y => ?_, fun x y y' => ?_, fun a x y => ?_, fun a x y => ?_⟩
  · simp only [ipAt, valAt_add, pairAt_add_left, mul_add, Finset.sum_add_distrib]
  · simp only [ipAt, valAt_add, pairAt_add_right, mul_add, Finset.sum_add_distrib]
  · simp only [ipAt, valAt_smul, pairAt_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  · simp only [ipAt, valAt_smul, pairAt_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
def evRep (h : F.Ok) : F.Forms →ₗ[K] (F.Cl → F.V) := (F.toCSD h).Forms.subtype ∘ₗ (F.res h).toLinearMap
theorem evRep_apply (h : F.Ok) (φ : F.Forms) (c : F.Cl) : F.evRep h φ c = F.valAt φ c := rfl
theorem evRep_injective (h : F.Ok) : Function.Injective (F.evRep h) :=
  (Submodule.injective_subtype _).comp (F.res h).injective
theorem posAt_ipAt (h : F.Ok) (hpos : ∀ v : InfinitePlace K, (F.gramV.map v.embedding).PosDef)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι K F.Forms) :
    PosAt b (fun v (φ ψ : F.Forms) => F.ipAt h v φ ψ) := by
  classical
  intro v
  let _ : Fintype F.Cl := h.fintypeCl
  let P : F.Cl → Matrix F.ιV ι ℂ := fun c => Matrix.of fun i a => v.embedding (F.bV.repr (F.evRep h (b a) c) i)
  have hgram : gramOf b (fun (φ ψ : F.Forms) => F.ipAt h v φ ψ) =
      ∑ c, (((F.toCSD h).wt c : ℕ) : ℂ)⁻¹ • ((P c)ᴴ * F.gramV.map v.embedding * P c) := by
    ext a a'
    simp only [gramOf, Matrix.of_apply, ipAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp only [pairAt, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, P, Matrix.of_apply,
      Matrix.map_apply, evRep_apply]
    rw [Finset.sum_comm]
    rfl
  rw [hgram]
  refine thl_posDef_sum _ (fun c => ?_) _ (hpos v) P fun x hx => ?_
  · have : (0 : ℝ) < (((F.toCSD h).wt c : ℕ) : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (F.toCSD h).wt_pos c)
    have h2 : ((((F.toCSD h).wt c : ℕ) : ℝ)⁻¹ : ℂ) = (((F.toCSD h).wt c : ℕ) : ℂ)⁻¹ := by push_cast; rfl
    rw [← h2]
    exact_mod_cast this
  · let Bb : Basis (Σ _ : F.Cl, F.ιV) K (F.Cl → F.V) := Pi.basis fun _ => F.bV
    obtain ⟨g, hg⟩ := (F.evRep h).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (F.evRep_injective h))
    have h1 : (LinearMap.toMatrix Bb b g).map v.embedding * (LinearMap.toMatrix b Bb (F.evRep h)).map v.embedding = 1 := by
      rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp, hg, LinearMap.toMatrix_id]
      simp
    have h2 : (LinearMap.toMatrix b Bb (F.evRep h)).map v.embedding *ᵥ x = 0 := by
      funext ⟨c, i⟩
      have := congrFun (hx c) i
      simpa [Matrix.mulVec, dotProduct, P, LinearMap.toMatrix_apply, Bb, Pi.basis_repr] using this
    have h3 := congrArg ((LinearMap.toMatrix Bb b g).map v.embedding).mulVec h2
    simpa [Matrix.mulVec_mulVec, h1] using h3
theorem pairAt_of_rat (v : InfinitePlace K) (x y : F.V) (hx : ∀ i, F.bV.repr x i ∈ cmMax K) :
    v.embedding (F.pair x y) = F.pairAt v x y := by
  conv_lhs => rw [← F.bV.sum_repr x, ← F.bV.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul, pairAt,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h1 : v.embedding ((starRingEnd K) (F.bV.repr x i)) = starRingEnd ℂ (v.embedding (F.bV.repr x i)) :=
    hx i v.embedding
  rw [h1, RingHom.id_apply]
  simp only [gramV, Matrix.of_apply]
  ring
theorem gram_ipAt (h : F.Ok) (hr : (F.toCSD h).HasRatBasis) (v : InfinitePlace K) :
    gramOf (F.hB h) (fun (φ ψ : F.Forms) => F.ipAt h v φ ψ) = (F.hGram h).map v.embedding := by
  ext a a'
  simp only [gramOf, Matrix.of_apply, ipAt, Matrix.map_apply, CSD.H, CSD.csum, map_sum, map_mul, map_inv₀, map_natCast]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  have e : ∀ a, F.valAt (F.hB h a) c = ((F.toCSD h).basis a : F.Cl → F.V) c := by
    intro a
    rw [← F.hB_apply h a]
    rfl
  rw [e, e]
  exact (F.pairAt_of_rat v _ _ fun i => (F.toCSD h).basis_rat hr a c i).symm
variable {F}
theorem Rat.posH (R : F.Rat) (h : F.Ok) : F.PosH h := by
  intro v
  rw [← F.gram_ipAt h (csd_hasRatBasis _ (R.toCSDOf h F.outSec)) v]
  exact F.posAt_ipAt h R.pos (F.hB h) v
theorem Rat.maj_eq (R : F.Rat) (h : F.Ok) (v : InfinitePlace K) (φ ψ : F.Forms) :
    majAt (F.hB h) (stdFrame (F.hGram h)) v φ ψ = F.ipAt h v φ ψ := by
  rw [sesq_eq_sum (isSesq_maj (F.hB h) (stdFrame (F.hGram h))) (F.hB h) v φ ψ,
    sesq_eq_sum (F.isSesq_ipAt h) (F.hB h) v φ ψ, gramOf_maj,
    F.gram_ipAt h (csd_hasRatBasis _ (R.toCSDOf h F.outSec)) v]
  have := (R.posH h).met v
  unfold metOf at this
  rw [this]
end GFam
namespace GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFam K)
def intOf (N : ∀ b, F.D b → Submodule (𝓞 K) F.V) : Submodule (𝓞 K) F.Forms :=
  Submodule.pi Set.univ fun b => (F.mem b).intOf (N b)
theorem mem_intOf (N : ∀ b, F.D b → Submodule (𝓞 K) F.V) (φ : F.Forms) :
    φ ∈ F.intOf N ↔ ∀ b d, ((φ b : (F.mem b).EqFun) : F.D b → F.V) d ∈ N b d := by
  unfold intOf
  rw [Submodule.mem_pi]
  exact ⟨fun H b => H b (Set.mem_univ b), fun H b _ => H b⟩
@[reducible] def withDel (N : ∀ b, F.D b → Submodule (𝓞 K) F.V) : GFam K := { F with Del := N }
end GFam
namespace GSD
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K)
theorem toFam_ok (h : S.Ok) : S.toFam.Ok := fun _ => h
theorem toFam_rat (R : S.Rat) : S.toFam.Rat := ⟨R.pair_rat, fun _ => R.act_rat, R.pos⟩
def famEq : S.toFam.Forms ≃ₗ[K] S.EqFun := LinearEquiv.funUnique Unit K S.EqFun
def famCl : S.toFam.Cl ≃ S.Cl := Equiv.uniqueSigma fun _ : Unit => S.Cl
theorem toFam_ipAt (h : S.Ok) (v : InfinitePlace K) (φ ψ : S.toFam.Forms) :
    S.toFam.ipAt (S.toFam_ok h) v φ ψ = S.ipAt h v (S.famEq φ) (S.famEq ψ) := by
  rw [GFam.ipAt_eq_sum, Fintype.sum_unique]
  rfl
theorem toFam_map_intOf (N : S.D → Submodule (𝓞 K) S.V) :
    (S.toFam.intOf fun _ => N).map (S.famEq.toLinearMap.restrictScalars (𝓞 K)) = S.intOf N := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact (S.toFam.mem_intOf (fun _ => N) ψ).mp hψ ()
  · intro hφ
    exact ⟨S.famEq.symm φ, (S.toFam.mem_intOf (fun _ => N) _).mpr fun _ => hφ, rfl⟩
theorem toFam_map_intDel : S.toFam.intDel.map (S.famEq.toLinearMap.restrictScalars (𝓞 K)) = S.intDel :=
  S.toFam_map_intOf S.Del
theorem toFam_map_intNab : S.toFam.intNab.map (S.famEq.toLinearMap.restrictScalars (𝓞 K)) = S.intNab :=
  S.toFam_map_intOf S.Nab
def isoFamOf (R : S.Rat) (h : S.Ok) (L' : Submodule (𝓞 K) S.toFam.Forms) (L : Submodule (𝓞 K) S.EqFun)
    (hL : L'.map (S.famEq.toLinearMap.restrictScalars (𝓞 K)) = L) :
    Formalism.L2.GlobalTheoryTheory.HLatOps.Iso (S.toFam.toH (S.toFam_ok h) L') (S.toH h L) where
  e := S.famEq
  map_L := hL
  norm := fun v x => by
    show normAt (S.hB h) (stdFrame (S.hGram h)) v (S.famEq x) =
      normAt (S.toFam.hB (S.toFam_ok h)) (stdFrame (S.toFam.hGram (S.toFam_ok h))) v x
    rw [normAt_eq_sqrt, normAt_eq_sqrt, R.maj_eq, (S.toFam_rat R).maj_eq, toFam_ipAt]
def isoFamDel (R : S.Rat) (h : S.Ok) :
    Formalism.L2.GlobalTheoryTheory.HLatOps.Iso (S.toFam.toH (S.toFam_ok h) S.toFam.intDel) (S.toH h S.intDel) :=
  S.isoFamOf R h _ _ S.toFam_map_intDel
def isoFamNab (R : S.Rat) (h : S.Ok) :
    Formalism.L2.GlobalTheoryTheory.HLatOps.Iso (S.toFam.toH (S.toFam_ok h) S.toFam.intNab) (S.toH h S.intNab) :=
  S.isoFamOf R h _ _ S.toFam_map_intNab
end GSD
section FormFam
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} {β : Type} [Fintype β] [DecidableEq β]
open Classical in

@[reducible] def formFam (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : β → LevFam X.E X.K n SG) : GFam X.K where
  β := β
  V := C.V
  ιV := VVIdx C.lam
  bV := C.bV
  pair := C.pair
  G b := FormG (Λ b)
  D _ := DecoSet X.E n ST SG
  actD b := formAct (Λ b)
  ρ b := formRho C (Λ b)
  Nab _ := C.Nab
  Del _ := C.Del
variable (C : CoefPk X n (DecoSet X.E n ST SG)) (Λ : β → LevFam X.E X.K n SG)
end FormFam
end Formalism.L2.Col


