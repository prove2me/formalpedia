-- Prove2me | Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
-- name    : Formalism_LocalToGlobal_Columns_GFamSH
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:44:57.629152+00:00
-- url     : https://prove2.me/theorems/97da08ad-0b3d-5e82-8c94-2ce41a6223d7
-- title:
--   GFam SH
-- statement:
--   Definitions and structural lemmas for GFam SH, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/GFamSH.lean

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
namespace GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
@[reducible] def toCSD (h : F.Ok) : CSD K := F.toCSDOf h F.sec
abbrev outSec : ∀ b, (F.mem b).Sec := fun b => (F.sec b)
abbrev rep (c : F.Cl) : F.D c.1 := (F.sec c.1).rep c.2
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
variable {F} in
theorem Rat.mem (R : F.Rat) (b : F.β) : (F.mem b).Rat := ⟨R.pair_rat, R.act_rat b, R.pos⟩
theorem hB_equivFun (h : F.Ok) (φ : F.Forms) : (F.hB h).equivFun φ = F.hCoord h φ := by
  funext i
  simp [hB, GFam.coordOf, res]
variable {F}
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
def evRep (h : F.Ok) : F.Forms →ₗ[K] (F.Cl → F.V) := (F.toCSD h).Forms.subtype ∘ₗ (F.res h).toLinearMap
variable {F}
end GFamS
namespace GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
def intOf (N : ∀ b, F.D b → Submodule (𝓞 K) F.V) : Submodule (𝓞 K) F.Forms :=
  Submodule.pi Set.univ fun b => (F.mem b).intOf (N b)
@[reducible] def withDel (N : ∀ b, F.D b → Submodule (𝓞 K) F.V) : GFamS K :=
  { toGFam := { F.toGFam with Del := N }, sec := fun b => { rep := (F.sec b).rep, spec := (F.sec b).spec } }
end GFamS
end Formalism.L2.Col


