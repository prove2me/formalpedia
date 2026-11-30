-- Prove2me | Definitions.hex_4d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordMapBasisFun
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:52:47.333342+00:00
-- url     : https://prove2.me/theorems/4d894f76-5bb4-4e94-b5bc-6ec0720391c8
-- title:
--   Coord Map Basis Fun
-- statement:
--   Definitions and structural lemmas for Coord Map Basis Fun, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CoordMapBasisFun.lean

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.BasicNotions NumberField
namespace GlobalTheory.ProvRowSide
section Std
variable (K : Type) [Field K] [NumberField K] [StarRing K]
def stdHLat (n : ℕ) (L : Submodule (𝓞 K) (Fin n → K)) : HLat K where
  V := Fin n → K
  ι := Fin n
  b := Pi.basisFun K (Fin n)
  X := fun _ => 1
  L := L
theorem stdHLat_frames (n : ℕ) (L : Submodule (𝓞 K) (Fin n → K)) (v : InfinitePlace K) :
    IsUnit ((stdHLat K n L).X v).det := by
  show IsUnit (1 : Matrix (Fin n) (Fin n) ℂ).det
  simp
variable {K}
def coordMap (e : K →+* ℂ) {W : Type} [AddCommGroup W] [Module ℂ W] {n : ℕ} (c : Fin n → W) :
    (Fin n → K) →ₛₗ[e] W where
  toFun x := ∑ i, e (x i) • c i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]
set_option linter.unusedSectionVars false in
theorem coordMap_basisFun (e : K →+* ℂ) {W : Type} [AddCommGroup W] [Module ℂ W] {n : ℕ} (c : Fin n → W)
    (i : Fin n) : coordMap e c (Pi.basisFun K (Fin n) i) = c i := by
  simp [coordMap, Pi.single_apply, apply_ite e, ite_smul]
theorem normAt_one (e : K →+* ℂ) {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}
    (c : OrthonormalBasis (Fin n) ℂ W) (x : Fin n → K) :
    Formalism.HermitianLatticesTheory.normAt (Pi.basisFun K (Fin n)) (fun _ => 1) (InfinitePlace.mk e) x = ‖coordMap e c x‖ := by
  have h1 : coordMap e c x = c.repr.symm (WithLp.toLp 2 (fun i => e (x i))) := by
    rw [← c.sum_repr_symm]; rfl
  rw [h1, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
  unfold Formalism.HermitianLatticesTheory.normAt Formalism.HermitianLatticesTheory.cnorm Formalism.HermitianLatticesTheory.fcoord Formalism.HermitianLatticesTheory.vecAt
  simp [InfinitePlace.norm_embedding_eq, InfinitePlace.apply]
end Std
section WithRRDef
variable {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
def rrLat (S : RowSide D EE) : Submodule (𝓞 D.what₂.LL) S.RR.V where
  carrier := {x | ∀ w : D.what₂.places.Pl, ∃ d : 𝓞 D.what₂.LL, d ∉ (D.plEq w).asIdeal ∧
    d • x ∈ Submodule.span (𝓞 D.what₂.LL) {y | S.jEE y ∈ S.RRset (D.what₂.muAt w)}}
  zero_mem' := fun w => ⟨1, fun h => (D.plEq w).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  add_mem' := by
    intro x y hx hy w
    obtain ⟨d, hd, hdx⟩ := hx w
    obtain ⟨d', hd', hdy⟩ := hy w
    refine ⟨d * d', fun h => ((D.plEq w).isPrime.mem_or_mem h).elim hd hd', ?_⟩
    rw [smul_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ hdx
    · rw [mul_smul]; exact Submodule.smul_mem _ _ hdy
  smul_mem' := by
    intro a x hx w
    obtain ⟨d, hd, hdx⟩ := hx w
    refine ⟨d, hd, ?_⟩
    rw [smul_comm]; exact Submodule.smul_mem _ _ hdx
def withRRDef (S : RowSide D EE) : RowSide D EE :=
  { S with RR := { S.RR with L := rrLat S } }
end WithRRDef
section Small
variable (D : D7) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  {n : ℕ} (c : OrthonormalBasis (Fin n) ℂ EE)
def multDim (n j : ℕ) : ℕ := if j = 0 then n else 0
theorem multDim_top (n : ℕ) : multDim n D.R.m = 0 := by
  have := D.R.two_le_m
  unfold multDim; rw [if_neg (by omega)]
def smallSide : RowSide D EE where
  Amb := fun _ => EuclideanSpace ℂ (Fin 0)
  Mult := fun _ j => EuclideanSpace ℂ (Fin (multDim n j))
  multZero := fun _ => c.repr.symm
  multTop := fun _ => LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finCongr (multDim_top D n))
  io := fun _ _ => 0
  Mtilde := fun _ => ⟨∅, Subsingleton.elim _ _⟩
  cen := fun _ =>
    { toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _
      commutes' := fun _ => Subsingleton.elim _ _ }
  eOp := fun _ => 0
  eOp_idem := fun _ => Subsingleton.elim _ _
  eOp_sa := fun _ => LinearMap.IsSymmetric.zero
  eOp_tie := fun _ => Subsingleton.elim _ _
  RR := stdHLat D.what₂.LL n ⊥
  RR_frames := stdHLat_frames _ _ _
  jEE := coordMap D.what₂.embLL c
  jEE_basis := by
    have h : (fun i : Fin n => coordMap D.what₂.embLL c (Pi.basisFun D.what₂.LL (Fin n) i)) = c.toBasis := by
      funext i; rw [coordMap_basisFun]; simp
    refine ⟨?_, ?_⟩
    · show LinearIndependent ℂ (fun i : Fin n => coordMap D.what₂.embLL c (Pi.basisFun D.what₂.LL (Fin n) i))
      rw [h]; exact c.toBasis.linearIndependent
    · show Submodule.span ℂ (Set.range
        (fun i : Fin n => coordMap D.what₂.embLL c (Pi.basisFun D.what₂.LL (Fin n) i))) = ⊤
      rw [h]; exact c.toBasis.span_eq
  jEE_norm := fun x => normAt_one D.what₂.embLL c x
def smallAmbForm : AmbForm D (withRRDef (smallSide D c)) where
  MtH := fun _ => stdHLat D.what₂.LL 0 ⊤
  jAmb := fun _ => (0 : (Fin 0 → D.what₂.LL) →ₛₗ[D.what₂.embLL] EuclideanSpace ℂ (Fin 0))
  MtH_good := fun _ _ => ⟨stdHLat_frames _ _ _,
    by
      show (⊤ : Submodule (𝓞 D.what₂.LL) (Fin 0 → D.what₂.LL)).FG
      rw [Subsingleton.elim (⊤ : Submodule (𝓞 D.what₂.LL) (Fin 0 → D.what₂.LL)) ⊥]
      exact Submodule.fg_bot,
    Subsingleton.elim (α := Submodule D.what₂.LL (Fin 0 → D.what₂.LL)) _ _⟩
  jAmb_basis := fun _ _ => ⟨linearIndependent_empty_type (ι := Fin 0),
    Subsingleton.elim (α := Submodule ℂ (EuclideanSpace ℂ (Fin 0))) _ _⟩
  jAmb_lat := fun _ _ _ => ⟨fun _ => ⟨fun _ => 0, Subsingleton.elim (α := EuclideanSpace ℂ (Fin 0)) _ _⟩,
    fun _ => trivial⟩
  jAmb_gen := fun _ _ _ _ => ⟨0, Subsingleton.elim (α := EuclideanSpace ℂ (Fin 0)) _ _⟩
  jAmb_norm := fun _ _ x => by
    refine (normAt_one D.what₂.embLL (EuclideanSpace.basisFun (Fin 0) ℂ) x).trans ?_
    exact congrArg norm (Subsingleton.elim (α := EuclideanSpace ℂ (Fin 0)) _ _)
end Small
def smallLevelSide (D : D7) : BaseLevelRowSide D := ⟨withRRDef (smallSide D D.what₂.onb0)⟩
end GlobalTheory.ProvRowSide
end


