-- Prove2me | Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:55:31.995278+00:00
-- url     : https://prove2.me/theorems/b4f5d40d-08a1-5953-9e4f-00a25b525d3d
-- title:
--   Equivariant Euclidean Complex
-- statement:
--   Definitions and structural lemmas for Equivariant Euclidean Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantEuclideanComplex.lean

import Mathlib
import Definitions.hex_75.hex_dd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxToPkgFamIn
import Definitions.hex_d4.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_RationalTransitionKernel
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField
open scoped Matrix InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.EquivariantEuclideanComplex
open Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Cx GlobalTheory.IndefiniteRowSideFullHecke.RationalTransitionKernel
section Lin
variable {K : Type} [Field K] [NumberField K] [StarRing K] (v : InfinitePlace K)
variable {E : Type} [AddCommGroup E] [Module ℂ E]
def RatRel {D n : ℕ} (f : (Fin D → ℂ) →ₗ[ℂ] E) (g : (Fin n → ℂ) →ₗ[ℂ] E) : Prop :=
  ∃ Y : Matrix (Fin D) (Fin n) K, Function.Bijective Y.mulVec ∧ g = f ∘ₗ cx v Y
end Lin
section Dict
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] {F : DefFam K G Pl0 T J}
def thetaOf (X : CxData F.amb) (t : T) : (Fin (F.R t).S.dim → ℂ) →ₗ[ℂ] X.EE :=
  lin fun k => X.Θ t (X.jR t ((F.R t).S.basis k))
def IsCoord {fc : DefSub F.amb → DefFace F.base} (cr : Crd F.amb fc) (b : Bool) (Zs : DefSub F.amb)
    (P : Subgroup G) (ψ : P →* Kˣ) : Prop :=
  ∀ t, Function.Injective (cr.toR Zs b t) ∧
    LinearMap.range (cr.toR Zs b t) = LinearMap.range ((F.R t).toF (F.lvl P ψ) (Zs.Z t))
def RowsBij (X : CxData F.amb) {fc : DefSub F.amb → DefFace F.base} (cr : Crd F.amb fc) (b : Bool) : Prop :=
  ∀ t, Function.Injective (X.iC cr b t) ∧ LinearMap.range (X.iC cr b t) = LinearMap.range (X.iC cr b F.μ0)
def MetricTie (X : CxData F.amb) : Prop :=
  ∀ t, ∃ c : ℝ, 0 < c ∧ ∀ x y : Fin (F.R t).S.dim → K,
    ⟪X.jR t ((F.R t).S.basis.equivFun.symm x), X.jR t ((F.R t).S.basis.equivFun.symm y)⟫_ℂ =
      (c : ℂ) * F.v0.embedding (hform (F.R t).S.H x y)
variable (X : CxData F.amb) {fc : DefSub F.amb → DefFace F.base} (cr : Crd F.amb fc) (b : Bool)
  (P : Subgroup G) (ψ : P →* Kˣ)
def EquivariantRat (ρ : Representation ℂ G X.EE) : Prop :=
  ∀ (t : T) (g : G), ∀ x ∈ (F.R t).goodF F.X, X.Θ t (X.jR t ((F.R t).r g x)) = ρ g (X.Θ t (X.jR t x))
end Dict
section Concrete
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (A : FamIn K G Pl0 T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G) (ψ1 : P1 →* Kˣ)
  (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)) (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs))
  (Zsc : DefSub A.fam.amb → IndefScale A.fam.base)
end Concrete
section Onto
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] (F : DefFam K G Pl0 T J)
  {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE]
  (Θ : ∀ t : T, (Fin (F.R t).S.dim → ℂ) →ₗ[ℂ] EE)
def fr (t : T) : Matrix (Fin (F.R t).S.dim) (Fin (F.R t).S.dim) ℂ := frameOf ((F.R t).S.H.map F.v0.embedding)
def toEuc (t : T) : (Fin (F.R t).S.dim → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin (F.R t).S.dim) :=
  (WithLp.linearEquiv 2 ℂ (Fin (F.R t).S.dim → ℂ)).symm.toLinearMap ∘ₗ (fr F t)⁻¹.mulVecLin
def ofEuc (t : T) : EuclideanSpace ℂ (Fin (F.R t).S.dim) →ₗ[ℂ] (Fin (F.R t).S.dim → ℂ) :=
  (fr F t).mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℂ (Fin (F.R t).S.dim → ℂ)).toLinearMap
def cxOf : CxData F.amb where
  FC t := EuclideanSpace ℂ (Fin (F.R t).S.dim)
  jR t := (toEuc F t).comp ((cptL F.v0.embedding _).comp
    ((F.R t).S.basis.equivFun : (F.R t).S.Forms →ₗ[K] (Fin (F.R t).S.dim → K)))
  EE := EE
  Θ t := Θ t ∘ₗ ofEuc F t
  EEp _ := ⊤
  EEl _ := ⊤
  FLC _ _ := EuclideanSpace ℂ (Fin 0)
  jL _ _ := 0
  W _ := EuclideanSpace ℂ (Fin 0)
  θ' _ _ := 0
  Wp _ _ := ⊤
  dW _ _ := 0
  WC _ _ _ := EuclideanSpace ℂ (Fin 0)
  bW _ _ _ _ := 0
  eW _ _ := 0
  M _ _ := ⊤
  nP _ := 1
  μ _ := F.μ0
  Tw := ∅
  κ _ := 1
  lam _ _ _ _ := 1
  err0 _ _ := 0
variable {F} {s : ℕ} (hF : F.Ok s)
include hF
end Onto
example {K : Type} [Field K] (σ : K →+* ℂ) :
    IsRat σ (relMat (0 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) LinearMap.id) := by
  intro i k
  refine ⟨0, ?_⟩
  have h : ¬ ∃ y, (0 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) y = Pi.single k 1 := by
    rintro ⟨y, hy⟩
    simpa using congrFun hy k
  simp only [relMat, Matrix.of_apply, LinearMap.id_apply, solve, dif_neg h, map_zero, Pi.zero_apply]
end GlobalTheory.EquivariantEuclideanComplex


