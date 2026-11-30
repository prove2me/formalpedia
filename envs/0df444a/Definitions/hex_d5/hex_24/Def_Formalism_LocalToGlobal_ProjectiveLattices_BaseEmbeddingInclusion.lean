-- Prove2me | Definitions.hex_d5.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_BaseEmbeddingInclusion
-- name    : Formalism_LocalToGlobal_ProjectiveLattices_BaseEmbeddingInclusion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:04:51.40143+00:00
-- url     : https://prove2.me/theorems/d524b424-5fce-40ae-a4d0-6a846e9af017
-- title:
--   Base Embedding Inclusion
-- statement:
--   Definitions and structural lemmas for Base Embedding Inclusion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/BaseEmbeddingInclusion.lean

import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
namespace Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped TensorProduct
section Ext
variable {K L : Type} [Field K] [Field L] [Algebra K L] {M : Type} [AddCommGroup M] [Module K M]
  {W : Type} [AddCommGroup W] [Module ℂ W]
def extJ (σ : L →+* ℂ) (jK : M →ₛₗ[σ.comp (algebraMap K L)] W) : L ⊗[K] M →ₛₗ[σ] W :=
  letI : Module K W := Module.compHom W (σ.comp (algebraMap K L))
  let B : L →ₗ[K] M →ₗ[K] W := LinearMap.mk₂ K (fun a m => σ a • jK m)
    (fun a a' m => by rw [map_add, add_smul])
    (fun k a m => by
      show σ (k • a) • jK m = (σ (algebraMap K L k)) • (σ a • jK m)
      rw [Algebra.smul_def, map_mul, mul_smul])
    (fun a m m' => by rw [map_add, smul_add])
    (fun k a m => by
      show σ a • jK (k • m) = (σ (algebraMap K L k)) • (σ a • jK m)
      rw [map_smulₛₗ, RingHom.comp_apply, smul_comm])
  { toFun := TensorProduct.lift B
    map_add' := map_add _
    map_smul' := fun a x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul b m =>
        rw [TensorProduct.smul_tmul', TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        show σ (a • b) • jK m = σ a • (σ b • jK m)
        rw [smul_eq_mul, map_mul, mul_smul]
      | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }
def incl : M →ₗ[K] L ⊗[K] M := TensorProduct.mk K L M 1
theorem incl_injective : Function.Injective (incl (K := K) (L := L) (M := M)) := by
  have h1 : Function.Injective ((Algebra.linearMap K L).rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap K L).injective
  have h2 : (incl (K := K) (L := L) (M := M)) =
      ((Algebra.linearMap K L).rTensor M).comp (TensorProduct.lid K M).symm.toLinearMap := by
    ext m; simp [incl]
  rw [h2]
  exact h1.comp (TensorProduct.lid K M).symm.injective
end Ext
section Forms
variable {K : Type} [Field K] {LL : Type} [Field LL] [NumberField LL] [Algebra K LL]
variable {C : Type} [AddCommGroup C] [Module K C] {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
  {D : D7}
def rhoOf (LL : Type) [Field LL] [Algebra K LL] {G0 : Type} [Group G0] (ρC : G0 →* (C →ₗ[K] C)) :
    G0 →* (LL ⊗[K] C →ₗ[LL] LL ⊗[K] C) where
  toFun g := (ρC g).baseChange LL
  map_one' := by rw [map_one]; exact LinearMap.baseChange_one _ _
  map_mul' g g' := by rw [map_mul]; exact LinearMap.baseChange_mul _ _
def formsLOf (Comp : (LL →+* ℂ) → Type) (X : ∀ σ, Comp σ → Data E r) (la : ∀ σ c, Wt (X σ c).Ψ r)
    (rd : ∀ σ : LL →+* ℂ, C →ₛₗ[σ.comp (algebraMap K LL)] FDSec (X σ)) (V : (LL →+* ℂ) → HSp D)
    (dict : ∀ σ, GA D (V σ) → Σ k, Frame (X σ k).Ψ r) (mu : ∀ σ, GA D (V σ) → ℂ)
    (hL2 : ∀ σ, JMemL2 (V σ) (σ.comp (algebraMap K LL)) (rd σ) (dict σ) (mu σ))
    (hRd : ∀ σ, RdHolCusp (σ.comp (algebraMap K LL)) (la σ) (rd σ))
    [NumberField K] (Pt : HeightOneSpectrum (𝓞 K) → Type) (nrmC : ∀ lp, Pt lp → C → ℝ)
    (h0 : ∀ lp y f, 0 ≤ nrmC lp y f) (hz : ∀ lp y, nrmC lp y 0 = 0)
    (ha : ∀ lp y f g, nrmC lp y (f + g) ≤ max (nrmC lp y f) (nrmC lp y g))
    (hs : ∀ lp y (x : K) f, nrmC lp y (x • f) = FinitePlace.mk lp x * nrmC lp y f)
    {G0 : Type} [Group G0] (ρC : G0 →* (C →ₗ[K] C)) (chiC : G0 →* Kˣ) :
    Formalism.IndefR.Arith.FormsL LL K (LL ⊗[K] C) (fun σ => ↥(SS (V σ) (la σ) (dict σ) (mu σ))) G0 where
  WK := LinearMap.range (incl (K := K) (L := LL) (M := C))
  Pt := Pt
  nrm lp y w := nrmC lp y ((LinearEquiv.ofInjective _ incl_injective).symm w)
  nrm_nonneg lp y w := h0 lp y _
  nrm_zero lp y := by rw [map_zero]; exact hz lp y
  nrm_add lp y w w' := by rw [map_add]; exact ha lp y _ _
  nrm_smul lp y x w := by rw [map_smul]; exact hs lp y x _
  towKs := inferInstance
  ρ := rhoOf LL ρC
  chi := (Units.map (algebraMap K LL).toMonoidHom).comp chiC
  j σ := extJ σ (jSS (V σ) (σ.comp (algebraMap K LL)) (la σ) (rd σ) (dict σ) (mu σ) (hL2 σ) (hRd σ))
def mapX {WL : Type} [AddCommGroup WL] [Module LL WL] [Module K WL] [NumberField K]
    {W W' : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
    [∀ σ, NormedAddCommGroup (W' σ)] [∀ σ, InnerProductSpace ℂ (W' σ)] {G0 : Type} [Group G0]
    (A : Formalism.IndefR.Arith.FormsL LL K WL W G0) (u : ∀ σ, W σ ≃ₗ[ℂ] W' σ) :
    Formalism.IndefR.Arith.FormsL LL K WL W' G0 :=
  { A with j := fun σ => (u σ).toLinearMap.comp (A.j σ) }
def BaseEmbeddingInclusion (F : IntermediateField ℚ ℂ) [Algebra F LL] (σ₀ : LL →+* ℂ) : Prop :=
  ∀ x : F, σ₀ (algebraMap F LL x) = (x : ℂ)
end Forms
end Formalism.L2.Pj


