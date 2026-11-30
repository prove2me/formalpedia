-- Prove2me | Definitions.hex_cd.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
-- name    : Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_CoreBC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T03:30:31.316024+00:00
-- url     : https://prove2.me/theorems/cdf58907-a703-484b-994f-a57883cfd167
-- title:
--   Core BC
-- statement:
--   Definitions and structural lemmas for Core BC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/CoreBC.lean

import Definitions.hex_b4.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_GoodPartLeTypeSubspace
import Definitions.hex_ca.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_Objects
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
open NumberField TensorProduct
namespace Formalism.IndefR.NX.BC
def BCW (_Ks L0 L : Type) [Field L0] [Field L] [Algebra L0 L] (WL : Type) [AddCommGroup WL] [Module L0 WL] :
    Type :=
  L ⊗[L0] WL
def Wbc (L0 L : Type) [Field L0] [Field L] [Algebra L0 L] (W : (L0 →+* ℂ) → Type) (σ : L →+* ℂ) : Type :=
  W (σ.comp (algebraMap L0 L))
section Gen
variable (Ks L0 L : Type) [Field L0] [Field Ks] [Field L] [Algebra Ks L0] [Algebra L0 L] [Algebra Ks L]
  [IsScalarTower Ks L0 L]
variable (WL : Type) [AddCommGroup WL] [Module L0 WL] [Module Ks WL] [IsScalarTower Ks L0 WL]
instance acgBCW : AddCommGroup (BCW Ks L0 L WL) := inferInstanceAs (AddCommGroup (L ⊗[L0] WL))
instance modL : Module L (BCW Ks L0 L WL) := inferInstanceAs (Module L (L ⊗[L0] WL))
instance modKs : Module Ks (BCW Ks L0 L WL) := Module.compHom _ (algebraMap Ks L)
instance towKsL : IsScalarTower Ks L (BCW Ks L0 L WL) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
def incl : WL →ₗ[Ks] BCW Ks L0 L WL where
  toFun x := ((1 : L) ⊗ₜ[L0] x : L ⊗[L0] WL)
  map_add' x y := TensorProduct.tmul_add _ _ _
  map_smul' c x := by
    change ((1 : L) ⊗ₜ[L0] (c • x) : L ⊗[L0] WL) = (algebraMap Ks L c • ((1 : L) ⊗ₜ[L0] x) : L ⊗[L0] WL)
    rw [← algebraMap_smul L0 c x, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
      smul_eq_mul, mul_one, mul_one, ← IsScalarTower.algebraMap_apply]
theorem incl_injective : Function.Injective (incl Ks L0 L WL) := by
  obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L0 L)
    (LinearMap.ker_eq_bot.mpr (algebraMap L0 L).injective)
  have h1 : f 1 = 1 := by
    have := LinearMap.congr_fun hf 1
    simpa using this
  intro x y hxy
  have h := congrArg (fun t : L ⊗[L0] WL => TensorProduct.lid L0 WL (LinearMap.rTensor WL f t)) hxy
  change TensorProduct.lid L0 WL (LinearMap.rTensor WL f ((1 : L) ⊗ₜ[L0] x)) =
    TensorProduct.lid L0 WL (LinearMap.rTensor WL f ((1 : L) ⊗ₜ[L0] y)) at h
  rwa [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul, h1,
    one_smul, one_smul] at h
variable {W : (L0 →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
instance nWbc (σ : L →+* ℂ) : NormedAddCommGroup (Wbc L0 L W σ) :=
  inferInstanceAs (NormedAddCommGroup (W (σ.comp (algebraMap L0 L))))
instance ipWbc (σ : L →+* ℂ) : InnerProductSpace ℂ (Wbc L0 L W σ) :=
  inferInstanceAs (InnerProductSpace ℂ (W (σ.comp (algebraMap L0 L))))
variable {Ks L0 L WL}
def jBil (jj : ∀ τ : L0 →+* ℂ, WL →ₛₗ[τ] W τ) (σ : L →+* ℂ) : L →+ WL →+ W (σ.comp (algebraMap L0 L)) :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun x => σ a • jj (σ.comp (algebraMap L0 L)) x)
    (fun x y => by simp only [map_add, smul_add]))
    (fun a b => by ext x; simp only [map_add, add_smul, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply])
theorem jBil_apply (jj : ∀ τ : L0 →+* ℂ, WL →ₛₗ[τ] W τ) (σ : L →+* ℂ) (a : L) (x : WL) :
    jBil jj σ a x = σ a • jj (σ.comp (algebraMap L0 L)) x := rfl
theorem jBil_balanced (jj : ∀ τ : L0 →+* ℂ, WL →ₛₗ[τ] W τ) (σ : L →+* ℂ) (r : L0) (a : L) (x : WL) :
    jBil jj σ (r • a) x = jBil jj σ a (r • x) := by
  rw [jBil_apply, jBil_apply, LinearMap.map_smulₛₗ, Algebra.smul_def, map_mul, mul_smul, smul_comm]
  rfl
def jAdd (jj : ∀ τ : L0 →+* ℂ, WL →ₛₗ[τ] W τ) (σ : L →+* ℂ) : L ⊗[L0] WL →+ W (σ.comp (algebraMap L0 L)) :=
  TensorProduct.liftAddHom (jBil jj σ) (jBil_balanced jj σ)
theorem jAdd_tmul (jj : ∀ τ : L0 →+* ℂ, WL →ₛₗ[τ] W τ) (σ : L →+* ℂ) (a : L) (x : WL) :
    jAdd jj σ (a ⊗ₜ[L0] x) = σ a • jj (σ.comp (algebraMap L0 L)) x :=
  TensorProduct.liftAddHom_tmul _ _ _ _
def jbc (jj : ∀ τ : L0 →+* ℂ, WL →ₛₗ[τ] W τ) (σ : L →+* ℂ) : BCW Ks L0 L WL →ₛₗ[σ] Wbc L0 L W σ where
  toFun t := jAdd jj σ t
  map_add' := map_add _
  map_smul' c t := by
    change jAdd jj σ (c • (show L ⊗[L0] WL from t)) = σ c • jAdd jj σ t
    induction (show L ⊗[L0] WL from t) using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul a x =>
      rw [TensorProduct.smul_tmul', jAdd_tmul, jAdd_tmul, smul_eq_mul, map_mul, mul_smul]
      try rfl
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
end Gen
section Forms
variable {Ks L0 : Type} [Field L0] [NumberField L0] [Field Ks] [NumberField Ks] [Algebra Ks L0]
variable (L : Type) [Field L] [NumberField L] [Algebra L0 L] [Algebra Ks L] [IsScalarTower Ks L0 L]
variable {WL : Type} [AddCommGroup WL] [Module L0 WL] [Module Ks WL] [IsScalarTower Ks L0 WL]
variable {W : (L0 →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G0 : Type} [Group G0]
instance modOL : Module (𝓞 L) (BCW Ks L0 L WL) := Module.compHom _ (algebraMap (𝓞 L) L)
instance towOL : IsScalarTower (𝓞 L) L (BCW Ks L0 L WL) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
instance modOKs : Module (𝓞 Ks) (BCW Ks L0 L WL) :=
  Module.compHom _ ((algebraMap Ks L).comp (algebraMap (𝓞 Ks) Ks))
instance towOKs : IsScalarTower (𝓞 Ks) Ks (BCW Ks L0 L WL) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
variable (A : Arith.FormsL L0 Ks WL W G0)
def WKbc : Submodule Ks (BCW Ks L0 L WL) := A.WK.map (incl Ks L0 L WL)
def wkEquiv : A.WK ≃ₗ[Ks] WKbc L A := Submodule.equivMapOfInjective _ (incl_injective Ks L0 L WL) A.WK
def bc : Arith.FormsL L Ks (BCW Ks L0 L WL) (Wbc L0 L W) G0 where
  WK := WKbc L A
  Pt := A.Pt
  nrm lp y f := A.nrm lp y ((wkEquiv L A).symm f)
  nrm_nonneg lp y f := A.nrm_nonneg lp y _
  nrm_zero lp y := by rw [map_zero]; exact A.nrm_zero lp y
  nrm_add lp y f g := by rw [map_add]; exact A.nrm_add lp y _ _
  nrm_smul lp y a f := by rw [map_smul]; exact A.nrm_smul lp y a _
  towKs := inferInstance
  ρ := ((Module.End.baseChangeHom L0 L WL).toMonoidHom.comp A.ρ : G0 →* Module.End L (L ⊗[L0] WL))
  chi := (Units.map (algebraMap L0 L).toMonoidHom).comp A.chi
  j σ := jbc (Ks := Ks) A.j σ
def wkE : A.WK ≃ₗ[Ks] (bc L A).WK := wkEquiv L A
def fmBC (K : Type) [Field K] [Algebra Ks K] : K ⊗[Ks] A.WK ≃ₗ[K] K ⊗[Ks] (bc L A).WK :=
  LinearEquiv.baseChange Ks K _ _ (wkE L A)
variable [Module (𝓞 L0) WL] [IsScalarTower (𝓞 L0) L0 WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
  [Fintype G0]
end Forms
section Rec
open Formalism.BasicNotions
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂}
def ιOf (C : Core.RatCore) (eL : C.L0 ≃+* ↥LL0) : C.L0 →+* what₂.LL :=
  (algebraMap (↥LL0) what₂.LL).comp eL.toRingHom
abbrev baseFieldAlgebra (C : Core.RatCore) (eL : C.L0 ≃+* ↥LL0) : Algebra C.L0 what₂.LL := (ιOf C eL).toAlgebra
abbrev algKsLL (C : Core.RatCore) (eL : C.L0 ≃+* ↥LL0) : Algebra C.Ks what₂.LL :=
  ((ιOf C eL).comp (algebraMap C.Ks C.L0)).toAlgebra
theorem towKsLL (C : Core.RatCore) (eL : C.L0 ≃+* ↥LL0) :
    letI := baseFieldAlgebra C eL
    letI := algKsLL C eL
    IsScalarTower C.Ks C.L0 what₂.LL :=
  letI := baseFieldAlgebra C eL
  letI := algKsLL C eL
  IsScalarTower.of_algebraMap_eq fun _ => rfl
def ofCore (tw : NTw R H what₂ LL0 N) (C : Core.RatCore) (eL : C.L0 ≃+* ↥LL0) (eG : C.G ≃* G0g N) : RatDat tw :=
  letI := baseFieldAlgebra C eL
  letI := algKsLL C eL
  haveI := towKsLL C eL
  { Ks := C.Ks
    WL := fun j => BCW C.Ks C.L0 what₂.LL (C.WL j)
    modWL := fun j => modL C.Ks C.L0 what₂.LL (C.WL j)
    modKsWL := fun j => modKs C.Ks C.L0 what₂.LL (C.WL j)
    towWL := fun j => towKsL C.Ks C.L0 what₂.LL (C.WL j)
    modOLLWL := fun _ => modOL what₂.LL
    towOLLWL := fun _ => towOL what₂.LL
    modOKsWL := fun _ => modOKs what₂.LL
    towOKsWL := fun _ => towOKs what₂.LL
    W := fun j => Wbc C.L0 what₂.LL (C.W j)
    G := C.G
    eG := eG
    A := fun j => bc what₂.LL (C.A j)
    kKs := eL.toRingHom.comp (algebraMap C.Ks C.L0)
    kKs_spec := fun _ => rfl }
def rdTw (tw : NTw R H what₂ LL0 N) (i : tw.Tw) (b : Bool) : ↥LL0 →+* FractionRing (tw.O i) :=
  (IsFractionRing.map (A := tw.O0 i) (B := tw.O i) (K := FractionRing (tw.O0 i)) (L := FractionRing (tw.O i))
    (tw.O_inj i)).comp (if b then tw.emb0 i else tw.emb0b i)
abbrev withTw (tw : NTw R H what₂ LL0 N) (C : Core.RatCore) (eL : C.L0 ≃+* ↥LL0) : Core.RatCore where
  L0 := C.L0
  Ks := C.Ks
  Tw := tw.Tw
  O := tw.O
  fractionRingMaps i b := (rdTw tw i b).comp eL.toRingHom
  G := C.G
  WL := C.WL
  W := C.W
  A := C.A
instance modFmCoreW (tw : NTw R H what₂ LL0 N) (C : Core.RatCore) (eL : C.L0 ≃+* ↥LL0) (i : tw.Tw) (j : ℕ)
    (b : Bool) : Module (FractionRing (tw.O i)) (Core.Fm (withTw tw C eL) i j b) :=
  Core.modFmK (withTw tw C eL) i j b
def fmEquiv (tw : NTw R H what₂ LL0 N) (C : Core.RatCore) (eL : C.L0 ≃+* ↥LL0) (eG : C.G ≃* G0g N)
    (i : tw.Tw) (j : ℕ) (b : Bool) :
    Core.Fm (withTw tw C eL) i j b ≃ₗ[FractionRing (tw.O i)] Fm (ofCore tw C eL eG) i j b :=
  letI := baseFieldAlgebra C eL
  letI := algKsLL C eL
  haveI := towKsLL C eL
  letI : Algebra C.Ks (Core.KB (withTw tw C eL) i b) := (Core.ιK (withTw tw C eL) i b).toAlgebra
  fmBC what₂.LL (C.A j) (Core.KB (withTw tw C eL) i b)
end Rec
section Test
def testA : Arith.FormsL ℚ ℚ ℚ (fun _ => ℂ) Unit where
  WK := ⊤
  Pt _ := Empty
  nrm _ _ _ := 0
  nrm_nonneg _ _ _ := le_rfl
  nrm_zero _ _ := rfl
  nrm_add _ _ _ _ := by simp
  nrm_smul _ _ _ _ := by simp
  towKs := inferInstance
  ρ := 1
  chi := 1
  j σ := { toFun := σ, map_add' := map_add σ, map_smul' := fun c x => by simp [smul_eq_mul] }
example : Arith.FormsL ℚ ℚ (BCW ℚ ℚ ℚ ℚ) (Wbc ℚ ℚ fun _ => ℂ) Unit := bc ℚ testA
end Test
section BsupMap
open Formalism.BasicNotions
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} [NumberField what₂.LL] [StarRing what₂.LL]
  {LL0 : IntermediateField ℚ what₂.LL} {N : NData R H what₂}
end BsupMap
end Formalism.IndefR.NX.BC


