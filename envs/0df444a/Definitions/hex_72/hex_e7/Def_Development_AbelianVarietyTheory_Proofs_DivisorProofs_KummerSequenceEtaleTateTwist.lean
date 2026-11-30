-- Prove2me | Definitions.hex_72.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwist
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerSequenceEtaleTateTwist
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T21:54:53.914202+00:00
-- url     : https://prove2.me/theorems/72e70014-bb2e-5165-a928-3656278a590f
-- title:
--   Kummer Sequence Etale Tate Twist
-- statement:
--   Definitions and structural lemmas for Kummer Sequence Etale Tate Twist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerSequenceEtaleTateTwist.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Definitions.hex_83.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigEtaleModuleSheafMonoEpiIffSectionsStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Theorems.hex_cb.hex_8f.Thm_GlobalTheory_EtC_PrimBasic_prim_basic
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.EtC.KummerSeq
variable (q : ℕ) [NeZero q]
abbrev ρ : ULift.{1} ℤ →+* ULift.{1} (ZMod q) :=
  (ULift.ringEquiv.symm : ZMod q ≃+* ULift.{1} (ZMod q)).toRingHom.comp
    ((Int.castRingHom (ZMod q)).comp (ULift.ringEquiv : ULift.{1} ℤ ≃+* ℤ).toRingHom)
variable {q}
def pu {A : Type} [CommRing A] (ζ : Prim q A) : Aˣ :=
  Units.ofPowEqOne ζ.1 q ((GlobalTheory.EtC.PrimBasic.prim_basic q A).1 ζ) (NeZero.ne q)
@[simp] theorem pu_val {A : Type} [CommRing A] (ζ : Prim q A) : (pu ζ : A) = ζ.1 := rfl
theorem pu_pow {A : Type} [CommRing A] (ζ : Prim q A) : pu ζ ^ q = 1 :=
  Units.ext (by simp [(GlobalTheory.EtC.PrimBasic.prim_basic q A).1 ζ])
def coefHom {A : Type} [CommRing A] (u : Aˣ) (hu : u ^ q = 1) : ZMod q →+ Additive Aˣ :=
  ZMod.lift q ⟨zmultiplesHom _ (Additive.ofMul u), by
    simp only [zmultiplesHom_apply, natCast_zsmul]
    rw [← ofMul_pow, hu, ofMul_one]⟩
theorem coefHom_apply {A : Type} [CommRing A] (u : Aˣ) (hu : u ^ q = 1) (c : ZMod q) :
    coefHom u hu c = c.val • Additive.ofMul u := by
  have : c = ((c.val : ℤ) : ZMod q) := by simp
  conv_lhs => rw [this]
  rw [coefHom, ZMod.lift_coe, zmultiplesHom_apply, natCast_zsmul]
theorem coefHom_one {A : Type} [CommRing A] (u : Aˣ) (hu : u ^ q = 1) : coefHom u hu 1 = Additive.ofMul u := by
  rw [coefHom, show (1 : ZMod q) = ((1 : ℤ) : ZMod q) from Int.cast_one.symm, ZMod.lift_coe]
  simp
theorem ulift_smul_eq {M : Type*} [AddCommGroup M] [Module (ULift.{1} (ZMod q)) M] (c : ULift.{1} (ZMod q)) (x : M) :
    c • x = c.down.val • x := by
  have : c = ((c.down.val : ℕ) : ULift.{1} (ZMod q)) := by
    refine ULift.ext _ _ ?_
    rw [ULift.down_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [this]
  rw [Nat.cast_smul_eq_nsmul]
def gHom (A : Type) [CommRing A] : (Prim q A →₀ ULift.{1} (ZMod q)) →+ Additive Aˣ :=
  Finsupp.liftAddHom fun ζ => (coefHom (pu ζ) (pu_pow ζ)).comp AddEquiv.ulift.toAddMonoidHom
theorem gHom_single (A : Type) [CommRing A] (ζ : Prim q A) (c : ULift.{1} (ZMod q)) :
    gHom A (Finsupp.single ζ c) = coefHom (pu ζ) (pu_pow ζ) c.down := by
  simp [gHom]; rfl
theorem gHom_smul (A : Type) [CommRing A] (c : ULift.{1} (ZMod q)) (x : Prim q A →₀ ULift.{1} (ZMod q)) :
    gHom A (c • x) = c.down.val • gHom A x := by
  rw [ulift_smul_eq, map_nsmul]
def gKer (A : Type) [CommRing A] : Submodule (ULift.{1} (ZMod q)) (Prim q A →₀ ULift.{1} (ZMod q)) where
  carrier := {x | gHom A x = 0}
  add_mem' {a b} ha hb := by simp_all
  zero_mem' := by simp
  smul_mem' c x hx := by
    show gHom A (c • x) = 0
    rw [gHom_smul, show gHom A x = 0 from hx, nsmul_zero]
theorem twRel_le_gKer (A : Type) [CommRing A] : twRel q 1 A ≤ gKer A := by
  refine Submodule.span_le.2 ?_
  rintro x ⟨ζ, ξ, a, h, rfl⟩
  show gHom A _ = 0
  have hu : pu ξ = pu ζ ^ (a : ZMod q).val := Units.ext (by simp [h])
  rw [map_sub, gHom_single, gHom_single, zpow_one]
  change coefHom (pu ξ) (pu_pow ξ) 1 - coefHom (pu ζ) (pu_pow ζ) (a : ZMod q) = 0
  rw [coefHom_one, coefHom_apply, hu, ofMul_pow, sub_self]
def kapA (A : Type) [CommRing A] : ((Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q 1 A) →+ Additive Aˣ :=
  QuotientAddGroup.lift (twRel q 1 A).toAddSubgroup (gHom A) (fun x hx => twRel_le_gKer A hx)
theorem kapA_mk (A : Type) [CommRing A] (x : Prim q A →₀ ULift.{1} (ZMod q)) :
    kapA A (Submodule.Quotient.mk x) = gHom A x := rfl
end GlobalTheory.EtC.KummerSeq
noncomputable section
namespace GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
theorem kapA_smul (A : Type) [CommRing A] (n : ℤ) (x : (Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q 1 A) :
    kapA A ((ULift.up.{1} (n : ZMod q)) • x) = n • kapA A x := by
  have : (ULift.up.{1} (n : ZMod q) : ULift.{1} (ZMod q)) = (n : ULift.{1} (ZMod q)) := by
    refine ULift.ext _ _ ?_
    rw [ULift.down_intCast]
  exact (congrArg (fun c => kapA A (c • x)) this).trans (by rw [Int.cast_smul_eq_zsmul, map_zsmul])
theorem pu_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ζ : Prim q A) :
    pu (ζ.map f) = Units.map f.toMonoidHom (pu ζ) := Units.ext rfl
theorem kapA_nat {A B : CommRingCat.{0}} (f : A ⟶ B) (x : (Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q 1 A) :
    kapA B (Submodule.mapQ _ _ (Finsupp.lmapDomain _ _ (Prim.map f.hom)) (twRel_le q 1 f.hom) x) =
      MonoidHom.toAdditive (Units.map f.hom.toMonoidHom) (kapA A x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [Submodule.mapQ_apply, kapA_mk, kapA_mk]
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
    | single ζ c =>
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, gHom_single, gHom_single, coefHom_apply,
        coefHom_apply, pu_map, map_nsmul]
      rfl
def kapL (A : CommRingCat.{0}) :
    (ModuleCat.restrictScalars.{1} (ρ q)).obj ((twF q 1).obj A) →ₗ[ULift.{1} ℤ] unitsF.obj A where
  toFun x := ULift.up (kapA A x)
  map_add' x y := congrArg ULift.up (map_add (kapA A) x y)
  map_smul' c x := congrArg ULift.up (kapA_smul A c.down x)
def kapN : twF q 1 ⋙ ModuleCat.restrictScalars.{1} (ρ q) ⟶ unitsF where
  app A :=
    letI : Module (ULift.{1} ℤ) ((twF q 1).obj A) := Module.compHom _ (ρ q)
    ModuleCat.ofHom (kapL A)
  naturality A B f := by
    ext x
    exact congrArg ULift.up (kapA_nat f x)
end GlobalTheory.EtC.KummerSeq
noncomputable section
namespace GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
abbrev Pz (q : ℕ) [NeZero q] : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} ℤ) :=
  Scheme.Γ ⋙ twF q 1 ⋙ ModuleCat.restrictScalars.{1} (ρ q)
abbrev eta (q : ℕ) [NeZero q] : Pz q ⟶ ((restr (Int.castRingHom (ZMod q))).obj (tw q 1)).obj :=
  Functor.whiskerRight (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q 1)) (ModuleCat.restrictScalars.{1} (ρ q))
instance : Presheaf.IsLocallyInjective Scheme.etaleTopology (eta q) :=
  ⟨fun x y h => (inferInstance : Presheaf.IsLocallyInjective Scheme.etaleTopology
    (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q 1))).equalizerSieve_mem x y h⟩
instance : Presheaf.IsLocallySurjective Scheme.etaleTopology (eta q) :=
  ⟨fun s => (inferInstance : Presheaf.IsLocallySurjective Scheme.etaleTopology
    (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q 1))).imageSieve_mem s⟩
abbrev phi0 (q : ℕ) [NeZero q] : Pz q ⟶ Gm.obj :=
  Functor.whiskerLeft Scheme.Γ kapN ≫ toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ unitsF)
abbrev Rt (q : ℕ) [NeZero q] : Shv ℤ := (restr (Int.castRingHom (ZMod q))).obj (tw q 1)
theorem kap_exists (q : ℕ) [NeZero q] :
    ∃ κ : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm, eta q ≫ κ.hom = phi0 q := by
  have hW : Scheme.etaleTopology.W (eta q) := GrothendieckTopology.W_of_isLocallyBijective _ _
  obtain ⟨f, hf⟩ := (hW Gm.obj Gm.cond).2 (phi0 q)
  exact ⟨⟨f⟩, hf⟩
end GlobalTheory.EtC.KummerSeq
noncomputable section
namespace GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
def kap (q : ℕ) [NeZero q] : (restr (Int.castRingHom (ZMod q))).obj (tw q 1) ⟶ Gm := (kap_exists q).choose
abbrev gen {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) : Sec (Rt q) U := twGen 1 ζ
end GlobalTheory.EtC.KummerSeq
noncomputable section
namespace GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
end GlobalTheory.EtC.KummerSeq
noncomputable section
namespace GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
end GlobalTheory.EtC.KummerSeq
noncomputable section
namespace GlobalTheory.EtC.KummerSeq
variable {q : ℕ} [NeZero q]
end GlobalTheory.EtC.KummerSeq


