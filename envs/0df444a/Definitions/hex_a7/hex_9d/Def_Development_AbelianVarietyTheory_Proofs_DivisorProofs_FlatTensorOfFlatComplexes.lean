-- Prove2me | Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:26.13167+00:00
-- url     : https://prove2.me/theorems/a79da264-0b57-5899-8874-9c5ac44de7eb
-- title:
--   Flat Tensor Of Flat Complexes
-- statement:
--   Definitions and structural lemmas for Flat Tensor Of Flat Complexes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatTensorOfFlatComplexes.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
namespace GlobalTheory.EtC.FlatTens
section Loc
variable {U : Scheme.{0}}
theorem loc_mono {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : ∀ V g, P V g → Q V g) (hP : Loc U P) : Loc U Q := by
  obtain ⟨S, hS, hP⟩ := hP
  exact ⟨S, hS, fun V g hg => h V g (hP V g hg)⟩
theorem loc_of_forall {P : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (h : ∀ V g, P V g) : Loc U P :=
  ⟨⊤, Scheme.etaleTopology.top_mem U, fun V g _ => h V g⟩
theorem loc_and {P Q : ∀ V : Scheme.{0}, (V ⟶ U) → Prop} (hP : Loc U P) (hQ : Loc U Q) :
    Loc U fun V g => P V g ∧ Q V g := by
  obtain ⟨S, hS, hP⟩ := hP
  obtain ⟨T, hT, hQ⟩ := hQ
  exact ⟨S ⊓ T, Scheme.etaleTopology.intersection_covering hS hT, fun V g hg => ⟨hP V g hg.1, hQ V g hg.2⟩⟩
end Loc
variable {R : Type} [CommRing R]
def locZero (M : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) (U : Scheme.{0}) : Submodule (ULift.{1} R) (M.obj (op U)) where
  carrier := {x | Loc U fun V g => (M.map g.op).hom x = 0}
  zero_mem' := loc_of_forall fun V g => map_zero _
  add_mem' {x y} hx hy := loc_mono (fun V g h => by simp [h.1, h.2]) (loc_and hx hy)
  smul_mem' r x hx := loc_mono (fun V g h => by simp [h]) hx
def locIm {A M : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : A ⟶ M) (U : Scheme.{0}) :
    Submodule (ULift.{1} R) (M.obj (op U)) where
  carrier := {x | Loc U fun V g => (M.map g.op).hom x ∈ LinearMap.range (f.app (op V)).hom}
  zero_mem' := loc_of_forall fun V g => by simp
  add_mem' {x y} hx hy := loc_mono (fun V g h => by simpa using add_mem h.1 h.2) (loc_and hx hy)
  smul_mem' r x hx := loc_mono (fun V g h => by simpa using Submodule.smul_mem _ r h) hx
def tensP {ι : Type} (A B : ι → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) :
    Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R) where
  obj U := ModuleCat.of _ (⨁ i, (A i).obj U ⊗[ULift.{1} R] (B i).obj U)
  map g := ModuleCat.ofHom (DirectSum.lmap fun i => TensorProduct.map ((A i).map g).hom ((B i).map g).hom)
  map_id U := by
    classical
    ext1
    refine DirectSum.linearMap_ext _ fun i => TensorProduct.ext' fun a b => ?_
    simp [DirectSum.lof_eq_of, DirectSum.lmap_of]
  map_comp f g := by
    classical
    ext1
    refine DirectSum.linearMap_ext _ fun i => TensorProduct.ext' fun a b => ?_
    simp [DirectSum.lof_eq_of, DirectSum.lmap_of]
def tensMap {ι : Type} {A B M N : ι → Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)} (f : ∀ i, A i ⟶ M i)
    (g : ∀ i, B i ⟶ N i) : tensP A B ⟶ tensP M N where
  app U := ModuleCat.ofHom (DirectSum.lmap fun i => TensorProduct.map ((f i).app U).hom ((g i).app U).hom)
  naturality U V k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => DFinsupp.ext fun i => ?_)
    have hf : ((f i).app V).hom ∘ₗ ((A i).map k).hom = ((M i).map k).hom ∘ₗ ((f i).app U).hom :=
      congrArg ModuleCat.Hom.hom ((f i).naturality k)
    have hg : ((g i).app V).hom ∘ₗ ((B i).map k).hom = ((N i).map k).hom ∘ₗ ((g i).app U).hom :=
      congrArg ModuleCat.Hom.hom ((g i).naturality k)
    let y : ⨁ i, (A i).obj U ⊗[ULift.{1} R] (B i).obj U := x
    change TensorProduct.map ((f i).app V).hom ((g i).app V).hom (TensorProduct.map ((A i).map k).hom ((B i).map k).hom (y i)) =
      TensorProduct.map ((M i).map k).hom ((N i).map k).hom (TensorProduct.map ((f i).app U).hom ((g i).app U).hom (y i))
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hf, hg, TensorProduct.map_comp, LinearMap.comp_apply]
theorem lift_of {I J K : Cx R} (μ : Pair I J K) (U : Scheme.{0}) (w : ℤ) [DecidableEq {p : ℤ × ℤ // p.1 + p.2 = w}]
    (p : {p : ℤ × ℤ // p.1 + p.2 = w}) (a : Sec (I.X p.1.1) U) (b : Sec (J.X p.1.2) U) :
    μ.lift U w (DirectSum.of (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} => Sec (I.X p.1.1) U ⊗[ULift.{1} R] Sec (J.X p.1.2) U) p
      (a ⊗ₜ b)) = μ.mul U p.1.1 p.1.2 w p.2 a b := by
  unfold Pair.lift
  convert DirectSum.toModule_lof (ULift.{1} R) (φ := fun p : {p : ℤ × ℤ // p.1 + p.2 = w} =>
    TensorProduct.lift (μ.mul U p.1.1 p.1.2 w p.2)) p (a ⊗ₜ b) using 2
  · congr; exact Subsingleton.elim _ _
  · rfl
  · simp
def liftN {I J K : Cx R} (μ : Pair I J K) (w : ℤ) :
    tensP (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} => (I.X p.1.1).obj) (fun p => (J.X p.1.2).obj) ⟶ (K.X w).obj where
  app U := ModuleCat.ofHom (μ.lift U.unop w)
  naturality U V k := by
    have h : μ.lift V.unop w ∘ₗ Tens.res k.unop w = ((K.X w).obj.map k).hom ∘ₗ μ.lift U.unop w := by
      classical
      refine DirectSum.linearMap_ext _ fun p => TensorProduct.ext' fun a b => ?_
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Tens.res, DirectSum.lmap_of, TensorProduct.map_tmul]
      rw [lift_of, lift_of]
      exact (μ.nat k.unop p.1.1 p.1.2 w p.2 a b).symm
    exact ModuleCat.hom_ext (LinearMap.ext fun x => LinearMap.congr_fun h x)
end GlobalTheory.EtC.FlatTens
namespace GlobalTheory.EtC.FlatTens
open TensorProduct LinearMap
end GlobalTheory.EtC.FlatTens
namespace GlobalTheory.EtC.FlatTens
open TensorProduct
variable {R : Type} [CommRing R]
def locZero2 (A B : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) (V : Scheme.{0}) :
    Submodule (ULift.{1} R) (A.obj (op V) ⊗[ULift.{1} R] B.obj (op V)) where
  carrier := {z | Loc V fun W k => TensorProduct.map (A.map k.op).hom (B.map k.op).hom z = 0}
  zero_mem' := loc_of_forall fun W k => map_zero _
  add_mem' {x y} hx hy := loc_mono (fun W k h => by simp [h.1, h.2]) (loc_and hx hy)
  smul_mem' r x hx := loc_mono (fun W k h => by simp [h]) hx
end GlobalTheory.EtC.FlatTens
namespace GlobalTheory.EtC.FlatTens
open TensorProduct
variable {R : Type} [CommRing R]
end GlobalTheory.EtC.FlatTens
end


