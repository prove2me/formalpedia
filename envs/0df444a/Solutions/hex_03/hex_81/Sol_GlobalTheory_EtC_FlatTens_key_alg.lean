-- Prove2me | solution 1 for GlobalTheory.EtC.FlatTens.key_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:31:18.353637+00:00
-- url     : https://prove2.me/submissions/e86075f0-a0c1-4f0c-be96-53a086bb6927

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_96.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocForallFinset
import Definitions.hex_a7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatTensorOfFlatComplexes
import Theorems.hex_54.hex_42.Thm_GlobalTheory_EtC_FlatTens_exists_fg_tens
import Theorems.hex_ab.hex_28.Thm_GlobalTheory_EtC_FlatTens_comm_lTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.FlatTens
open TensorProduct LinearMap
namespace GlobalTheory.EtC.FlatTens
theorem _root_.solution {S A B I J : Type*} [CommRing S] [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    [AddCommGroup I] [Module S I] [AddCommGroup J] [Module S J] (f : A →ₗ[S] I) (g : B →ₗ[S] J) (y : A ⊗[S] B)
    (hy : TensorProduct.map f g y = 0) :
    ∃ (A0 : Submodule S A) (B0 : Submodule S B) (I1 : Submodule S I) (J1 : Submodule S J) (hA : A0 ≤ I1.comap f)
      (hB : B0 ≤ J1.comap g) (y0 : A0 ⊗[S] B0), I1.FG ∧ J1.FG ∧ TensorProduct.map A0.subtype B0.subtype y0 = y ∧
      TensorProduct.map (f.restrict hA) (g.restrict hB) y0 = 0 := by
  obtain ⟨A0, B0, y0, hA0, hB0, rfl⟩ := exists_fg_tens y
  set I0 := A0.map f
  set J0 := B0.map g
  set z0 : I0 ⊗[S] J0 := TensorProduct.map (f.submoduleMap A0) (g.submoduleMap B0) y0 with hz0
  have hz : TensorProduct.map I0.subtype J0.subtype z0 = 0 := by
    rw [hz0, ← LinearMap.comp_apply, ← TensorProduct.map_comp]
    exact (congrArg (fun h => h y0) (TensorProduct.map_comp f g A0.subtype B0.subtype)).trans hy
  have h1 : rTensor J I0.subtype (lTensor I0 J0.subtype z0) = rTensor J I0.subtype 0 := by
    rw [map_zero, ← LinearMap.comp_apply, rTensor_comp_lTensor]; exact hz
  obtain ⟨I1, hI1, hle, e1⟩ := (hA0.map f).exists_rTensor_fg_inclusion_eq h1
  rw [map_zero] at e1
  set z1 : I1 ⊗[S] J0 := rTensor J0 (Submodule.inclusion hle) z0 with hz1
  have hl : lTensor I1 J0.subtype z1 = 0 := by
    rw [hz1, ← LinearMap.comp_apply, lTensor_comp_rTensor, ← rTensor_comp_lTensor, LinearMap.comp_apply]
    exact e1
  have h2 : rTensor I1 J0.subtype (TensorProduct.comm S I1 J0 z1) = rTensor I1 J0.subtype 0 := by
    rw [map_zero, ← comm_lTensor, hl, map_zero]
  obtain ⟨J1, hJ1, hle', e2⟩ := (hB0.map g).exists_rTensor_fg_inclusion_eq h2
  rw [map_zero] at e2
  have hA : A0 ≤ I1.comap f := fun a ha => hle (Submodule.mem_map_of_mem ha)
  have hB : B0 ≤ J1.comap g := fun b hb => hle' (Submodule.mem_map_of_mem hb)
  refine ⟨A0, B0, I1, J1, hA, hB, y0, hI1, hJ1, rfl, ?_⟩
  have ef : f.restrict hA = Submodule.inclusion hle ∘ₗ f.submoduleMap A0 := LinearMap.ext fun _ => rfl
  have eg : g.restrict hB = Submodule.inclusion hle' ∘ₗ g.submoduleMap B0 := LinearMap.ext fun _ => rfl
  rw [ef, eg, TensorProduct.map_comp, LinearMap.comp_apply, ← hz0, ← lTensor_comp_rTensor, LinearMap.comp_apply, ← hz1]
  apply (TensorProduct.comm S I1 J1).injective
  rw [comm_lTensor, e2, map_zero]
end GlobalTheory.EtC.FlatTens
