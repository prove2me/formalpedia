-- Prove2me | Definitions.hex_2f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIso
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T21:57:04.504276+00:00
-- url     : https://prove2.me/theorems/2f727af1-9ce9-40d7-b62d-ab33f428a53c
-- title:
--   Tensor Flat Complex Preserves Quasi Iso
-- statement:
--   Definitions and structural lemmas for Tensor Flat Complex Preserves Quasi Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorFlatComplexPreservesQuasiIso.lean

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIso
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplexStatement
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
namespace GlobalTheory.EtC.TensQis
variable {R : Type} [CommRing R]
theorem sm_comp {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (x : Sec F U) : Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := rfl
theorem sm_add {F G : Shv R} (φ ψ : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) : Sec.map (φ + ψ) x = Sec.map φ x + Sec.map ψ x := rfl
theorem sm_neg {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) : Sec.map (-φ) x = -Sec.map φ x := rfl
theorem sm_zero {F G : Shv R} {U : Scheme.{0}} (x : Sec F U) : Sec.map (0 : F ⟶ G) x = 0 := rfl
theorem sm_id {F : Shv R} {U : Scheme.{0}} (x : Sec F U) : Sec.map (𝟙 F) x = x := rfl
theorem sm_res {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) : Sec.map φ (Sec.res g x) = Sec.res g (Sec.map φ x) :=
  congrArg (fun k => k.hom x) (φ.hom.naturality g.op)
theorem sm_madd {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x y : Sec F U) : Sec.map φ (x + y) = Sec.map φ x + Sec.map φ y := map_add _ _ _
theorem sm_munits {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (e : ℤˣ) (x : Sec F U) : Sec.map φ (e • x) = e • Sec.map φ x := by
  rw [Units.smul_def, Units.smul_def]; exact map_zsmul _ _ _
theorem rs_madd {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (x y : Sec F U) : Sec.res g (x + y) = Sec.res g x + Sec.res g y := map_add _ _ _
section Cone
variable {K L : Cx R} (φ : K ⟶ L) {U : Scheme.{0}}
theorem fst_inl (p : ℤ) (a : Sec (K.X (p + 1)) U) :
    Sec.map ((mappingCone.fst φ).1.v p (p + 1) rfl) (Sec.map ((mappingCone.inl φ).v (p + 1) p (by omega)) a) = a := by
  rw [← sm_comp, mappingCone.inl_v_fst_v φ (p + 1) p rfl, sm_id]
theorem fst_inr (p : ℤ) (a : Sec (L.X p) U) :
    Sec.map ((mappingCone.fst φ).1.v p (p + 1) rfl) (Sec.map ((mappingCone.inr φ).f p) a) = 0 := by
  rw [← sm_comp, mappingCone.inr_f_fst_v φ p (p + 1) rfl, sm_zero]
theorem snd_inl (p : ℤ) (a : Sec (K.X (p + 1)) U) :
    Sec.map ((mappingCone.snd φ).v p p (add_zero p)) (Sec.map ((mappingCone.inl φ).v (p + 1) p (by omega)) a) = 0 := by
  rw [← sm_comp, mappingCone.inl_v_snd_v φ (p + 1) p (by omega), sm_zero]
theorem snd_inr (p : ℤ) (a : Sec (L.X p) U) :
    Sec.map ((mappingCone.snd φ).v p p (add_zero p)) (Sec.map ((mappingCone.inr φ).f p) a) = a := by
  rw [← sm_comp, mappingCone.inr_f_snd_v φ p, sm_id]
theorem cone_eta (p : ℤ) (z : Sec ((mappingCone φ).X p) U) :
    z = Sec.map ((mappingCone.inl φ).v (p + 1) p (by omega)) (Sec.map ((mappingCone.fst φ).1.v p (p + 1) rfl) z) +
      Sec.map ((mappingCone.inr φ).f p) (Sec.map ((mappingCone.snd φ).v p p (add_zero p)) z) := by
  have := congrArg (fun k => Sec.map k z) (mappingCone.id_X φ p (p + 1) rfl)
  beta_reduce at this
  rw [sm_add, sm_comp, sm_comp, sm_id] at this
  exact this.symm
theorem cone_ext {p : ℤ} {z z' : Sec ((mappingCone φ).X p) U}
    (h1 : Sec.map ((mappingCone.fst φ).1.v p (p + 1) rfl) z = Sec.map ((mappingCone.fst φ).1.v p (p + 1) rfl) z')
    (h2 : Sec.map ((mappingCone.snd φ).v p p (add_zero p)) z = Sec.map ((mappingCone.snd φ).v p p (add_zero p)) z') : z = z' := by
  rw [cone_eta φ p z, cone_eta φ p z', h1, h2]
theorem fst_d (p : ℤ) (z : Sec ((mappingCone φ).X p) U) :
    Sec.map ((mappingCone.fst φ).1.v (p + 1) (p + 1 + 1) rfl) (Sec.map ((mappingCone φ).d p (p + 1)) z) =
      -Sec.map (K.d (p + 1) (p + 1 + 1)) (Sec.map ((mappingCone.fst φ).1.v p (p + 1) rfl) z) := by
  rw [← sm_comp, mappingCone.d_fst_v φ p (p + 1) (p + 1 + 1) rfl rfl, sm_neg, sm_comp]
theorem snd_d (p : ℤ) (z : Sec ((mappingCone φ).X p) U) :
    Sec.map ((mappingCone.snd φ).v (p + 1) (p + 1) (add_zero _)) (Sec.map ((mappingCone φ).d p (p + 1)) z) =
      Sec.map (φ.f (p + 1)) (Sec.map ((mappingCone.fst φ).1.v p (p + 1) rfl) z) +
        Sec.map (L.d p (p + 1)) (Sec.map ((mappingCone.snd φ).v p p (add_zero p)) z) := by
  rw [← sm_comp, mappingCone.d_snd_v φ p (p + 1) rfl, sm_add, sm_comp, sm_comp]
end Cone
variable {I I' J T T' : Cx R}
def coneMul (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T') (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w) :
    Sec ((mappingCone f).X s) U →ₗ[ULift.{1} R] Sec (J.X t) U →ₗ[ULift.{1} R] Sec ((mappingCone u).X w) U :=
  ((τ.mul U (s + 1) t (w + 1) (by omega)) ∘ₗ (((mappingCone.fst f).1.v s (s + 1) rfl).hom.app (op U)).hom).compr₂
      (((mappingCone.inl u).v (w + 1) w (by omega)).hom.app (op U)).hom +
    ((τ'.mul U s t w h) ∘ₗ (((mappingCone.snd f).v s s (add_zero s)).hom.app (op U)).hom).compr₂
      (((mappingCone.inr u).f w).hom.app (op U)).hom
theorem coneMul_apply (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T') (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w)
    (c : Sec ((mappingCone f).X s) U) (b : Sec (J.X t) U) :
    coneMul τ τ' f u U s t w h c b =
      Sec.map ((mappingCone.inl u).v (w + 1) w (by omega))
          (τ.mul U (s + 1) t (w + 1) (by omega) (Sec.map ((mappingCone.fst f).1.v s (s + 1) rfl) c) b) +
        Sec.map ((mappingCone.inr u).f w) (τ'.mul U s t w h (Sec.map ((mappingCone.snd f).v s s (add_zero s)) c) b) := rfl
def conePair (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T') (hc : τ.Compat τ' f (𝟙 J) u) :
    Pair (mappingCone f) J (mappingCone u) where
  mul := coneMul τ τ' f u
  nat := by
    intro V U g s t w h c b
    rw [coneMul_apply, coneMul_apply, rs_madd, ← sm_res, ← sm_res, τ.nat, τ'.nat, ← sm_res, ← sm_res]
  leibniz := by
    intro U s t w h c b
    apply cone_ext u
    · rw [← sm_comp, mappingCone.d_fst_v u w (w + 1) (w + 1 + 1) rfl rfl, sm_neg, sm_comp]
      simp only [coneMul_apply, sm_madd, sm_munits, fst_inl, fst_inr, add_zero, fst_d, map_neg, LinearMap.neg_apply, τ.leibniz]
      rw [Int.negOnePow_succ, Units.neg_smul, neg_add, neg_neg]
    · rw [← sm_comp, mappingCone.d_snd_v u w (w + 1) rfl, sm_add, sm_comp, sm_comp]
      simp only [coneMul_apply, sm_madd, sm_munits, snd_inl, snd_inr, fst_inl, fst_inr, zero_add, add_zero, snd_d,
        LinearMap.map_add₂, τ'.leibniz, hc, HomologicalComplex.id_f, sm_id]
      rw [hc U (s + 1) t (w + 1) (by omega), HomologicalComplex.id_f, sm_id]
      abel
end GlobalTheory.EtC.TensQis
end
noncomputable section
namespace GlobalTheory.EtC.TensQis
open scoped DirectSum TensorProduct
variable {R : Type} [CommRing R] {I I' J T T' : Cx R}
def upI (w : ℤ) (p : {p : ℤ × ℤ // p.1 + p.2 = w}) : {p : ℤ × ℤ // p.1 + p.2 = w + 1} :=
  ⟨(p.1.1 + 1, p.1.2), by have := p.2; omega⟩
def dnI (w : ℤ) (p : {p : ℤ × ℤ // p.1 + p.2 = w + 1}) : {p : ℤ × ℤ // p.1 + p.2 = w} :=
  ⟨(p.1.1 - 1, p.1.2), by have := p.2; omega⟩
def tInl (f : I ⟶ I') (U : Scheme.{0}) (w : ℤ) : Tens I J U (w + 1) →ₗ[ULift.{1} R] Tens (mappingCone f) J U w :=
  by classical exact DirectSum.toModule _ _ _ fun p =>
    DirectSum.lof _ _ (fun q : {p : ℤ × ℤ // p.1 + p.2 = w} =>
        Sec ((mappingCone f).X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) (dnI w p) ∘ₗ
      TensorProduct.map (((mappingCone.inl f).v p.1.1 (p.1.1 - 1) (by omega)).hom.app (op U)).hom LinearMap.id
def tInr (f : I ⟶ I') (U : Scheme.{0}) (w : ℤ) : Tens I' J U w →ₗ[ULift.{1} R] Tens (mappingCone f) J U w :=
  by classical exact DirectSum.toModule _ _ _ fun p =>
    DirectSum.lof _ _ (fun q : {p : ℤ × ℤ // p.1 + p.2 = w} =>
        Sec ((mappingCone f).X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) p ∘ₗ
      TensorProduct.map (((mappingCone.inr f).f p.1.1).hom.app (op U)).hom LinearMap.id
def tFst (f : I ⟶ I') (U : Scheme.{0}) (w : ℤ) : Tens (mappingCone f) J U w →ₗ[ULift.{1} R] Tens I J U (w + 1) :=
  by classical exact DirectSum.toModule _ _ _ fun p =>
    DirectSum.lof _ _ (fun q : {p : ℤ × ℤ // p.1 + p.2 = w + 1} =>
        Sec (I.X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) (upI w p) ∘ₗ
      TensorProduct.map (((mappingCone.fst f).1.v p.1.1 (p.1.1 + 1) rfl).hom.app (op U)).hom LinearMap.id
def tSnd (f : I ⟶ I') (U : Scheme.{0}) (w : ℤ) : Tens (mappingCone f) J U w →ₗ[ULift.{1} R] Tens I' J U w :=
  by classical exact DirectSum.toModule _ _ _ fun p =>
    DirectSum.lof _ _ (fun q : {p : ℤ × ℤ // p.1 + p.2 = w} =>
        Sec (I'.X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) p ∘ₗ
      TensorProduct.map (((mappingCone.snd f).v p.1.1 p.1.1 (add_zero _)).hom.app (op U)).hom LinearMap.id
end GlobalTheory.EtC.TensQis
namespace GlobalTheory.EtC
end GlobalTheory.EtC
end


