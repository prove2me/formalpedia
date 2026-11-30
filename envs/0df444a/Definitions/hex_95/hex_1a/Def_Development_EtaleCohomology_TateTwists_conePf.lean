-- Prove2me | Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
-- name    : Development_EtaleCohomology_TateTwists_conePf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:02.735283+00:00
-- url     : https://prove2.me/theorems/951a5bc1-2c03-5676-929c-98de74b68f55
-- title:
--   cone Pf
-- statement:
--   Definitions and structural lemmas for cone Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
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
namespace LateralTheory.EtaleFoundations.conePf
noncomputable section
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]
theorem sm_comp {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := rfl
theorem sm_add {F G : Shv R} (φ ψ : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (φ + ψ) x = Sec.map φ x + Sec.map ψ x := rfl
theorem sm_neg {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x : Sec F U) :
    Sec.map (-φ) x = -Sec.map φ x := rfl
theorem sm_id {F : Shv R} {U : Scheme.{0}} (x : Sec F U) : Sec.map (𝟙 F) x = x := rfl
theorem sm_madd {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (x y : Sec F U) :
    Sec.map φ (x + y) = Sec.map φ x + Sec.map φ y := (φ.hom.app (op U)).hom.map_add x y
theorem sm_msmul {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (c : ℤˣ) (x : Sec F U) :
    Sec.map φ (c • x) = c • Sec.map φ x := by
  rcases Int.units_eq_one_or c with rfl | rfl
  · simp
  · simp only [Units.neg_smul, one_smul]; exact (φ.hom.app (op U)).hom.map_neg x
theorem sm_zero {F G : Shv R} {U : Scheme.{0}} (x : Sec F U) : Sec.map (0 : F ⟶ G) x = 0 := rfl
theorem sm_res {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.res g (Sec.map φ x) = Sec.map φ (Sec.res g x) := by
  simp only [Sec.res, Sec.map]
  exact (congrArg (fun m => m.hom x) (φ.hom.naturality g.op)).symm
abbrev secL {F G : Shv R} (φ : F ⟶ G) (U : Scheme.{0}) : Sec F U →ₗ[ULift.{1} R] Sec G U := (φ.hom.app (op U)).hom
theorem cone_ext {I I' : Cx R} (f : I ⟶ I') {n : ℤ} {U : Scheme.{0}} (y z : Sec ((mappingCone f).X n) U)
    (h1 : Sec.map ((mappingCone.fst f).1.v n (n + 1) rfl) y = Sec.map ((mappingCone.fst f).1.v n (n + 1) rfl) z)
    (h2 : Sec.map ((mappingCone.snd f).v n n (add_zero n)) y = Sec.map ((mappingCone.snd f).v n n (add_zero n)) z) :
    y = z := by
  rw [← sm_id y, ← sm_id z, ← mappingCone.id_X f n (n + 1) rfl, sm_add, sm_add, sm_comp, sm_comp, sm_comp, sm_comp, h1, h2]
def σmul {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
    (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w) :
    Sec ((mappingCone f).X s) U →ₗ[ULift.{1} R] Sec (J.X t) U →ₗ[ULift.{1} R] Sec ((mappingCone u).X w) U :=
  ((τ.mul U (s + 1) t (w + 1) (by omega)).comp (secL ((mappingCone.fst f).1.v s (s + 1) rfl) U)).compr₂
      (secL ((mappingCone.inl u).v (w + 1) w (by omega)) U) +
    ((τ'.mul U s t w h).comp (secL ((mappingCone.snd f).v s s (add_zero s)) U)).compr₂
      (secL ((mappingCone.inr u).f w) U)
theorem σmul_apply {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
    (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w) x b :
    σmul τ τ' f u U s t w h x b =
      Sec.map ((mappingCone.inl u).v (w + 1) w (by omega))
          (τ.mul U (s + 1) t (w + 1) (by omega) (Sec.map ((mappingCone.fst f).1.v s (s + 1) rfl) x) b) +
        Sec.map ((mappingCone.inr u).f w) (τ'.mul U s t w h (Sec.map ((mappingCone.snd f).v s s (add_zero s)) x) b) := rfl
theorem σ_fst {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
    (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w) x b :
    Sec.map ((mappingCone.fst u).1.v w (w + 1) rfl) (σmul τ τ' f u U s t w h x b) =
      τ.mul U (s + 1) t (w + 1) (by omega) (Sec.map ((mappingCone.fst f).1.v s (s + 1) rfl) x) b := by
  rw [σmul_apply, sm_madd, ← sm_comp, ← sm_comp, mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v, sm_id, sm_zero, add_zero]
theorem σ_snd {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
    (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w) x b :
    Sec.map ((mappingCone.snd u).v w w (add_zero w)) (σmul τ τ' f u U s t w h x b) =
      τ'.mul U s t w h (Sec.map ((mappingCone.snd f).v s s (add_zero s)) x) b := by
  rw [σmul_apply, sm_madd, ← sm_comp, ← sm_comp, mappingCone.inl_v_snd_v, mappingCone.inr_f_snd_v, sm_id, sm_zero, zero_add]
theorem res_add {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (x y : Sec F U) :
    Sec.res g (x + y) = Sec.res g x + Sec.res g y := (F.obj.map g.op).hom.map_add x y
theorem σ_nat {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
    {V U : Scheme.{0}} (g : V ⟶ U) (s t w : ℤ) (h : s + t = w) x b :
    Sec.res g (σmul τ τ' f u U s t w h x b) = σmul τ τ' f u V s t w h (Sec.res g x) (Sec.res g b) := by
  rw [σmul_apply, σmul_apply, res_add, sm_res, sm_res, τ.nat, τ'.nat, sm_res, sm_res]
theorem σ_leib {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
    (hc : τ.Compat τ' f (𝟙 J) u)
    (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w) x b :
    Sec.map ((mappingCone u).d w (w + 1)) (σmul τ τ' f u U s t w h x b) =
      σmul τ τ' f u U (s + 1) t (w + 1) (by omega) (Sec.map ((mappingCone f).d s (s + 1)) x) b +
        s.negOnePow • σmul τ τ' f u U s (t + 1) (w + 1) (by omega) x (Sec.map (J.d t (t + 1)) b) := by
  apply cone_ext
  · rw [← sm_comp, mappingCone.d_fst_v u w (w + 1) (w + 1 + 1) rfl rfl, sm_neg, sm_comp, σ_fst, sm_madd, sm_msmul, σ_fst, σ_fst,
      ← sm_comp, mappingCone.d_fst_v f s (s + 1) (s + 1 + 1) rfl rfl, sm_neg, sm_comp, τ.leibniz]
    simp only [map_neg, LinearMap.neg_apply, Int.negOnePow_succ, Units.neg_smul]
    abel
  · rw [← sm_comp, mappingCone.d_snd_v u w (w + 1) rfl, sm_add, sm_comp, sm_comp, σ_fst, σ_snd, sm_madd, sm_msmul,
      σ_snd, σ_snd, ← sm_comp, mappingCone.d_snd_v f s (s + 1) rfl, sm_add, sm_comp, sm_comp, hc, τ'.leibniz]
    simp only [map_add, LinearMap.add_apply, HomologicalComplex.id_f, sm_id]
    abel
def σ {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
    (hc : τ.Compat τ' f (𝟙 J) u) : Pair (mappingCone f) J (mappingCone u) where
  mul := σmul τ τ' f u
  nat g s t w h x b := σ_nat τ τ' f u g s t w h x b
  leibniz U s t w h x b := σ_leib τ τ' f u hc U s t w h x b
section Tensor
variable {I I' J T T' : Cx R} (τ : Pair I J T) (τ' : Pair I' J T') (f : I ⟶ I') (u : T ⟶ T')
def P1 (U : Scheme.{0}) (w : ℤ) : Tens (mappingCone f) J U w →ₗ[ULift.{1} R] Tens I J U (w + 1) := by
  classical
  exact DirectSum.toModule _ _ _ fun p => (DirectSum.lof _ _ (fun q : {q : ℤ × ℤ // q.1 + q.2 = w + 1} =>
    Sec (I.X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) ⟨(p.1.1 + 1, p.1.2), by have := p.2; omega⟩).comp
    (TensorProduct.map (secL ((mappingCone.fst f).1.v p.1.1 (p.1.1 + 1) rfl) U) LinearMap.id)
def P2 (U : Scheme.{0}) (w : ℤ) : Tens (mappingCone f) J U w →ₗ[ULift.{1} R] Tens I' J U w :=
  DirectSum.lmap fun p => TensorProduct.map (secL ((mappingCone.snd f).v p.1.1 p.1.1 (add_zero _)) U) LinearMap.id
def Q1 (U : Scheme.{0}) (w : ℤ) : Tens I J U (w + 1) →ₗ[ULift.{1} R] Tens (mappingCone f) J U w := by
  classical
  exact DirectSum.toModule _ _ _ fun q => (DirectSum.lof _ _ (fun p : {p : ℤ × ℤ // p.1 + p.2 = w} =>
    Sec ((mappingCone f).X p.1.1) U ⊗[ULift.{1} R] Sec (J.X p.1.2) U) ⟨(q.1.1 - 1, q.1.2), by have := q.2; omega⟩).comp
    (TensorProduct.map (secL ((mappingCone.inl f).v q.1.1 (q.1.1 - 1) (by omega)) U) LinearMap.id)
def Q2 (U : Scheme.{0}) (w : ℤ) : Tens I' J U w →ₗ[ULift.{1} R] Tens (mappingCone f) J U w :=
  DirectSum.lmap fun p => TensorProduct.map (secL ((mappingCone.inr f).f p.1.1) U) LinearMap.id
end Tensor
end
end LateralTheory.EtaleFoundations.conePf


