-- Prove2me | Definitions.hex_d7.hex_d7.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NatCastQb
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_NatCastQb
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:30:45.256291+00:00
-- url     : https://prove2.me/theorems/d7d78df5-1a08-5663-968a-a98a9e48a86d
-- title:
--   Nat Cast Qb
-- statement:
--   Definitions and structural lemmas for Nat Cast Qb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/NatCastQb.lean

import Definitions.hex_cf.hex_a6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_TestFacts
import Theorems.hex_28.hex_96.Thm_CrystallineSemistableComparison_PAlg_oC_theta0
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_19.hex_c7.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_surjective_fontaineTheta
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge CrystallineSemistableComparison
namespace UpperTheory.Ru.crystallineComparison
open PAlg
variable {l : ℕ} [Fact l.Prime]
theorem natCast_qb (A : PAlg l) : (l : Qb A) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {A.s (pFlat l)})), A.natCast_l, map_zero]
def frQ (A : PAlg l) : Qb A →+* Qb A where
  toFun x := x ^ l
  map_one' := one_pow _
  map_mul' x y := mul_pow x y l
  map_zero' := zero_pow (Fact.out : l.Prime).ne_zero
  map_add' x y := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : l.Prime) x y
    rw [hr, natCast_qb A]; simp
def pw (A : PAlg l) : ℕ → (Qb A →+* Qb A)
  | 0 => RingHom.id _
  | m + 1 => (frQ A).comp (pw A m)
theorem pw_apply (A : PAlg l) (m : ℕ) (x : Qb A) : pw A m x = x ^ l ^ m := by
  induction m with
  | zero => simp [pw]
  | succ m ih =>
    change (pw A m x) ^ l = _
    rw [ih, ← pow_mul, pow_succ]
theorem mapQ_pw {A B : PAlg l} (f : A ⟶ B) (m : ℕ) (x : Qb A) :
    PAlg.mapQ f (pFlat l) (pw A m x) = pw B m (PAlg.mapQ f (pFlat l) x) := by
  rw [pw_apply, pw_apply, map_pow]
theorem coeff_xi (A : PAlg l) : A.xi.coeff 0 = - A.s (pFlat l) := by
  have h : (xi0 l).coeff 0 = - pFlat l := by
    change WittVector.constantCoeff (xi0 l) = _
    rw [xi0, map_sub, map_natCast, CharP.cast_eq_zero, zero_sub]
    congr 1
  change (WittVector.map A.s (xi0 l)).coeff 0 = _
  rw [WittVector.map_coeff, h, map_neg]
def rd (A : PAlg l) (m : ℕ) : A.U →+* Qb A :=
  Ideal.Quotient.lift _ ((pw A m).comp ((Ideal.Quotient.mk _).comp WittVector.constantCoeff)) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have h0 : (Ideal.Quotient.mk (Ideal.span {A.s (pFlat l)})) (WittVector.constantCoeff A.xi) = 0 := by
      refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
      change A.xi.coeff 0 ∈ _
      rw [coeff_xi]
      exact neg_mem (Ideal.mem_span_singleton_self _)
    simp only [RingHom.comp_apply, map_mul, h0, mul_zero, map_zero]
theorem rd_th (A : PAlg l) (m : ℕ) (x : A.W) :
    rd A m (A.th x) = Ideal.Quotient.mk _ (x.coeff 0) ^ l ^ m :=
  pw_apply A m _
theorem rd_mapU {A B : PAlg l} (f : A ⟶ B) (m : ℕ) (x : A.U) :
    rd B m (mapU f x) = PAlg.mapQ f (pFlat l) (rd A m x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  change rd B m (B.th (mapW f y)) = PAlg.mapQ f (pFlat l) (rd A m (A.th y))
  rw [rd_th, rd_th, map_pow]
  congr 1
variable {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
def frT (f : ℕ) {g : O →+* Qo l} (hg : ∀ x, g x ^ l ^ f = g x) : PQ q g ⟶ PQ q g where
  app A := TypeCat.ofHom fun y => ⟨Spec.map (CommRingCat.ofHom (pw A f)) ≫ y.1, by
    rw [Category.assoc, y.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply]
    rw [pw_apply, ← map_pow, hg]⟩
  naturality A B φ := by
    ext y
    refine Subtype.ext ?_
    change Spec.map (CommRingCat.ofHom (pw B f)) ≫ Spec.map (CommRingCat.ofHom (PAlg.mapQ φ (pFlat l))) ≫ y.1 =
      Spec.map (CommRingCat.ofHom (PAlg.mapQ φ (pFlat l))) ≫ Spec.map (CommRingCat.ofHom (pw A f)) ≫ y.1
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 3
    exact RingHom.ext fun x => (mapQ_pw φ f x).symm
def rdT (m : ℕ) {κ : O →+* OC l} {g : O →+* Qo l}
    (hg : ∀ (x : O) (w : Ainf l), theta0 l w = κ x → g x = Ideal.Quotient.mk _ (w.coeff 0) ^ l ^ m) :
    PX q κ ⟶ PQ q g where
  app A := TypeCat.ofHom fun y => ⟨Spec.map (CommRingCat.ofHom (rd A m)) ≫ y.1, by
    rw [Category.assoc, y.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    refine RingHom.ext fun x => ?_
    obtain ⟨w, hw⟩ := IsPerfectoidField.surjective_fontaineTheta (K := ℂ_[l]) l (κ x)
    simp only [RingHom.comp_apply]
    rw [← hw, oC_theta0, rd_th, hg x w hw, map_pow]
    congr 1⟩
  naturality A B φ := by
    ext y
    refine Subtype.ext ?_
    change Spec.map (CommRingCat.ofHom (rd B m)) ≫ Spec.map (CommRingCat.ofHom (mapU φ)) ≫ y.1 =
      Spec.map (CommRingCat.ofHom (PAlg.mapQ φ (pFlat l))) ≫ Spec.map (CommRingCat.ofHom (rd A m)) ≫ y.1
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp]
    congr 3
    exact RingHom.ext fun x => (rd_mapU φ m x)
end UpperTheory.Ru.crystallineComparison


