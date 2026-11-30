-- Prove2me | Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
-- name    : Development_EtaleCohomology_EtaleTrace_LRingPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:21:43.26826+00:00
-- url     : https://prove2.me/theorems/4d7c0369-39ed-5b45-8ee1-1be9cc4c0e4a
-- title:
--   LRing Pf
-- statement:
--   Definitions and structural lemmas for LRing Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LRingPf.lean

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open scoped TensorProduct
namespace LateralTheory.EtaleTrace.LRingPf
section Cast
variable {q : ℕ} {E : Spc}
theorem cast_add {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (x y : Ht q E n i) :
    Ht.cast h1 h2 (x + y) = Ht.cast h1 h2 x + Ht.cast h1 h2 y := by
  subst h1 h2; rfl
theorem cast_nsmul {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (k : ℕ) (x : Ht q E n i) :
    Ht.cast h1 h2 (k • x) = k • Ht.cast h1 h2 x := by
  subst h1 h2; rfl
theorem red_cast (Q q' : ℕ) {n i n' i' : ℤ} (h1 : n = n') (h2 : i = i') (x : Ht Q E n i) :
    red Q q' E n' i' (Ht.cast h1 h2 x) = Ht.cast h1 h2 (red Q q' E n i x) := by
  subst h1 h2; rfl
end Cast
section BC
variable {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
def bc (B : M →ₗ[R] N →ₗ[R] P) : A ⊗[R] M →ₗ[A] A ⊗[R] N →ₗ[A] A ⊗[R] P :=
  TensorProduct.curry ((TensorProduct.lift B).baseChange A ∘ₗ
    (TensorProduct.AlgebraTensorModule.distribBaseChange R A M N).symm.toLinearMap)
end BC
end LateralTheory.EtaleTrace.LRingPf
namespace LateralTheory.EtaleTrace.LRingPf
section SlopeTestRemainingChoices
variable {q : ℕ} {E : Spc} {n m r : ℤ} (h : n + m = r)
theorem cc_add_left (a a' : Ht q E n 0) (b : Ht q E m 0) :
    Ht.cast h (add_zero 0) (cup q (a + a') b) = Ht.cast h (add_zero 0) (cup q a b) + Ht.cast h (add_zero 0) (cup q a' b) := by
  rw [map_add, AddMonoidHom.add_apply, cast_add]
theorem cc_add_right (a : Ht q E n 0) (b b' : Ht q E m 0) :
    Ht.cast h (add_zero 0) (cup q a (b + b')) = Ht.cast h (add_zero 0) (cup q a b) + Ht.cast h (add_zero 0) (cup q a b') := by
  rw [map_add, cast_add]
theorem zsmul_nat [NeZero q] (z : ZMod q) {n i : ℤ} (a : Ht q E n i) : z • a = z.val • a := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  exact Nat.cast_smul_eq_nsmul (ZMod q) z.val a
theorem cc_smul_left [NeZero q] (z : ZMod q) (a : Ht q E n 0) (b : Ht q E m 0) :
    Ht.cast h (add_zero 0) (cup q (z • a) b) = z • Ht.cast h (add_zero 0) (cup q a b) := by
  rw [zsmul_nat, zsmul_nat, map_nsmul, AddMonoidHom.nsmul_apply, cast_nsmul]
theorem cc_smul_right [NeZero q] (z : ZMod q) (a : Ht q E n 0) (b : Ht q E m 0) :
    Ht.cast h (add_zero 0) (cup q a (z • b)) = z • Ht.cast h (add_zero 0) (cup q a b) := by
  rw [zsmul_nat, zsmul_nat, map_nsmul, cast_nsmul]
theorem red_cc (hB : A11) (Q : ℕ) [NeZero Q] (hd : q ∣ Q) (a : Ht Q E n 0) (b : Ht Q E m 0) :
    red Q q E r 0 (Ht.cast h (add_zero 0) (cup Q a b)) =
      Ht.cast h (add_zero 0) (cup q (red Q q E n 0 a) (red Q q E m 0 b)) := by
  rw [red_cast, (hB Q q hd E).1 a b]
end SlopeTestRemainingChoices
section Adic
variable (l : ℕ) [Fact l.Prime]
instance nz (j : ℕ) : NeZero (l ^ j) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
omit [Fact l.Prime] in
theorem dvd_succ (j : ℕ) : l ^ j ∣ l ^ (j + 1) := pow_dvd_pow l (Nat.le_succ j)
variable (E : Spc) {n m r : ℤ} (h : n + m = r)
def cupF (x : Hl l E n 0) (y : Hl l E m 0) : ∀ j, HtL l j E r 0 := fun j =>
  Ht.cast h (add_zero 0) (cup (l ^ j) (show Ht (l ^ j) E n 0 from x.1 j) (show Ht (l ^ j) E m 0 from y.1 j))
theorem cupF_mem (hB : A11) (x : Hl l E n 0) (y : Hl l E m 0) : cupF l E h x y ∈ HlSub l E r 0 := by
  intro j
  have hx := x.2 j
  have hy := y.2 j
  exact (red_cc h hB _ (dvd_succ l j) (x.1 (j + 1)) (y.1 (j + 1))).trans <| congrArg₂ (fun a b => Ht.cast h (add_zero 0) (cup (l ^ j) a b)) hx hy
def cupL (hB : A11) : Hl l E n 0 →ₗ[ℤ_[l]] Hl l E m 0 →ₗ[ℤ_[l]] Hl l E r 0 :=
  LinearMap.mk₂ ℤ_[l] (fun x y => ⟨cupF l E h x y, cupF_mem l E h hB x y⟩)
    (fun x x' y => Subtype.ext (funext fun j => cc_add_left h (x.1 j) (x'.1 j) (y.1 j)))
    (fun c x y => Subtype.ext (funext fun j => cc_smul_left h (PadicInt.toZModPow j c) (x.1 j) (y.1 j)))
    (fun x y y' => Subtype.ext (funext fun j => cc_add_right h (x.1 j) (y.1 j) (y'.1 j)))
    (fun c x y => Subtype.ext (funext fun j => cc_smul_right h (PadicInt.toZModPow j c) (x.1 j) (y.1 j)))
end Adic
end LateralTheory.EtaleTrace.LRingPf
namespace LateralTheory.EtaleTrace.LRingPf
section Ext
variable {R A M N P : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module A P]
end Ext
section Aux2
variable {q : ℕ} {E E' : Spc} {n m r : ℤ} (h : n + m = r)
end Aux2
section V
variable (l : ℕ) [Fact l.Prime]
def cupQ (h11 : A11) (X : Scheme.{0}) {n m r : ℤ} (h : n + m = r) : V l X n →ₗ[ℚ_[l]] V l X m →ₗ[ℚ_[l]] V l X r :=
  bc (cupL l (sch.obj X) h h11)
theorem inv_of (X : Scheme.{0}) (hl : IsUnit (l : Γ(X, ⊤))) (j : ℕ) : GlobalTheory.EtC.Inv (l ^ j) (sch.obj X) := by
  intro U hU
  obtain ⟨y⟩ := hU
  let y' : U ⟶ X := y
  rw [Nat.cast_pow]
  apply IsUnit.pow
  simpa using hl.map y'.appTop.hom
def z0 (h11 : A11) (X : Scheme.{0}) (hl : IsUnit (l : Γ(X, ⊤))) : Hl l (sch.obj X) 0 0 :=
  ⟨fun j => one (l ^ j) (sch.obj X), fun j => ((h11 _ _ (dvd_succ l j) _).2.1 (inv_of l X hl (j + 1))).1⟩
end V
end LateralTheory.EtaleTrace.LRingPf
namespace LateralTheory.EtaleTrace
end LateralTheory.EtaleTrace


