-- Prove2me | Definitions.hex_7c.hex_dd.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyclicSpecIntegralAlgebraStrictHenselian
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_AcyclicSpecIntegralAlgebraStrictHenselian
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:17:05.923229+00:00
-- url     : https://prove2.me/theorems/7cddbd83-badd-5ed0-8a61-c92af19c56c1
-- title:
--   Acyclic Spec Integral Algebra Strict Henselian
-- statement:
--   Definitions and structural lemmas for Acyclic Spec Integral Algebra Strict Henselian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/AcyclicSpecIntegralAlgebraStrictHenselian.lean

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_65.hex_1e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AcyclicSpecFiniteAlgebraStrictHenselian
import Definitions.hex_cb.hex_3e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TwistCohomologyCommutesWithFilteredColimits
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace UpperTheory.IntegralColim
variable (O R : Type) [CommRing O] [CommRing R] [Algebra O R]
abbrev FJ : Type := {S : Subalgebra O R // Module.Finite O S}
noncomputable def FD : FJ O R ⥤ CommRingCat.{0} where
  obj S := CommRingCat.of S.1
  map {S T} f := CommRingCat.ofHom (Subalgebra.inclusion (show S.1 ≤ T.1 from leOfHom f)).toRingHom
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl
noncomputable def FC : Cocone (FD O R) where
  pt := CommRingCat.of R
  ι :=
    { app := fun S => CommRingCat.ofHom S.1.val.toRingHom
      naturality := fun _ _ _ => by ext; rfl }
variable {O R}
theorem finite_sup (S T : FJ O R) : Module.Finite O ↥(S.1 ⊔ T.1) := by
  haveI := S.2
  haveI := T.2
  exact Subalgebra.finite_sup S.1 T.1
instance : IsDirected (FJ O R) (· ≤ ·) :=
  ⟨fun S T => ⟨⟨S.1 ⊔ T.1, finite_sup S T⟩, le_sup_left (a := S.1), le_sup_right (a := S.1)⟩⟩
variable [Algebra.IsIntegral O R]
theorem finite_adjoin (x : R) : Module.Finite O ↥(Algebra.adjoin O ({x} : Set R)) :=
  Module.Finite.iff_fg.mpr (IsIntegral.fg_adjoin_singleton (Algebra.IsIntegral.isIntegral x))
noncomputable def gen (x : R) : FJ O R := ⟨Algebra.adjoin O {x}, finite_adjoin x⟩
theorem mem_gen (x : R) : x ∈ (gen (O := O) x).1 := Algebra.subset_adjoin rfl
instance : Nonempty (FJ O R) := ⟨gen 0⟩
instance : IsFiltered (FJ O R) := inferInstance
noncomputable def descFun (s : Cocone (FD O R)) (x : R) : s.pt :=
  (s.ι.app (gen x)).hom (⟨x, mem_gen x⟩ : (gen (O := O) x).1)
theorem descFun_eq (s : Cocone (FD O R)) (S : FJ O R) (x : R) (hx : x ∈ S.1) :
    (s.ι.app S).hom (⟨x, hx⟩ : S.1) = descFun s x := by
  let U : FJ O R := ⟨S.1 ⊔ (gen x).1, finite_sup S (gen x)⟩
  have hS : S ≤ U := le_sup_left (a := S.1)
  have hG : gen x ≤ U := le_sup_right (a := S.1)
  unfold descFun
  rw [← s.w (homOfLE hS), ← s.w (homOfLE hG)]
  rfl
end UpperTheory.IntegralColim
namespace UpperTheory.IntegralColim
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] [Algebra.IsIntegral O R]
theorem two (x y : R) : ∃ S : FJ O R, x ∈ S.1 ∧ y ∈ S.1 :=
  ⟨⟨(gen (O := O) x).1 ⊔ (gen (O := O) y).1, finite_sup _ _⟩,
    (le_sup_left : (gen (O := O) x).1 ≤ _) (mem_gen x),
    (le_sup_right : (gen (O := O) y).1 ≤ _) (mem_gen y)⟩
noncomputable def descHom (s : Cocone (FD O R)) : R →+* s.pt where
  toFun := descFun s
  map_one' := by
    have h := descFun_eq s (gen 1) 1 (one_mem _)
    rw [← h]
    exact map_one (s.ι.app (gen (O := O) (1 : R))).hom
  map_zero' := by
    have h := descFun_eq s (gen 0) 0 (zero_mem _)
    rw [← h]
    exact map_zero (s.ι.app (gen (O := O) (0 : R))).hom
  map_mul' x y := by
    obtain ⟨S, hx, hy⟩ := two (O := O) x y
    rw [← descFun_eq s S x hx, ← descFun_eq s S y hy, ← descFun_eq s S (x * y) (mul_mem hx hy)]
    exact map_mul (s.ι.app S).hom (⟨x, hx⟩ : S.1) (⟨y, hy⟩ : S.1)
  map_add' x y := by
    obtain ⟨S, hx, hy⟩ := two (O := O) x y
    rw [← descFun_eq s S x hx, ← descFun_eq s S y hy, ← descFun_eq s S (x + y) (add_mem hx hy)]
    exact map_add (s.ι.app S).hom (⟨x, hx⟩ : S.1) (⟨y, hy⟩ : S.1)
noncomputable def isColim : IsColimit (FC O R) where
  desc s := CommRingCat.ofHom (descHom s)
  fac s S := by
    ext ⟨x, hx⟩
    exact (descFun_eq s S x hx).symm
  uniq s m hm := by
    refine CommRingCat.hom_ext (RingHom.ext fun (x : R) => ?_)
    have h := congrArg (fun f => f.hom (⟨x, mem_gen x⟩ : (gen (O := O) x).1)) (hm (gen x))
    exact h
end UpperTheory.IntegralColim


