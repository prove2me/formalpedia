-- Prove2me | Definitions.hex_c2.hex_92.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TwoNeZeroClosure
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TwoNeZeroClosure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:54:48.162237+00:00
-- url     : https://prove2.me/theorems/c2929078-fe4e-56f5-af44-2398bcc75294
-- title:
--   Two Ne Zero Closure
-- statement:
--   Definitions and structural lemmas for Two Ne Zero Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/TwoNeZeroClosure.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_62.hex_17.Thm_GlobalTheory_ZM_OpenFamily_Covered_tmap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.LTors
variable {K : Type} [Field K] (l : ℕ) [Fact l.Prime]
def tv (A : AbVar K) : Tl l A →ₗ[ℤ_[l]] Vl l A := TensorProduct.mk ℤ_[l] ℚ_[l] (Tl l A) 1
def IsLPow {A : AbVar K} (G : Subgroup A.Pt) : Prop := Finite G ∧ ∃ a : ℕ, Nat.card G = l ^ a
def IsLatOver {A : AbVar K} (L : Submodule ℤ_[l] (Vl l A)) : Prop := L.FG ∧ LinearMap.range (tv l A) ≤ L
def latSet {A : AbVar K} (G : Subgroup A.Pt) : Set (Vl l A) :=
  {x | ∃ (n : ℕ) (t : Tl l A), x = (((l : ℚ_[l]) ^ n)⁻¹ ⊗ₜ[ℤ_[l]] t) ∧ t.lev n ∈ G}
def LTorsLatticeSt : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (A : AbVar K),
    (∀ G : Subgroup A.Pt, IsLPow l G →
      ∃ L : Submodule ℤ_[l] (Vl l A), (L : Set (Vl l A)) = latSet l G ∧ IsLatOver l L) ∧
    (∀ L : Submodule ℤ_[l] (Vl l A), IsLatOver l L →
      ∃! G : Subgroup A.Pt, IsLPow l G ∧ (L : Set (Vl l A)) = latSet l G) ∧
    (∀ G : Subgroup A.Pt, IsLPow l G →
      (∃ (B : AbVar K) (q : A ⟶ B), IsIsogeny q ∧ (ptMap q).ker = G ∧ deg q = Nat.card G) ∧
      ∀ (B : AbVar K) (q : A ⟶ B), IsIsogeny q → (ptMap q).ker = G →
        Function.Injective (tmap l A B q) ∧ Function.Bijective (vmap l q) ∧
        {x : Vl l A | vmap l q x ∈ LinearMap.range (tv l B)} = latSet l G ∧
        ∀ (l' : ℕ) [Fact l'.Prime], l' ≠ l → (l' : K) ≠ 0 → Function.Bijective (tmap l' A B q))
example : IsAlgClosed (AlgebraicClosure (ZMod 3)) := inferInstance
end GlobalTheory.AV.LTors


