-- Prove2me | Definitions.hex_4f.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_MapEta
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:04:54.288526+00:00
-- url     : https://prove2.me/theorems/4fc926ef-c168-4bd1-a132-1e02cceb50bb
-- title:
--   Map Eta
-- statement:
--   Definitions and structural lemmas for Map Eta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SeparableMatrixStability/MapEta.lean

import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools
namespace UpperTheory.V.Pa
def DD.map {A X X' : Type} [CommRing A] [CommRing X] [CommRing X'] [Algebra A X] [Algebra A X'] (g : ℕ) (f : X →ₐ[A] X') :
    DD X g →ₐ[A] DD X' g where
  toFun x := ⟨f x.a, fun j => f (x.ep j), fun j => f (x.ep' j), f x.eta⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' a := by
    show _ = DD.C (algebraMap A X' a)
    have : algebraMap A (DD X g) a = DD.C (algebraMap A X a) := rfl
    rw [this]
    ext <;> simp
section
variable {A X X' : Type} [CommRing A] [CommRing X] [CommRing X'] [Algebra A X] [Algebra A X'] (g : ℕ) (f : X →ₐ[A] X')
  (x : DD X g)
instance [Finite X] : Finite (DD X g) := Finite.of_equiv _ (DD.equiv (X := X) (g := g)).symm
end
variable {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x : NP F n)
abbrev NP.redD (g m : ℕ) : DD x.A g →ₐ[x.A] DD (x.Am m) g := DD.map g (Ideal.Quotient.mkₐ x.A _)
def NP.UnipOn (H : Subgroup F.Γ) : Prop :=
  ∀ (m : ℕ) (h : F.G₀), (h : F.Γ) ∈ H → ∃ e : ℕ, ∀ i j, (mat x.ρ (h ^ l ^ e) - 1) i j ∈ Ideal.span {x.t ^ m}
end UpperTheory.V.Pa


