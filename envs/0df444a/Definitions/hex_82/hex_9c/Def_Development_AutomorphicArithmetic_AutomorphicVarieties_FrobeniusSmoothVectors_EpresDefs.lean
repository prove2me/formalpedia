-- Prove2me | Definitions.hex_82.hex_9c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpresDefs
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpresDefs
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:42:45.883506+00:00
-- url     : https://prove2.me/theorems/829c9fee-3d4f-5e58-9f53-29bdd52be297
-- title:
--   Epres Defs
-- statement:
--   Definitions and structural lemmas for Epres Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EpresDefs.lean

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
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
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


set_option autoImplicit false
noncomputable section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3
namespace UpperTheory.V.Fr
def sg (K : Type) [CommRing K] (j : ZMod 2) : K := (-1) ^ j.val
def pw (a b : Fin 3) : ZMod 2 := ((w 3 a - w 3 b : ℤ) : ZMod 2)
def adp (K : Type) [CommRing K] (j : ZMod 2) : Submodule K (Matrix (Fin 3) (Fin 3) K) where
  carrier := {X | ∀ a b, pw a b ≠ j → X a b = 0}
  add_mem' h h' a b e := by simp [h a b e, h' a b e]
  zero_mem' _ _ _ := rfl
  smul_mem' c X h a b e := by simp [h a b e]
def prp (K : Type) [CommRing K] (j : ZMod 2) : Matrix (Fin 3) (Fin 3) K →ₗ[K] adp K j where
  toFun X := ⟨Matrix.of fun a b => if pw a b = j then X a b else 0, fun a b e => by simp [e]⟩
  map_add' X Y := Subtype.ext (by ext a b; by_cases e : pw a b = j <;> simp [e])
  map_smul' c X := Subtype.ext (by ext a b; by_cases e : pw a b = j <;> simp [e])
def evp {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (σ : R →ₐ[O] R) (j : ZMod 2) : Submodule O R where
  carrier := {x | σ x = sg R j * x}
  add_mem' {x y} (h : _ = _) (h' : _ = _) := show _ = _ by rw [map_add, h, h', mul_add]
  zero_mem' := show _ = _ by simp
  smul_mem' c x (h : _ = _) := show _ = _ by rw [map_smul, h, mul_smul_comm]
section Pres
variable (O : Type) [CommRing O] [IsLocalRing O] {R : Type} [CommRing R] [Algebra O R] [IsCO O R] (σ : R →ₐ[O] R)
def derp (j : ZMod 2) : Submodule (ResidueField O) (R →ₗ[O] ResidueField O) :=
  PtDer (res O R) (ResidueField O) ⊓
    { carrier := {D | ∀ x, D (σ x) = sg (ResidueField O) j * D x}
      add_mem' := fun h h' x => by simp only [LinearMap.add_apply, h x, h' x, mul_add]
      zero_mem' := fun x => by simp
      smul_mem' := fun c D h x => by simp only [LinearMap.smul_apply, h x, smul_eq_mul, mul_left_comm] }
structure GPres where
  a : ℕ
  g : ℕ
  p : MvPowerSeries (Fin a ⊕ Fin g) O →ₐ[O] R
  κ : Type
  [fin : Fintype κ]
  f : κ → MvPowerSeries (Fin a ⊕ Fin g) O
  wf : κ → ZMod 2
  surj : Function.Surjective p
  var : ∀ s, p (MvPowerSeries.X s) ∈ maximalIdeal R
  part : ∀ j, (wtPart O (Space.Loc.par a g) j).map p.toLinearMap = evp σ j
  homog : IsHomog O (Space.Loc.par a g) (RingHom.ker p)
  min : ∀ h ∈ RingHom.ker p, ∀ s, MvPowerSeries.coeff (Finsupp.single s 1) h ∈ maximalIdeal O
  hf : ∀ u, f u ∈ wtPart O (Space.Loc.par a g) (wf u)
  ker : RingHom.ker p = Ideal.span (Set.range f)
  indep : ∀ c : κ → O, ∑ u, c u • f u ∈ maximalIdeal (MvPowerSeries (Fin a ⊕ Fin g) O) * RingHom.ker p →
    ∀ u, c u ∈ maximalIdeal O
attribute [instance] GPres.fin
end Pres
structure Space.Loc.IsInv {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsLocalRing O]
    {F : Frame l (ResidueField O)} {S : Space O F 3} {x : Ideal S.A} (L : S.Loc x) (σ : L.R →ₐ[L.O'] L.R) : Prop where
  sq : ∀ y, σ (σ y) = y
  ent : ∀ g a b, L.ρ.r g a b ∈ evp σ (pw a b)
  base : ∀ y : S.B, L.b y ∈ evp σ 0
end UpperTheory.V.Fr


