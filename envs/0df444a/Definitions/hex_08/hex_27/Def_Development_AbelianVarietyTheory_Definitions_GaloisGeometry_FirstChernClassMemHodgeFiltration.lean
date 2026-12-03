-- Prove2me | Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T08:03:52.894069+00:00
-- url     : https://prove2.me/theorems/082723fe-6aa5-5f47-a422-e610ec80a062
-- title:
--   First Chern Class Mem Hodge Filtration
-- statement:
--   Definitions and structural lemmas for First Chern Class Mem Hodge Filtration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FirstChernClassMemHodgeFiltration.lean

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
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
open CategoryTheory
namespace GlobalTheory.LogCris.CupModel
variable {b : Base} {L : b.Fun}
def rel (B : Type) [CommRing B] (q q' : Fin 2 → B) : Prop := ∃ u : Bˣ, ∀ i, q' i = u * q i
open Classical in

def ratio {B : Type} [CommRing B] (i j : Fin 2) (q : Fin 2 → B) : Bˣ :=
  if h : IsUnit (q i) ∧ IsUnit (q j) then h.1.unit * h.2.unit⁻¹ else 1
theorem ratio_eq {B : Type} [CommRing B] {i j : Fin 2} {q : Fin 2 → B} (a c : Bˣ) (ha : q i = a) (hc : q j = c) :
    ratio i j q = a * c⁻¹ := by
  have h : IsUnit (q i) ∧ IsUnit (q j) := ⟨ha ▸ a.isUnit, hc ▸ c.isUnit⟩
  rw [ratio, dif_pos h]
  congr 2 <;> ext <;> simp [ha, hc]
theorem ratio_rel {B : Type} [CommRing B] (i j : Fin 2) (q q' : Fin 2 → B) (h : rel B q q') :
    ratio i j q = ratio i j q' := by
  obtain ⟨u, hu⟩ := h
  by_cases h : IsUnit (q i) ∧ IsUnit (q j)
  · obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := h
    rw [ratio_eq a c ha.symm hc.symm, ratio_eq (u * a) (u * c) (by rw [hu, ← ha]; simp) (by rw [hu, ← hc]; simp),
      mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
  · have h' : ¬ (IsUnit (q' i) ∧ IsUnit (q' j)) := by simpa [hu] using h
    rw [ratio, ratio, dif_neg h, dif_neg h']
abbrev linePt (k : Type) [CommRing k] : CommRingCat.{0} ⥤ Type where
  obj B := (k →+* B) × Quot (rel B)
  map φ := TypeCat.ofHom fun y => (φ.hom.comp y.1, Quot.map (fun q i => φ.hom (q i))
    (fun _ _ ⟨u, hu⟩ => ⟨Units.map φ.hom.toMonoidHom u, fun i => by simp [hu]⟩) y.2)
  map_id _ := by ext ⟨s, ⟨q⟩⟩ <;> rfl
  map_comp _ _ := by ext ⟨s, ⟨q⟩⟩ <;> rfl
abbrev line (k : Type) [CommRing k] (τ : k) (hτ : τ = 1) : LogFun k τ where
  ι := Fin 0
  A := Fin 2
  Pt := linePt k
  str y := y.1
  str_map _ _ := rfl
  In i _ y := Quot.lift (fun q => IsUnit (q i)) (fun _ _ ⟨u, hu⟩ => by simp [hu]) y.2
  in_map := fun {_ _ _} φ {y} h => by
    obtain ⟨s, ⟨q⟩⟩ := y
    exact IsUnit.map φ.hom h
  f _ i := i.elim0
  f_map i := i.elim0
  g _ _ i := i.elim0
  g_map i := i.elim0
  f_eq i := i.elim0
  g_self i := i.elim0
  g_comp i := i.elim0
  prod_f _ := by simp [hτ]
  prod_g _ _ := by simp
abbrev base1 : Base where
  R := ℚ
  I := ⊥
  γ := dividedPowersBot ℚ
  t := 1
  p := 0
abbrev lineL : base1.Fun := line _ _ (map_one _)
def degOne : LB lineL where
  g α β _ y := Quot.lift (ratio β α) (ratio_rel β α) y.2
  g_map := fun {α β B B'} φ {y} h1 h2 => by
    obtain ⟨s, ⟨q⟩⟩ := y
    obtain ⟨a, ha⟩ : IsUnit (q α) := h1
    obtain ⟨c, hc⟩ : IsUnit (q β) := h2
    change ratio β α (fun i => φ.hom (q i)) = Units.map _ (ratio β α q)
    rw [ratio_eq c a hc.symm ha.symm, ratio_eq (Units.map φ.hom.toMonoidHom c) (Units.map φ.hom.toMonoidHom a)
      (by rw [← hc]; rfl) (by rw [← ha]; rfl), map_mul, map_inv]
  g_self := fun {α B y} h => by
    obtain ⟨s, ⟨q⟩⟩ := y
    obtain ⟨a, ha⟩ : IsUnit (q α) := h
    change ratio α α q = 1
    rw [ratio_eq a a ha.symm ha.symm, mul_inv_cancel]
  g_comp := fun {α β γ B y} h1 h2 h3 => by
    obtain ⟨s, ⟨q⟩⟩ := y
    obtain ⟨a, ha⟩ : IsUnit (q α) := h1
    obtain ⟨c, hc⟩ : IsUnit (q β) := h2
    obtain ⟨e, he⟩ : IsUnit (q γ) := h3
    change ratio β α q * ratio γ β q = ratio γ α q
    rw [ratio_eq c a hc.symm ha.symm, ratio_eq e c he.symm hc.symm, ratio_eq e a he.symm ha.symm]
    calc c * a⁻¹ * (e * c⁻¹) = (c * c⁻¹) * (e * a⁻¹) := by ac_rfl
      _ = _ := by rw [mul_inv_cancel, one_mul]
end GlobalTheory.LogCris.CupModel
namespace GlobalTheory.CatH
end GlobalTheory.CatH


