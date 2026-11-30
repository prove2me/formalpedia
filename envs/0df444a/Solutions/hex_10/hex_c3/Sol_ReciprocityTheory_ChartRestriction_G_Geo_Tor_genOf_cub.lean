-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.genOf_cub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:20:06.546906+00:00
-- url     : https://prove2.me/submissions/c17b0eec-9fbf-41a3-8fb8-36397e56644a

import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_a8.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubicalLawRight
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) {T : Over S}
include c
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (x y z : T ⟶ A) : GenOf L.L fun _ _ h => h (x * y * z).left * (h (x * y).left)⁻¹ * (h (x * z).left)⁻¹ *
    (h (y * z).left)⁻¹ * h x.left * h y.left * h z.left * (h (1 : T ⟶ A).left)⁻¹ := by
  have hx3 : ∀ k, lift x (lift y z) ≫ x3 A k = ![x, y, z] k := by
    intro k
    fin_cases k <;> simp [x3]
  have hfold : ∀ l : List (Fin 3),
      lift x (lift y z) ≫ l.foldr (fun k acc => padd A (x3 A k) acc) (pzero A (G3 A)) =
        l.foldr (fun k acc => padd A (![x, y, z] k) acc) (pzero A T) := by
    intro l
    induction l with
    | nil =>
      simp only [List.foldr_nil, pzero]
      rw [← Category.assoc, comp_toUnit]
    | cons k l ih =>
      simp only [List.foldr_cons]
      rw [← ih, ← hx3 k]
      simp only [padd, ← Category.assoc, comp_lift]
  have hps : ∀ I : Finset (Fin 3),
      (lift x (lift y z)).left ≫ (psum A (x3 A) I).left = (psum A ![x, y, z] I).left := by
    intro I
    rw [← Over.comp_left]
    simp only [psum, hfold]
  have hpm : ∀ a b : T ⟶ A, padd A a b = a * b := fun _ _ => rfl
  have hpz : pzero A T = (1 : T ⟶ A) := rfl
  have e012 : psum A ![x, y, z] {0, 1, 2} = x * y * z := by
    have hl : (List.finRange 3).filter (· ∈ ({0, 1, 2} : Finset (Fin 3))) = [0, 1, 2] := by decide
    simp only [psum, hl, List.foldr_cons, List.foldr_nil, hpm, hpz]
    show x * (y * (z * 1)) = x * y * z
    rw [_root_.mul_one, _root_.mul_assoc]
  have e01 : psum A ![x, y, z] {0, 1} = x * y := by
    have hl : (List.finRange 3).filter (· ∈ ({0, 1} : Finset (Fin 3))) = [0, 1] := by decide
    simp only [psum, hl, List.foldr_cons, List.foldr_nil, hpm, hpz]
    show x * (y * 1) = x * y
    rw [_root_.mul_one]
  have e02 : psum A ![x, y, z] {0, 2} = x * z := by
    have hl : (List.finRange 3).filter (· ∈ ({0, 2} : Finset (Fin 3))) = [0, 2] := by decide
    simp only [psum, hl, List.foldr_cons, List.foldr_nil, hpm, hpz]
    show x * (z * 1) = x * z
    rw [_root_.mul_one]
  have e12 : psum A ![x, y, z] {1, 2} = y * z := by
    have hl : (List.finRange 3).filter (· ∈ ({1, 2} : Finset (Fin 3))) = [1, 2] := by decide
    simp only [psum, hl, List.foldr_cons, List.foldr_nil, hpm, hpz]
    show y * (z * 1) = y * z
    rw [_root_.mul_one]
  have e0 : psum A ![x, y, z] {0} = x := by
    have hl : (List.finRange 3).filter (· ∈ ({0} : Finset (Fin 3))) = [0] := by decide
    simp only [psum, hl, List.foldr_cons, List.foldr_nil, hpm, hpz]
    show x * 1 = x
    rw [_root_.mul_one]
  have e1 : psum A ![x, y, z] {1} = y := by
    have hl : (List.finRange 3).filter (· ∈ ({1} : Finset (Fin 3))) = [1] := by decide
    simp only [psum, hl, List.foldr_cons, List.foldr_nil, hpm, hpz]
    show y * 1 = y
    rw [_root_.mul_one]
  have e2 : psum A ![x, y, z] {2} = z := by
    have hl : (List.finRange 3).filter (· ∈ ({2} : Finset (Fin 3))) = [2] := by decide
    simp only [psum, hl, List.foldr_cons, List.foldr_nil, hpm, hpz]
    show z * 1 = z
    rw [_root_.mul_one]
  have eE : psum A ![x, y, z] ∅ = 1 := by
    have hl : (List.finRange 3).filter (· ∈ (∅ : Finset (Fin 3))) = [] := by decide
    simp only [psum, hl, List.foldr_nil, hpz]
  have hcube : ∀ {U : Type} [CommGroup U] (f : Finset (Fin 3) → U),
      ∏ I : ULift.{0} (Finset (Fin 3)), f I.down ^ ((-1 : ℤ) ^ (3 - I.down.card)) =
        f {0, 1, 2} * (f {0, 1})⁻¹ * (f {0, 2})⁻¹ * (f {1, 2})⁻¹ * f {0} * f {1} * f {2} * (f ∅)⁻¹ := by
    intro U _ f
    rw [Fintype.prod_equiv Equiv.ulift (fun I => f I.down ^ ((-1 : ℤ) ^ (3 - I.down.card)))
      (fun I => f I ^ ((-1 : ℤ) ^ (3 - I.card))) (fun _ => rfl)]
    rw [← Finset.powerset_univ, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide]
    have h0 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
    have h1 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
    have h2 : (∅ : Finset (Fin 3)) ≠ {2} := by decide
    have h3 : ({2} : Finset (Fin 3)).powerset = {∅, {2}} := by decide
    simp only [Finset.prod_powerset_insert h0, Finset.prod_powerset_insert h1, h3,
      Finset.prod_pair h2, Finset.insert_empty]
    have c3 : (-1 : ℤ) ^ (3 - ({0, 1, 2} : Finset (Fin 3)).card) = 1 := by decide
    have c01 : (-1 : ℤ) ^ (3 - ({0, 1} : Finset (Fin 3)).card) = -1 := by decide
    have c02 : (-1 : ℤ) ^ (3 - ({0, 2} : Finset (Fin 3)).card) = -1 := by decide
    have c12 : (-1 : ℤ) ^ (3 - ({1, 2} : Finset (Fin 3)).card) = -1 := by decide
    have c0 : (-1 : ℤ) ^ (3 - ({0} : Finset (Fin 3)).card) = 1 := by decide
    have c1 : (-1 : ℤ) ^ (3 - ({1} : Finset (Fin 3)).card) = 1 := by decide
    have c2 : (-1 : ℤ) ^ (3 - ({2} : Finset (Fin 3)).card) = 1 := by decide
    have cE : (-1 : ℤ) ^ (3 - (∅ : Finset (Fin 3)).card) = -1 := by decide
    simp only [c3, c01, c02, c12, c0, c1, c2, cE, zpow_one, zpow_neg_one]
    first
    | ac_rfl
    | (apply Additive.ofMul.injective
       simp only [ofMul_mul, ofMul_inv]
       abel)
  refine ⟨ULift.{0} (Finset (Fin 3)), inferInstance,
    fun I => (lift x (lift y z)).left ≫ (psum A (x3 A) I.down).left, fun I => (-1 : ℤ) ^ (3 - I.down.card),
    LB.pullGen L.L (thφ A (x3 A)) thε c.t (lift x (lift y z)).left,
    pullGen_isGen L.L (thφ A (x3 A)) thε c.t c.isGen (lift x (lift y z)).left, fun U _ h => ?_⟩
  simp only [hps]
  rw [hcube (fun I => h (psum A ![x, y, z] I).left)]
  simp only [e012, e01, e02, e12, e0, e1, e2, eE]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
