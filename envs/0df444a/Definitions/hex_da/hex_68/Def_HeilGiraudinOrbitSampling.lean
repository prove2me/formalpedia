-- Prove2me | Definitions.hex_da.hex_68.Def_HeilGiraudinOrbitSampling
-- name    : HeilGiraudinOrbitSampling
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:03:33.846567+00:00
-- url     : https://prove2.me/theorems/da686801-9dc1-59a0-a802-92cbf86a499c
-- title:
--   Heilbronn Giraudin module GiraudinOrbitSampling
-- statement:
--   Module `GiraudinOrbitSampling` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinOrbitSampling.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Definitions.hex_d7.hex_ec.Def_HeilGiraudinIntegerSampling

/-! Adapted from OAI.Geometry.HeilbronnTriangle.{OrbitCardinality,OrbitUniform,OrbitSampling}
(local OpenAI reference). -/
namespace Heilbronn.Giraudin

noncomputable section

namespace OrbitUniform

variable {G X : Type*} [Group G] [MulAction G X]
def orbitFiberEquivStabilizer (x : X) (g : G) :
    {a : G // a • x = g • x} ≃ MulAction.stabilizer G x where
  toFun a := ⟨g⁻¹ * a.1, by
    change (g⁻¹ * a.1) • x = x
    rw [mul_smul, a.2, inv_smul_smul]⟩
  invFun a := ⟨g * a.1, by
    rw [mul_smul, a.2]⟩
  left_inv a := by
    apply Subtype.ext
    simp
  right_inv a := by
    apply Subtype.ext
    simp

theorem card_orbit_fiber (x y : X) (hy : y ∈ MulAction.orbit G x) :
    Nat.card {g : G // g • x = y} = Nat.card (MulAction.stabilizer G x) := by
  obtain ⟨g, rfl⟩ := hy
  exact Nat.card_congr (orbitFiberEquivStabilizer x g)

theorem orbit_card_mul_stabilizer_card (x : X) :
    Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) =
      Nat.card G := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G x)
theorem orbit_fiber_probability [Finite G] (x y : X)
    (hy : y ∈ MulAction.orbit G x) :
    (Nat.card {g : G // g • x = y} : ℝ) / Nat.card G =
      1 / Nat.card (MulAction.orbit G x) := by
  rw [card_orbit_fiber x y hy,
    ← orbit_card_mul_stabilizer_card (G := G) x, Nat.cast_mul]
  have hs : (Nat.card (MulAction.stabilizer G x) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer G x)).ne'
  rw [mul_comm (Nat.card (MulAction.orbit G x) : ℝ), div_mul_eq_div_div,
    div_self hs]

theorem uniform_mass_eq_fiber_probability [Fintype G] [DecidableEq X] (x y : X) :
    (∑ g : G, if g • x = y then (1 / (Nat.card G : ℝ)) else 0) =
      (Nat.card {g : G // g • x = y} : ℝ) / Nat.card G := by
  classical
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one_div]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_mass_of_mem_orbit [Fintype G] [DecidableEq X] (x y : X)
    (hy : y ∈ MulAction.orbit G x) :
    (∑ g : G, if g • x = y then (1 / (Nat.card G : ℝ)) else 0) =
      1 / Nat.card (MulAction.orbit G x) := by
  rw [uniform_mass_eq_fiber_probability]
  exact orbit_fiber_probability x y hy

theorem uniform_mass_of_not_mem_orbit [Fintype G] [DecidableEq X] (x y : X)
    (hy : y ∉ MulAction.orbit G x) :
    (∑ g : G, if g • x = y then (1 / (Nat.card G : ℝ)) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  apply if_neg
  intro hg
  exact hy ⟨g, hg⟩

end OrbitUniform

namespace OrbitSampling

def orbitFinset (G : Type*) {X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : Finset X := by
  classical
  exact Finset.univ.filter (fun y => y ∈ MulAction.orbit G x)

 theorem mem_orbitFinset {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x y : X) : y ∈ orbitFinset G x ↔ y ∈ MulAction.orbit G x := by
  classical
  simp [orbitFinset]

 theorem orbitFinset_nonempty {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : (orbitFinset G x).Nonempty := by
  exact ⟨x, (mem_orbitFinset x x).mpr (MulAction.mem_orbit_self x)⟩

 theorem card_orbitFinset {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (x : X) : (orbitFinset G x).card = Nat.card (MulAction.orbit G x) := by
  classical
  simp only [orbitFinset, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniform_pushforward {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] [Fintype X] (x y : X) :
    LiftingProbability.pushforwardMass (fun _ : G => 1 / (Nat.card G : ℝ))
      (fun g => g • x) y = LiftingProbability.mainMass (orbitFinset G x) y := by
  classical
  have hsum : LiftingProbability.pushforwardMass (fun _ : G => 1 / (Nat.card G : ℝ))
      (fun g => g • x) y =
      ∑ g : G, if g • x = y then 1 / (Nat.card G : ℝ) else 0 := by
    unfold LiftingProbability.pushforwardMass
    apply Finset.sum_congr rfl
    intro g hg
    by_cases h : g • x = y
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hsum]
  by_cases hy : y ∈ MulAction.orbit G x
  · rw [OrbitUniform.uniform_mass_of_mem_orbit x y hy]
    have hym := (mem_orbitFinset x y).mpr hy
    simp [LiftingProbability.mainMass, hym, card_orbitFinset]
  · rw [OrbitUniform.uniform_mass_of_not_mem_orbit x y hy]
    have hym : y ∉ orbitFinset G x := mt (mem_orbitFinset x y).mp hy
    simp [LiftingProbability.mainMass, hym]

abbrev MainGroup (h : ℕ) := Matrix.SpecialLinearGroup (Fin 3) (ZMod h)

theorem sl_averaged_columns_eq_liftedMass {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h) (w : Ω → ℝ)
    (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ)
    (x : Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift) :
    (∑ G : MainGroup h, (1 / (Nat.card (MainGroup h) : ℝ)) *
      ∑ ω, w ω * ∏ i,
        IntegerSampling.columnLaw h q L shift ((G • C) i) (V ω) s (x i)) =
      LiftingProbability.liftedMass
        (fun x i => IntegerSampling.residue h (x i))
        (fun x i => IntegerSampling.residue q (x i))
        (orbitFinset (MainGroup h) C) w V s (L ^ 9) x := by
  classical
  exact LiftingProbability.averaged_columns_eq_liftedMass
    (IntegerSampling.residue h) (IntegerSampling.residue q)
    (fun G : MainGroup h => G • C) (fun _ => 1 / (Nat.card (MainGroup h) : ℝ))
    w V (orbitFinset (MainGroup h) C) s L (uniform_pushforward C) x

theorem sl_action_transpose (h : ℕ) (G : MainGroup h)
    (C : Fin 3 → Fin 3 → ZMod h) :
    Matrix.transpose (G • C) = G.val * Matrix.transpose C := by
  ext i j
  rfl

theorem sl_action_det (h : ℕ) (G : MainGroup h)
    (C : Fin 3 → Fin 3 → ZMod h) :
    Matrix.det (Matrix.transpose (G • C)) = Matrix.det (Matrix.transpose C) := by
  rw [sl_action_transpose, Matrix.det_mul, G.property, one_mul]

def integralMatrix {N : ℕ} {shift : Fin 3 → ℤ}
    (x : Fin 3 → IntegerSampling.Box N 3 shift) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => (x j i).val

theorem integralMatrix_reduction_of_mem_orbit (h q L : ℕ) [NeZero h]
    (shift : Fin 3 → ℤ) (C : Fin 3 → Fin 3 → ZMod h)
    (x : Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift)
    (hx : (fun i => IntegerSampling.residue h (x i)) ∈ orbitFinset (MainGroup h) C) :
    ∃ G : MainGroup h, (integralMatrix x).map (Int.cast : ℤ → ZMod h) =
      G.val * Matrix.transpose C := by
  obtain ⟨G, hG⟩ := (mem_orbitFinset C _).mp hx
  refine ⟨G, ?_⟩
  change Matrix.transpose (fun i => IntegerSampling.residue h (x i)) = G.val * Matrix.transpose C
  rw [← hG, sl_action_transpose]

theorem sl_exact_lifting_identity {Ω : Type*} [Fintype Ω]
    (h q L : ℕ) [NeZero h] [NeZero q] (hL : 0 < L) (shift : Fin 3 → ℤ)
    (C : Fin 3 → Fin 3 → ZMod h) (w : Ω → ℝ)
    (V : Ω → Finset (Fin 3 → ZMod q)) (s : ℕ) (hs : 0 < s)
    (E : Finset (Fin 3 → IntegerSampling.Box (L * (h * q)) 3 shift)) :
    (∑ x ∈ E, ∑ G : MainGroup h, (1 / (Nat.card (MainGroup h) : ℝ)) *
      ∑ ω, w ω * ∏ i,
        IntegerSampling.columnLaw h q L shift ((G • C) i) (V ω) s (x i)) =
      (h : ℝ) ^ 9 / ((L * (h * q) : ℕ) ^ 9 * ((orbitFinset (MainGroup h) C).card : ℝ)) *
        ∑ x ∈ E.filter (fun x =>
          (fun i => IntegerSampling.residue h (x i)) ∈ orbitFinset (MainGroup h) C),
          LiftingProbability.auxiliaryWeight q s w V
            (fun i => IntegerSampling.residue q (x i)) := by
  classical
  simp_rw [sl_averaged_columns_eq_liftedMass]
  exact LiftingProbability.exact_lifting_identity _ _ _ (orbitFinset_nonempty C)
    w V s h q L hs (Nat.pos_of_ne_zero (NeZero.ne h))
    (Nat.pos_of_ne_zero (NeZero.ne q)) hL E

end OrbitSampling
end
end Heilbronn.Giraudin

#print axioms Heilbronn.Giraudin.OrbitSampling.sl_exact_lifting_identity


