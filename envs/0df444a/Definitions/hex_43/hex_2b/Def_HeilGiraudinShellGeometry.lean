-- Prove2me | Definitions.hex_43.hex_2b.Def_HeilGiraudinShellGeometry
-- name    : HeilGiraudinShellGeometry
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:21:26.496339+00:00
-- url     : https://prove2.me/theorems/432bf7c2-72d0-55d3-b3fd-88255c1dad86
-- title:
--   Heilbronn Giraudin module GiraudinShellGeometry
-- statement:
--   Module `GiraudinShellGeometry` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinShellGeometry.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

/- Copyright OpenAI. Licensed under the Apache License, Version 2.0. -/
import Definitions.hex_e5.hex_b4.Def_HeilGiraudinFixedDet
import Definitions.hex_04.hex_78.Def_HeilGiraudinCompositeMoment
import Definitions.hex_94.hex_1e.Def_HeilGiraudinAuxiliaryWeights
import Definitions.hex_8f.hex_95.Def_HeilGiraudinAuxiliaryCap
import Mathlib

/-! Generic rank-two shell geometry, from the local reference. In the exceptional
case the actual slab law allows the weight bound with `h^2` rather than `h^12`. -/

/-! Port of `OAI.Geometry.HeilbronnTriangle.ZeroEqualAdditional`. -/

namespace OAI


noncomputable section

open MeasureTheory

namespace Problem355.ZeroEqualAdditional

theorem fiber_bound {X I h q r g W : ℝ}
    (hI : 0 < I) (hq : 0 < q) (hr : 0 < r) (hg : 0 < g)
    (hW : 0 ≤ W) (hpairing : g ^ 3 ≤ I * h ^ 2) :
    W * (9 * Real.pi * X ^ 2 / (q * (I * r / g))) ^ 3 ≤
      W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2 * r ^ 3) := by
  have hid : W * (9 * Real.pi * X ^ 2 / (q * (I * r / g))) ^ 3 =
      (W * (9 * Real.pi) ^ 3 * X ^ 6 / (q ^ 3 * I ^ 3 * r ^ 3)) * g ^ 3 := by
    field_simp
  rw [hid]
  calc
    (W * (9 * Real.pi) ^ 3 * X ^ 6 / (q ^ 3 * I ^ 3 * r ^ 3)) * g ^ 3 ≤
        (W * (9 * Real.pi) ^ 3 * X ^ 6 / (q ^ 3 * I ^ 3 * r ^ 3)) * (I * h ^ 2) :=
      mul_le_mul_of_nonneg_left hpairing (by positivity)
    _ = W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2 * r ^ 3) := by
      field_simp

theorem sum_shell_bound (S : Finset (Fin 3 → ℤ)) (R X I h q W : ℝ)
    (hR : 1 ≤ R) (hI : 0 < I) (hq : 0 < q) (hW : 0 ≤ W)
    (g F : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hF : ∀ x ∈ S, F x ≤
      W * (9 * Real.pi * X ^ 2 /
        (q * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3) :
    ∑ x ∈ S, F x ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2) := by
  have hRp : 0 < R := by linarith
  let C := W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 /
    (q ^ 3 * I ^ 2 * R ^ 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (x : Fin 3 → ℤ) (hx : x ∈ S) : F x ≤ C := by
    have hr : 0 < ‖LatticeBox.realVector x‖ := hRp.trans_le (hshell x hx).1
    refine (hF x hx).trans ((fiber_bound hI hq hr (hg x hx) hW (hpairing x hx)).trans ?_)
    dsimp [C]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
    exact (hshell x hx).1
  have hc : (S.card : ℝ) ≤ 125 * R ^ 3 :=
    LatticeBox.card_le_onehundredtwentyfive_mul_cube hR S
      (fun x hx i => (LatticeBox.abs_coord_le_norm x i).trans (hshell x hx).2)
  calc
    ∑ x ∈ S, F x ≤ ∑ _x ∈ S, C := Finset.sum_le_sum hbound
    _ = (S.card : ℝ) * C := by simp
    _ ≤ (125 * R ^ 3) * C := mul_le_mul_of_nonneg_right hc hC
    _ = 125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2) := by
      dsimp [C]
      field_simp

theorem weighted_lattice_shell_bound
    (S : Finset (Fin 3 → ℤ)) (R X I h q W : ℝ)
    (hR : 1 ≤ R) (hX : 0 ≤ X) (hI : 0 < I) (hq : 0 < q) (hW : 0 ≤ W)
    (g : (Fin 3 → ℤ) → ℝ)
    (K : (x : Fin 3 → ℤ) → Submodule ℤ (IntegralPlaneLattice.plane x))
    [∀ x, DiscreteTopology (K x)] [∀ x, IsZLattice ℝ (K x)]
    (A : (x : Fin 3 → ℤ) → Finset (Fin 3 → K x))
    (weight : (x : Fin 3 → ℤ) → (Fin 3 → K x) → ℝ)
    (hdim : ∀ x ∈ S, Module.finrank ℝ (IntegralPlaneLattice.plane x) = 2)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcovol : ∀ x ∈ S, ZLattice.covolume (K x) =
      q * (I * ‖LatticeBox.realVector x‖ / g x))
    (hweight : ∀ x ∈ S, ∀ a ∈ A x, weight x a ≤ W)
    (hnorm : ∀ x ∈ S, ∀ a ∈ A x, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ X)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)]) :
    ∑ x ∈ S, ∑ a ∈ A x, weight x a ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (q ^ 3 * I ^ 2) := by
  apply sum_shell_bound S R X I h q W hR hI hq hW g
    (fun x => ∑ a ∈ A x, weight x a) hshell hg hpairing
  intro x hx
  have hc := LatticePacking.plane_spanning_triples_card_le
    (hdim x hx) (K x) (A x) X hX (hnorm x hx) (hpair x hx)
  rw [hcovol x hx] at hc
  calc
    ∑ a ∈ A x, weight x a ≤ ∑ _a ∈ A x, W :=
      Finset.sum_le_sum (hweight x hx)
    _ = W * ((A x).card : ℝ) := by simp [mul_comm]
    _ ≤ W * (9 * Real.pi * X ^ 2 /
        (q * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW

end Problem355.ZeroEqualAdditional

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.PlaneReduction`. -/

namespace OAI


namespace Problem355.PlaneReduction

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

lemma intCast_sum_mul (q : ℕ) (x y : ι → ℤ) :
    ((∑ i, x i * y i : ℤ) : ZMod q) =
      ∑ i, (x i : ZMod q) * (y i : ZMod q) := by
  simp

theorem lift_orthogonal (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, (∑ i, x i * w i = 0) ∧
      ∀ i, (w i : ZMod q) = v i := by
  classical
  choose a ha using fun i => ZMod.intCast_surjective (v i)
  let t : ℤ := ∑ i, x i * a i
  have ht : (t : ZMod q) = 0 := by
    simpa [t, ha] using hv
  refine ⟨fun i => a i - t * z i, ?_, ?_⟩
  · calc
      (∑ i, x i * (a i - t * z i)) =
          (∑ i, x i * a i) - t * (∑ i, x i * z i) := by
            simp only [mul_sub, Finset.sum_sub_distrib,
              Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hz]; simp [t]
  · intro i
    simp [ht, ha]

theorem lift_orthogonal_scaled (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (E : ℤ)
    (hE : IsUnit (E : ZMod q)) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, (∑ i, x i * w i = 0) ∧
      ∀ i, ((E * w i : ℤ) : ZMod q) = v i := by
  obtain ⟨u, hu⟩ := hE
  let v' : ι → ZMod q := fun i => (↑(u⁻¹) : ZMod q) * v i
  have hv' : ∑ i, (x i : ZMod q) * v' i = 0 := by
    calc
      (∑ i, (x i : ZMod q) * v' i) =
          (↑(u⁻¹) : ZMod q) * ∑ i, (x i : ZMod q) * v i := by
            simp only [v', Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = 0 := by rw [hv, mul_zero]
  obtain ⟨w, hw, hred⟩ := lift_orthogonal q x z hz v' hv'
  refine ⟨w, hw, ?_⟩
  intro i
  rw [Int.cast_mul, hred, ← hu]
  simp [v', ← mul_assoc]

theorem lift_orthogonal_mem (q : ℕ) (x z : ι → ℤ)
    (hz : ∑ i, x i * z i = 1) (E : ℤ)
    (hE : IsUnit (E : ZMod q)) (Λ : Submodule ℤ (ι → ℤ))
    (hΛ : ∀ w : ι → ℤ, E • w ∈ Λ) (v : ι → ZMod q)
    (hv : ∑ i, (x i : ZMod q) * v i = 0) :
    ∃ w : ι → ℤ, w ∈ Λ ∧ (∑ i, x i * w i = 0) ∧
      ∀ i, (w i : ZMod q) = v i := by
  obtain ⟨w, hw, hred⟩ := lift_orthogonal_scaled q x z hz E hE v hv
  refine ⟨E • w, hΛ w, ?_, ?_⟩
  · change (∑ i, x i * (E * w i)) = 0
    calc
      (∑ i, x i * (E * w i)) = E * ∑ i, x i * w i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [hw, mul_zero]
  · exact hred

theorem normal_reduction_ne_zero (q : ℕ) [Nontrivial (ZMod q)]
    (x z : ι → ℤ) (hz : ∑ i, x i * z i = 1) :
    (fun i => (x i : ZMod q)) ≠ 0 := by
  intro hx
  have hcast : (∑ i, (x i : ZMod q) * (z i : ZMod q)) = 1 := by
    simpa using congrArg (fun a : ℤ => (a : ZMod q)) hz
  have hxi : ∀ i, (x i : ZMod q) = 0 := fun i => congrFun hx i
  simp [hxi] at hcast

theorem annihilator_of_split_kernel {R : Type*} [CommRing R]
    (x z δ : ι → R) (hz : x ⬝ᵥ z = 1)
    (hδ : ∀ v : ι → R, x ⬝ᵥ v = 0 → δ ⬝ᵥ v = 0) :
    δ = (δ ⬝ᵥ z) • x := by
  apply dotProduct_eq
  intro v
  have hker : x ⬝ᵥ (v - (x ⬝ᵥ v) • z) = 0 := by
    simp [dotProduct_sub, dotProduct_smul, hz]
  have hd := hδ _ hker
  rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hd
  rw [smul_dotProduct, smul_eq_mul]
  exact (sub_eq_zero.mp hd).trans (mul_comm _ _)

theorem exists_in_kernel_not_annihilated_of_split {R : Type*} [CommRing R]
    (x z δ : ι → R) (hz : x ⬝ᵥ z = 1)
    (hδ : ∀ a : R, δ ≠ a • x) :
    ∃ v : ι → R, x ⬝ᵥ v = 0 ∧ δ ⬝ᵥ v ≠ 0 := by
  by_contra! h
  exact hδ _ (annihilator_of_split_kernel x z δ hz h)

theorem exists_in_kernel_not_annihilated {F : Type*} [Field F]
    (x δ : ι → F) (hx : x ≠ 0) (hδ : ∀ a : F, δ ≠ a • x) :
    ∃ v : ι → F, x ⬝ᵥ v = 0 ∧ δ ⬝ᵥ v ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  apply exists_in_kernel_not_annihilated_of_split x
    (Pi.single i (x i)⁻¹) δ _ hδ
  simp [dotProduct_single, hi]

end Problem355.PlaneReduction

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.PlaneFunctional`. -/

namespace OAI


noncomputable section

namespace Problem355.PlaneFunctional

variable {ι K : Type*} [Fintype ι] [Field K]

theorem exists_kernel_dot_eq_one (x d : ι → K) (hx : x ≠ 0)
    (hd : ¬ ∃ a : K, d = a • x) :
    ∃ v : ι → K, dotProduct x v = 0 ∧ dotProduct d v = 1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ (d i / x i) * x j := by
    by_contra! h
    apply hd
    refine ⟨d i / x i, ?_⟩
    funext j
    exact h j
  let u : ι → K := Pi.single j 1 - (x j / x i) • Pi.single i 1
  have hxu : dotProduct x u = 0 := by
    dsimp only [u]
    rw [dotProduct_sub, dotProduct_smul]
    simp only [dotProduct_single, mul_one, smul_eq_mul]
    rw [div_mul_cancel₀ _ hi, sub_self]
  have hduval : dotProduct d u = d j - (d i / x i) * x j := by
    dsimp only [u]
    rw [dotProduct_sub, dotProduct_smul]
    simp only [dotProduct_single, mul_one, smul_eq_mul]
    ring
  have hdu : dotProduct d u ≠ 0 := by
    rw [hduval]
    exact sub_ne_zero.mpr hj
  refine ⟨(dotProduct d u)⁻¹ • u, ?_, ?_⟩
  · rw [dotProduct_smul, hxu, smul_zero]
  · rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hdu]

def modularDotHom (q : ℕ) (d : ι → ZMod q) : (ι → ℤ) →+ ZMod q where
  toFun u := dotProduct d (fun i => (u i : ZMod q))
  map_zero' := by simp [dotProduct]
  map_add' u v := by
    simp only [Pi.add_apply, Int.cast_add, dotProduct, mul_add, Finset.sum_add_distrib]

theorem modularDot_surjective_of_plane_surjective (q : ℕ) [Fact q.Prime]
    (x d : ι → ZMod q) (hx : x ≠ 0)
    (hd : ¬ ∃ a : ZMod q, d = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    Function.Surjective ((modularDotHom q d).comp L.subtype) := by
  obtain ⟨v, hxv, hdv⟩ := exists_kernel_dot_eq_one x d hx hd
  intro a
  have hxa : dotProduct x (a • v) = 0 := by
    rw [dotProduct_smul, hxv, smul_zero]
  obtain ⟨w, hw⟩ := hL (a • v) hxa
  refine ⟨w, ?_⟩
  change dotProduct d (fun i => ((w : ι → ℤ) i : ZMod q)) = a
  simp only [hw]
  rw [dotProduct_smul, hdv, smul_eq_mul, mul_one]

theorem modular_equation_index (q : ℕ) [Fact q.Prime]
    (x d : ι → ZMod q) (hx : x ≠ 0)
    (hd : ¬ ∃ a : ZMod q, d = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    (((modularDotHom q d).comp L.subtype).ker).index = q := by
  rw [AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr
      (modularDot_surjective_of_plane_surjective q x d hx hd L hL),
    AddSubgroup.card_top]
  simpa only [Nat.card_eq_fintype_card] using ZMod.card q

/-- If a functional vanishes on the kernel of a nonzero functional `x`, it is a
multiple of `x`.  Elementary coordinate proof. -/
theorem eq_smul_of_forall_kernel_dot_eq_zero {K : Type*} [Field K] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x f : ι → K} (hx : x ≠ 0)
    (hf : ∀ v : ι → K, dotProduct x v = 0 → dotProduct f v = 0) :
    ∃ a : K, f = a • x := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  refine ⟨f i / x i, ?_⟩
  funext j
  have hker : dotProduct x (Pi.single j (1 : K) - (x j / x i) • Pi.single i (1 : K)) = 0 := by
    simp [dotProduct_sub, dotProduct_smul, dotProduct_single, hi]
  have hf0 := hf _ hker
  simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one] at hf0
  -- hf0 : f j - (x j / x i) * f i = 0
  have hfj : f j = x j / x i * f i := by linear_combination hf0
  rw [Pi.smul_apply, smul_eq_mul, hfj]
  field_simp

/-- Joint surjectivity of two modular dot functionals on the kernel plane of
`x`: the pair `(d₁ · -, d₂ · -)` hits every value when `d₁` is not a multiple of
`x` and no combination `d₂ - λ • d₁` is a multiple of `x`. -/
theorem modularDot_pair_surjective (q : ℕ) [Fact q.Prime]
    (x d₁ d₂ : ι → ZMod q) (hx : x ≠ 0)
    (hd₁ : ¬ ∃ a : ZMod q, d₁ = a • x)
    (hd₂ : ∀ lam : ZMod q, ¬ ∃ a : ZMod q, d₂ - lam • d₁ = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    Function.Surjective (fun w : L =>
      (dotProduct d₁ (fun i => ((w : ι → ℤ) i : ZMod q)),
       dotProduct d₂ (fun i => ((w : ι → ℤ) i : ZMod q)))) := by
  classical
  obtain ⟨v₁, hv₁x, hv₁₁⟩ := exists_kernel_dot_eq_one x d₁ hx hd₁
  set m : ZMod q := dotProduct d₂ v₁ with hm
  have hex : ∃ v₂ : ι → ZMod q, dotProduct x v₂ = 0 ∧
      dotProduct d₁ v₂ = 0 ∧ dotProduct d₂ v₂ = 1 := by
    by_contra! hnone
    -- `d₂ - m • d₁` vanishes on `ker x`
    have hvan : ∀ v : ι → ZMod q, dotProduct x v = 0 →
        dotProduct (d₂ - m • d₁) v = 0 := by
      intro v hvx
      set v' : ι → ZMod q := v - (dotProduct d₁ v) • v₁ with hv'
      have hv'x : dotProduct x v' = 0 := by
        simp [hv', dotProduct_sub, dotProduct_smul, hvx, hv₁x]
      have hv'₁ : dotProduct d₁ v' = 0 := by
        simp [hv', dotProduct_sub, dotProduct_smul, hv₁₁]
      have hv'₂ : dotProduct d₂ v' = 0 := by
        by_contra hne
        have h1 := hnone ((dotProduct d₂ v')⁻¹ • v') (by
          simp [dotProduct_smul, hv'x]) (by simp [dotProduct_smul, hv'₁])
        simp [dotProduct_smul, hne] at h1
      have h1 : dotProduct d₂ v' = dotProduct d₂ v - dotProduct d₁ v * m := by
        simp [hv', dotProduct_sub, dotProduct_smul, hm, mul_comm]
      rw [hv'₂] at h1
      have h2 : dotProduct d₂ v - m * dotProduct d₁ v = 0 := by
        linear_combination h1.symm
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      exact h2
    obtain ⟨a, ha⟩ := eq_smul_of_forall_kernel_dot_eq_zero (K := ZMod q) hx hvan
    exact hd₂ m ⟨a, ha⟩
  obtain ⟨v₂, hv₂x, hv₂₁, hv₂₂⟩ := hex
  rintro ⟨a₁, a₂⟩
  set v : ι → ZMod q := a₁ • v₁ + (a₂ - a₁ * m) • v₂ with hv
  have hvx : dotProduct x v = 0 := by
    simp [hv, dotProduct_add, dotProduct_smul, hv₁x, hv₂x]
  obtain ⟨w, hw⟩ := hL v hvx
  refine ⟨w, ?_⟩
  have e1 : dotProduct d₁ v = a₁ := by
    simp [hv, dotProduct_add, dotProduct_smul, hv₁₁, hv₂₁]
  have e2 : dotProduct d₂ v = a₂ := by
    simp [hv, dotProduct_add, dotProduct_smul, hm, hv₂₂]
  simp only [hw, Prod.mk.injEq]
  exact ⟨e1, e2⟩

/-- The joint kernel of two modular dot functionals inside a lifted plane has
index `q ^ 2`. -/
theorem modular_two_equation_index (q : ℕ) [Fact q.Prime]
    (x d₁ d₂ : ι → ZMod q) (hx : x ≠ 0)
    (hd₁ : ¬ ∃ a : ZMod q, d₁ = a • x)
    (hd₂ : ∀ lam : ZMod q, ¬ ∃ a : ZMod q, d₂ - lam • d₁ = a • x)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ i, ((w : ι → ℤ) i : ZMod q) = v i) :
    (((modularDotHom q d₁).comp L.subtype).ker ⊓
      ((modularDotHom q d₂).comp L.subtype).ker).index = q ^ 2 := by
  classical
  let Φ : L →+ (ZMod q × ZMod q) :=
    ((modularDotHom q d₁).comp L.subtype).prod ((modularDotHom q d₂).comp L.subtype)
  have hsurj : Function.Surjective Φ := modularDot_pair_surjective q x d₁ d₂ hx hd₁ hd₂ L hL
  have hker : Φ.ker =
      (((modularDotHom q d₁).comp L.subtype).ker ⊓
        ((modularDotHom q d₂).comp L.subtype).ker) := by
    ext w
    simp [Φ, modularDotHom, AddMonoidHom.mem_ker, Prod.ext_iff]
  rw [← hker, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.card_top]
  simp [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, pow_two]

end Problem355.PlaneFunctional

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.EqualCoordinatePlane`. -/

namespace OAI


noncomputable section

namespace Problem355.PlaneFunctional

variable {ι K : Type*} [Fintype ι] [Field K]

def coordinateDifference (i j : ι) : ι → K := by
  classical
  exact Pi.single i 1 - Pi.single j 1

@[simp] theorem coordinateDifference_dot (i j : ι) (v : ι → K) :
    dotProduct (coordinateDifference i j) v = v i - v j := by
  classical
  simp only [coordinateDifference, sub_dotProduct, single_dotProduct, one_mul]

omit [Fintype ι] in
theorem coordinateDifference_ne_zero {i j : ι} (hij : i ≠ j) :
    (coordinateDifference i j : ι → K) ≠ 0 := by
  classical
  intro h
  have hi := congrFun h i
  simp [coordinateDifference, hij] at hi

omit [Fintype ι] in

theorem not_exists_smul_swap (x d : ι → K) (hd : d ≠ 0)
    (hx : ¬ ∃ a : K, x = a • d) : ¬ ∃ a : K, d = a • x := by
  rintro ⟨a, ha⟩
  have hapos : a ≠ 0 := by
    intro hz
    apply hd
    simpa [hz] using ha
  apply hx
  refine ⟨a⁻¹, ?_⟩
  rw [ha, smul_smul, inv_mul_cancel₀ hapos, one_smul]

def equalCoordinateSubgroup (q : ℕ) [Fact q.Prime] (L : AddSubgroup (ι → ℤ)) (i j : ι) :
    AddSubgroup L :=
  ((modularDotHom q (coordinateDifference i j)).comp L.subtype).ker

@[simp] theorem mem_equalCoordinateSubgroup (q : ℕ) [Fact q.Prime] (L : AddSubgroup (ι → ℤ))
    (i j : ι) (v : L) :
    v ∈ equalCoordinateSubgroup q L i j ↔
      (((v : ι → ℤ) i : ℤ) : ZMod q) = (((v : ι → ℤ) j : ℤ) : ZMod q) := by
  change dotProduct (coordinateDifference i j)
    (fun a => (((v : ι → ℤ) a : ℤ) : ZMod q)) = 0 ↔ _
  rw [coordinateDifference_dot, sub_eq_zero]

theorem equalCoordinateSubgroup_index (q : ℕ) [Fact q.Prime]
    (x : ι → ZMod q) (hx : x ≠ 0) (i j : ι) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, x = a • coordinateDifference i j)
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ v : ι → ZMod q, dotProduct x v = 0 →
      ∃ w : L, ∀ a, ((w : ι → ℤ) a : ZMod q) = v a) :
    (equalCoordinateSubgroup q L i j).index = q := by
  exact modular_equation_index q x (coordinateDifference i j) hx
    (not_exists_smul_swap x (coordinateDifference i j)
      (coordinateDifference_ne_zero hij) hspan) L hL

end Problem355.PlaneFunctional

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.PlaneLines`. -/

namespace OAI


noncomputable section

namespace Problem355.PlaneLines

open scoped LinearAlgebra.Projectivization

variable {K V A : Type*} [Field K] [Finite K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup A]

omit [FiniteDimensional K V] in

theorem card_lines (hV : Module.finrank K V = 2) :
    Nat.card (ℙ K V) = Nat.card K + 1 :=
  Projectivization.card_of_finrank_two K V hV

theorem line_index (hV : Module.finrank K V = 2) (p : ℙ K V) :
    p.submodule.toAddSubgroup.index = Nat.card K := by
  have hp : Nat.card p.submodule = Nat.card K := by
    rw [Module.natCard_eq_pow_finrank (K := K), p.finrank_submodule, pow_one]
  have hcardV : Nat.card V = Nat.card K ^ 2 := by
    rw [Module.natCard_eq_pow_finrank (K := K), hV]
  have hindex := p.submodule.toAddSubgroup.card_mul_index
  change Nat.card p.submodule * p.submodule.toAddSubgroup.index = Nat.card V at hindex
  rw [hp, hcardV, pow_two] at hindex
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hindex

theorem line_preimage_index (hV : Module.finrank K V = 2)
    (f : A →+ V) (hf : Function.Surjective f) (p : ℙ K V) :
    (p.submodule.toAddSubgroup.comap f).index = Nat.card K := by
  rw [AddSubgroup.index_comap_of_surjective _ hf]
  exact line_index hV p

omit [Finite K] in

theorem exists_line_containing (hV : Module.finrank K V = 2)
    (W : Submodule K V) (hW : Module.finrank K W ≤ 1) :
    ∃ p : ℙ K V, W ≤ p.submodule := by
  by_cases hzero : Module.finrank K W = 0
  · have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K V)
    obtain ⟨p⟩ : Nonempty (ℙ K V) := inferInstance
    exact ⟨p, by rw [Submodule.finrank_eq_zero.mp hzero]; exact bot_le⟩
  · have hone : Module.finrank K W = 1 := by omega
    exact ⟨Projectivization.mk'' W hone, by simp⟩

omit [Finite K] in

theorem exists_line_containing_rows {κ : Type*} (hV : Module.finrank K V = 2)
    (rows : κ → V)
    (hrows : Module.finrank K (Submodule.span K (Set.range rows)) ≤ 1) :
    ∃ p : ℙ K V, ∀ i, rows i ∈ p.submodule := by
  obtain ⟨p, hp⟩ := exists_line_containing hV (Submodule.span K (Set.range rows)) hrows
  exact ⟨p, fun i => hp (Submodule.subset_span (Set.mem_range_self i))⟩

def normalMap (x : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K := dotProductBilin K K x

omit [Finite K] in

theorem normalMap_surjective (x : Fin 3 → K) (hx : x ≠ 0) :
    Function.Surjective (normalMap x) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    funext i
    exact h i
  intro a
  refine ⟨Pi.single i (a / x i), ?_⟩
  change dotProduct x (Pi.single i (a / x i)) = a
  rw [dotProduct_single]
  field_simp

omit [Finite K] in

theorem normal_plane_finrank (x : Fin 3 → K) (hx : x ≠ 0) :
    Module.finrank K (normalMap x).ker = 2 := by
  have h := (normalMap x).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (normalMap_surjective x hx),
    finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  norm_num at h
  omega

theorem card_normal_plane_lines (x : Fin 3 → K) (hx : x ≠ 0) :
    Nat.card (ℙ K (normalMap x).ker) = Nat.card K + 1 :=
  card_lines (normal_plane_finrank x hx)

def lineRows {κ : Type*} (s : Finset (κ → V)) (p : ℙ K V) : Finset (κ → V) := by
  classical
  exact s.filter fun rows => ∀ i, rows i ∈ p.submodule

theorem card_rows_le_lines_mul [Finite V] {κ : Type*}
    (hV : Module.finrank K V = 2) (s : Finset (κ → V)) (B : ℕ)
    (hrows : ∀ rows ∈ s,
      Module.finrank K (Submodule.span K (Set.range rows)) ≤ 1)
    (hcount : ∀ p : ℙ K V,
      (lineRows s p).card ≤ B) :
    s.card ≤ (Nat.card K + 1) * B := by
  classical
  let : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  let parts : ℙ K V → Finset (κ → V) :=
    fun p => lineRows s p
  have hcover : s ⊆ Finset.univ.biUnion parts := by
    intro rows hrow
    obtain ⟨p, hp⟩ := exists_line_containing_rows hV rows (hrows rows hrow)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by
      change rows ∈ lineRows s p
      simp only [lineRows, Finset.mem_filter]
      exact ⟨hrow, hp⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion parts).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ : Finset (ℙ K V)).card * B :=
      Finset.card_biUnion_le_card_mul _ parts B (fun p _ => hcount p)
    _ = (Nat.card K + 1) * B := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, card_lines hV]

def lineFiber {α κ : Type*} (s : Finset α) (rows : α → κ → V)
    (p : ℙ K V) : Finset α := by
  classical
  exact s.filter fun a => ∀ i, rows a i ∈ p.submodule

theorem card_family_le_lines_mul [Finite V] {α κ : Type*}
    (hV : Module.finrank K V = 2) (s : Finset α) (rows : α → κ → V) (B : ℕ)
    (hrank : ∀ a ∈ s,
      Module.finrank K (Submodule.span K (Set.range (rows a))) ≤ 1)
    (hcount : ∀ p : ℙ K V, (lineFiber (K := K) s rows p).card ≤ B) :
    s.card ≤ (Nat.card K + 1) * B := by
  classical
  let : Fintype (ℙ K V) := Fintype.ofFinite (ℙ K V)
  have hcover : s ⊆ Finset.univ.biUnion (lineFiber (K := K) s rows) := by
    intro a ha
    obtain ⟨p, hp⟩ := exists_line_containing_rows hV (rows a) (hrank a ha)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, by
      simp only [lineFiber, Finset.mem_filter]
      exact ⟨ha, hp⟩⟩
  calc
    s.card ≤ (Finset.univ.biUnion (lineFiber (K := K) s rows)).card := Finset.card_le_card hcover
    _ ≤ (Finset.univ : Finset (ℙ K V)).card * B :=
      Finset.card_biUnion_le_card_mul _ _ B (fun p _ => hcount p)
    _ = (Nat.card K + 1) * B := by
      rw [Finset.card_univ, Fintype.card_eq_nat_card, card_lines hV]

end Problem355.PlaneLines

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.IntegralPlaneReduction`. -/

namespace OAI


noncomputable section
namespace Problem355.IntegralPlaneReduction

abbrev Vector := Fin 3 → ℤ

def integralNormal (x : Vector) : Vector →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ x

def integralPlane (Λ : Submodule ℤ Vector) (x : Vector) : Submodule ℤ Vector :=
  Λ ⊓ (integralNormal x).ker

def reducedNormal (q : ℕ) (x : Vector) : Fin 3 → ZMod q := fun i => (x i : ZMod q)

@[simp] theorem mem_integralPlane (Λ : Submodule ℤ Vector) (x v : Vector) :
    v ∈ integralPlane Λ x ↔ v ∈ Λ ∧ dotProduct x v = 0 := Iff.rfl

def reductionHom (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector) :
    integralPlane Λ x →+ (PlaneLines.normalMap (reducedNormal q x)).ker where
  toFun v := ⟨fun i => ((v : Vector) i : ZMod q), by
    change dotProduct (reducedNormal q x) (fun i => ((v : Vector) i : ZMod q)) = 0
    have h := congrArg (fun z : ℤ => (z : ZMod q)) v.property.2
    simpa [integralNormal, reducedNormal, dotProduct] using h⟩
  map_zero' := by ext i; simp
  map_add' u v := by ext i; simp

@[simp] theorem reductionHom_apply (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector)
    (v : integralPlane Λ x) (i : Fin 3) :
    ((reductionHom q Λ x v : (PlaneLines.normalMap (reducedNormal q x)).ker) :
      Fin 3 → ZMod q) i = ((v : Vector) i : ZMod q) := rfl

theorem reductionHom_surjective (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x z : Vector)
    (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ) :
    Function.Surjective (reductionHom q Λ x) := by
  intro v
  obtain ⟨w, hwΛ, hwx, hwred⟩ := PlaneReduction.lift_orthogonal_mem q x z hz E hE Λ hΛ
    (v : Fin 3 → ZMod q) v.property
  refine ⟨⟨w, hwΛ, hwx⟩, ?_⟩
  apply Subtype.ext
  exact funext hwred

theorem reducedNormal_ne_zero (q : ℕ) [Nontrivial (ZMod q)] (x z : Vector)
    (hz : dotProduct x z = 1) : reducedNormal q x ≠ 0 :=
  PlaneReduction.normal_reduction_ne_zero q x z hz

open scoped LinearAlgebra.Projectivization

def lineLattice (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x : Vector)
    (p : ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) :
    AddSubgroup (integralPlane Λ x) :=
  p.submodule.toAddSubgroup.comap (reductionHom q Λ x)

theorem lineLattice_index (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector) (x z : Vector)
    (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ)
    (p : ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) :
    (lineLattice q Λ x p).index = q := by
  have h := PlaneLines.line_preimage_index
    (PlaneLines.normal_plane_finrank (reducedNormal q x) (reducedNormal_ne_zero q x z hz))
    (reductionHom q Λ x) (reductionHom_surjective q Λ x z hz E hE hΛ) p
  simpa [lineLattice, Nat.card_eq_fintype_card, ZMod.card] using h

theorem card_lines (q : ℕ) [Fact q.Prime] (x z : Vector) (hz : dotProduct x z = 1) :
    Nat.card (ℙ (ZMod q) (PlaneLines.normalMap (reducedNormal q x)).ker) = q + 1 := by
  simpa [Nat.card_eq_fintype_card, ZMod.card] using
    PlaneLines.card_normal_plane_lines (reducedNormal q x) (reducedNormal_ne_zero q x z hz)


/-- The integral plane `Λ ⊓ ker (x ·)` equals `integerPlaneIn x Λ`. -/
theorem integralPlane_eq_IntegralPlaneLattice.integerPlaneIn (Λ : Submodule ℤ Vector) (x : Vector) :
    integralPlane Λ x = IntegralPlaneLattice.integerPlaneIn x Λ := by
  ext v
  simp only [mem_integralPlane, IntegralPlaneLattice.integerPlaneIn, Submodule.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    exact h2

/-- The subgroup of the integral plane where two coordinates agree with a third
(pair `(i,j)` and pair `(i,k)` simultaneously). -/
def doubleEqualCoordinateSubgroup (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector)
    (x : Vector) (i j k : Fin 3) : AddSubgroup (IntegralPlaneLattice.integerPlaneIn x Λ) :=
  PlaneFunctional.equalCoordinateSubgroup q (IntegralPlaneLattice.integerPlaneIn x Λ).toAddSubgroup i j ⊓
    PlaneFunctional.equalCoordinateSubgroup q (IntegralPlaneLattice.integerPlaneIn x Λ).toAddSubgroup i k

@[simp] theorem mem_doubleEqualCoordinateSubgroup (q : ℕ) [Fact q.Prime]
    (Λ : Submodule ℤ Vector) (x : Vector) (i j k : Fin 3)
    (v : IntegralPlaneLattice.integerPlaneIn x Λ) :
    v ∈ doubleEqualCoordinateSubgroup q Λ x i j k ↔
      (((v : Vector) i : ℤ) : ZMod q) = (((v : Vector) j : ℤ) : ZMod q) ∧
        (((v : Vector) i : ℤ) : ZMod q) = (((v : Vector) k : ℤ) : ZMod q) := by
  rw [doubleEqualCoordinateSubgroup, AddSubgroup.mem_inf]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(PlaneFunctional.mem_equalCoordinateSubgroup q (IntegralPlaneLattice.integerPlaneIn x Λ).toAddSubgroup i j v).mp h1,
      (PlaneFunctional.mem_equalCoordinateSubgroup q (IntegralPlaneLattice.integerPlaneIn x Λ).toAddSubgroup i k v).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(PlaneFunctional.mem_equalCoordinateSubgroup q (IntegralPlaneLattice.integerPlaneIn x Λ).toAddSubgroup i j v).mpr h1,
      (PlaneFunctional.mem_equalCoordinateSubgroup q (IntegralPlaneLattice.integerPlaneIn x Λ).toAddSubgroup i k v).mpr h2⟩

/-- Index `q ^ 2` for the double-equal-coordinate subgroup of the integral
plane, under the non-degeneracy hypotheses that neither pair difference, nor
any combination `d₂ - λ • d₁`, is a multiple of the reduced normal. -/
theorem doubleEqualCoordinate_index (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector)
    (x z : Vector) (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hspan₁ : ¬ ∃ a : ZMod q,
      reducedNormal q x = a • PlaneFunctional.coordinateDifference i j)
    (hspan₂ : ∀ lam : ZMod q, ¬ ∃ a : ZMod q,
      PlaneFunctional.coordinateDifference i k -
        lam • PlaneFunctional.coordinateDifference i j =
          a • reducedNormal q x) :
    (doubleEqualCoordinateSubgroup q Λ x i j k).index = q ^ 2 := by
  have hmain := PlaneFunctional.modular_two_equation_index q (reducedNormal q x)
    (PlaneFunctional.coordinateDifference i j)
    (PlaneFunctional.coordinateDifference i k)
    (reducedNormal_ne_zero q x z hz)
    (PlaneFunctional.not_exists_smul_swap _ _ (PlaneFunctional.coordinateDifference_ne_zero hij) hspan₁)
    hspan₂ (IntegralPlaneLattice.integerPlaneIn x Λ).toAddSubgroup
    (by
      intro v hv
      obtain ⟨w, hwΛ, hwx, hwred⟩ :=
        PlaneReduction.lift_orthogonal_mem q x z hz E hE Λ hΛ v hv
      refine ⟨⟨w, ?_⟩, hwred⟩
      rw [IntegralPlaneLattice.integerPlaneIn]
      exact ⟨hwΛ, by
        change (IntegralPlaneLattice.integerDot x) w = 0
        · simpa [IntegralPlaneLattice.integerDot, dotProduct] using hwx⟩)
  have hEq : (doubleEqualCoordinateSubgroup q Λ x i j k) =
      (((PlaneFunctional.modularDotHom q (PlaneFunctional.coordinateDifference i j)).comp
          (IntegralPlaneLattice.integerPlaneIn x Λ).toAddSubgroup.subtype).ker ⊓
        ((PlaneFunctional.modularDotHom q (PlaneFunctional.coordinateDifference i k)).comp
          (IntegralPlaneLattice.integerPlaneIn x Λ).toAddSubgroup.subtype).ker) := by
    ext v
    simp [doubleEqualCoordinateSubgroup, PlaneFunctional.equalCoordinateSubgroup]
  rw [hEq]
  exact hmain

theorem equalCoordinate_index (q : ℕ) [Fact q.Prime] (Λ : Submodule ℤ Vector)
    (x z : Vector) (hz : dotProduct x z = 1) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hΛ : ∀ w : Vector, E • w ∈ Λ) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q,
      reducedNormal q x = a • PlaneFunctional.coordinateDifference i j) :
    (PlaneFunctional.equalCoordinateSubgroup q (integralPlane Λ x).toAddSubgroup i j).index = q := by
  apply PlaneFunctional.equalCoordinateSubgroup_index q (reducedNormal q x)
    (reducedNormal_ne_zero q x z hz) i j hij hspan
  intro v hv
  obtain ⟨w, hwΛ, hwx, hwred⟩ :=
    PlaneReduction.lift_orthogonal_mem q x z hz E hE Λ hΛ v hv
  exact ⟨⟨w, hwΛ, hwx⟩, hwred⟩

end Problem355.IntegralPlaneReduction

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.FiniteIndexPlane`. -/

namespace OAI


namespace Problem355.FiniteIndexPlane

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E]

theorem discrete_of_le (Γ L : Submodule ℤ E) [DiscreteTopology L]
    (hΓL : Γ ≤ L) : DiscreteTopology Γ := by
  apply DiscreteTopology.of_continuous_injective
    (f := Submodule.inclusion hΓL) _ (Submodule.inclusion_injective hΓL)
  change Continuous (fun x : Γ => (⟨x.1, hΓL x.2⟩ : L))
  fun_prop

theorem relIndex_nsmul_mem (Γ L : Submodule ℤ E) (x : E) (hx : x ∈ L) :
    Γ.toAddSubgroup.relIndex L.toAddSubgroup • x ∈ Γ := by
  exact (Γ.toAddSubgroup.addSubgroupOf L.toAddSubgroup).nsmul_index_mem
    (⟨x, hx⟩ : L.toAddSubgroup)

theorem isZLattice_of_relIndex_ne_zero [NormedSpace ℝ E] (Γ L : Submodule ℤ E)
    [DiscreteTopology Γ] [DiscreteTopology L] [IsZLattice ℝ L]
    (hindex : Γ.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) :
    IsZLattice ℝ Γ := by
  constructor
  apply top_unique
  rw [← IsZLattice.span_top (K := ℝ) (L := L)]
  apply Submodule.span_le.mpr
  intro x hx
  change x ∈ Submodule.span ℝ (Γ : Set E)
  have hmem := Submodule.subset_span (R := ℝ) (relIndex_nsmul_mem Γ L x hx)
  have hreal : (Γ.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) ≠ 0 := by
    exact_mod_cast hindex
  have hscaled := (Submodule.span ℝ (Γ : Set E)).smul_mem
    (Γ.toAddSubgroup.relIndex L.toAddSubgroup : ℝ)⁻¹ hmem
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hreal, one_smul] using hscaled

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem covolume_eq_index_mul (Γ L : Submodule ℤ E)
    [DiscreteTopology Γ] [DiscreteTopology L] [IsZLattice ℝ Γ] [IsZLattice ℝ L]
    (hΓL : Γ ≤ L) :
    ZLattice.covolume Γ =
      (Γ.toAddSubgroup.relIndex L.toAddSubgroup : ℝ) * ZLattice.covolume L := by
  have hvol := ZLattice.covolume_pos L volume
  exact (div_eq_iff hvol.ne').mp
    (ZLattice.covolume_div_covolume_eq_relIndex' Γ L hΓL)

theorem spanning_triples_card_le (hdim : Module.finrank ℝ E = 2)
    (Γ L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hΓL : Γ ≤ L) (m : ℕ) (hm : 0 < m)
    (hindex : Γ.toAddSubgroup.relIndex L.toAddSubgroup = m)
    (A : Finset (Fin 3 → Γ)) (R : ℝ) (hR : 0 ≤ R)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (A.card : ℝ) ≤
      (9 * Real.pi * R ^ 2 / ((m : ℝ) * ZLattice.covolume L)) ^ 3 := by
  let : DiscreteTopology Γ := discrete_of_le Γ L hΓL
  let : IsZLattice ℝ Γ := isZLattice_of_relIndex_ne_zero Γ L (by omega)
  have h := LatticePacking.plane_spanning_triples_card_le hdim Γ A R hR hA hpair
  rwa [covolume_eq_index_mul Γ L hΓL, hindex] at h

end Problem355.FiniteIndexPlane

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.EqualCoordinatePacking`. -/

namespace OAI


noncomputable section

namespace Problem355.EqualCoordinatePacking

open IntegralPlaneLattice

abbrev Vector := Fin 3 → ℤ

def embedding (x : Vector) (L : Submodule ℤ Vector) :
    integerPlaneIn x L →ₗ[ℤ] plane x :=
  (latticeIn x L).subtype.comp (kernelEquivIn x L).toLinearMap

theorem embedding_injective (x : Vector) (L : Submodule ℤ Vector) :
    Function.Injective (embedding x L) :=
  (Submodule.subtype_injective _).comp (kernelEquivIn x L).injective

@[simp] theorem embedding_coe (x : Vector) (L : Submodule ℤ Vector)
    (v : integerPlaneIn x L) :
    ((embedding x L v : plane x) : Ambient) = castVec v := rfl

def equalLattice (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j : Fin 3) : Submodule ℤ (plane x) :=
  ((PlaneFunctional.equalCoordinateSubgroup q (integerPlaneIn x L).toAddSubgroup i j).map
    (embedding x L).toAddMonoidHom).toIntSubmodule

theorem equalLattice_le (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j : Fin 3) :
    equalLattice q x L i j ≤ latticeIn x L := by
  rintro v ⟨w, hw, rfl⟩
  exact (kernelEquivIn x L w).property

theorem equalLattice_relIndex (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j) :
    (equalLattice q x L i j).toAddSubgroup.relIndex (latticeIn x L).toAddSubgroup = q := by
  have htop : (⊤ : AddSubgroup (integerPlaneIn x L)).map
      (embedding x L).toAddMonoidHom = (latticeIn x L).toAddSubgroup := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (kernelEquivIn x L w).property
    · intro hv
      refine ⟨(kernelEquivIn x L).symm ⟨v, hv⟩, trivial, ?_⟩
      exact congrArg (fun w : latticeIn x L => (w : plane x))
        ((kernelEquivIn x L).apply_symm_apply ⟨v, hv⟩)
  change ((PlaneFunctional.equalCoordinateSubgroup q
    (integerPlaneIn x L).toAddSubgroup i j).map (embedding x L).toAddMonoidHom).relIndex
      (latticeIn x L).toAddSubgroup = q
  rw [← htop, AddSubgroup.relIndex_map_map_of_injective _ _ (embedding_injective x L),
    AddSubgroup.relIndex_top_right]
  exact IntegralPlaneReduction.equalCoordinate_index q L x z hz E hE hL i j hij hspan

def doubleEqualLattice (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j k : Fin 3) : Submodule ℤ (plane x) :=
  ((IntegralPlaneReduction.doubleEqualCoordinateSubgroup q L x i j k).map
    (embedding x L).toAddMonoidHom).toIntSubmodule

theorem doubleEqualLattice_le (q : ℕ) [Fact q.Prime] (x : Vector)
    (L : Submodule ℤ Vector) (i j k : Fin 3) :
    doubleEqualLattice q x L i j k ≤ latticeIn x L := by
  rintro v ⟨w, hw, rfl⟩
  exact (kernelEquivIn x L w).property

theorem doubleEqualLattice_relIndex (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hspan₁ : ¬ ∃ a : ZMod q, (fun t => (x t : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (hspan₂ : ∀ lam : ZMod q, ¬ ∃ a : ZMod q,
      PlaneFunctional.coordinateDifference i k -
        lam • PlaneFunctional.coordinateDifference i j =
          a • (fun t => (x t : ZMod q))) :
    (doubleEqualLattice q x L i j k).toAddSubgroup.relIndex
      (latticeIn x L).toAddSubgroup = q ^ 2 := by
  have htop : (⊤ : AddSubgroup (integerPlaneIn x L)).map
      (embedding x L).toAddMonoidHom = (latticeIn x L).toAddSubgroup := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (kernelEquivIn x L w).property
    · intro hv
      refine ⟨(kernelEquivIn x L).symm ⟨v, hv⟩, trivial, ?_⟩
      exact congrArg (fun w : latticeIn x L => (w : plane x))
        ((kernelEquivIn x L).apply_symm_apply ⟨v, hv⟩)
  change ((IntegralPlaneReduction.doubleEqualCoordinateSubgroup q L x i j k).map
    (embedding x L).toAddMonoidHom).relIndex
      (latticeIn x L).toAddSubgroup = q ^ 2
  rw [← htop, AddSubgroup.relIndex_map_map_of_injective _ _ (embedding_injective x L),
    AddSubgroup.relIndex_top_right]
  exact IntegralPlaneReduction.doubleEqualCoordinate_index q L x z hz E hE hL i j k
    hij hik hspan₁ hspan₂

def row₂ (q : ℕ) [Fact q.Prime] (x : Vector) (L : Submodule ℤ Vector)
    (i j k : Fin 3) (v : integerPlaneIn x L)
    (hv₁ : ((v : Vector) i : ZMod q) = ((v : Vector) j : ZMod q))
    (hv₂ : ((v : Vector) i : ZMod q) = ((v : Vector) k : ZMod q)) :
    doubleEqualLattice q x L i j k :=
  ⟨embedding x L v, ⟨v,
    (IntegralPlaneReduction.mem_doubleEqualCoordinateSubgroup q L x i j k v).mpr
      ⟨hv₁, hv₂⟩, rfl⟩⟩

def row (q : ℕ) [Fact q.Prime] (x : Vector) (L : Submodule ℤ Vector)
    (i j : Fin 3) (v : integerPlaneIn x L)
    (hv : ((v : Vector) i : ZMod q) = ((v : Vector) j : ZMod q)) :
    equalLattice q x L i j :=
  ⟨embedding x L v, ⟨v,
    (PlaneFunctional.mem_equalCoordinateSubgroup q
      (integerPlaneIn x L).toAddSubgroup i j v).mpr hv, rfl⟩⟩

theorem matrices_card_le_allEqual (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (hspan₁ : ¬ ∃ a : ZMod q, (fun t => (x t : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (hspan₂ : ∀ lam : ZMod q, ¬ ∃ a : ZMod q,
      PlaneFunctional.coordinateDifference i k -
        lam • PlaneFunctional.coordinateDifference i j =
          a • (fun t => (x t : ZMod q)))
    (A : Finset (Fin 3 → Vector)) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ a ∈ A, ∀ t, a t ∈ integerPlaneIn x L)
    (hcoord₁ : ∀ a ∈ A, ∀ t, (a t i : ZMod q) = (a t j : ZMod q))
    (hcoord₂ : ∀ a ∈ A, ∀ t, (a t i : ZMod q) = (a t k : ZMod q))
    (hnorm : ∀ a ∈ A, ∀ t, ‖castVec (a t)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ t l : Fin 3,
      LinearIndependent ℝ ![castVec (a t), castVec (a l)]) :
    (A.card : ℝ) ≤
      (9 * Real.pi * R ^ 2 / (((q : ℝ) ^ 2) * ZLattice.covolume (latticeIn x L))) ^ 3 := by
  classical
  have hEne : E ≠ 0 := by
    intro he
    have hu := hE.ne_zero
    simp [he] at hu
  let : IsZLattice ℝ (latticeIn x L) := latticeIn_isZLattice x z hz L E hEne hL
  let T : {a // a ∈ A} → Fin 3 → doubleEqualLattice q x L i j k := fun a t =>
    row₂ q x L i j k ⟨a.val t, hrow a.val a.property t⟩
      (hcoord₁ a.val a.property t) (hcoord₂ a.val a.property t)
  have hTinj : Function.Injective T := by
    intro a b hab
    apply Subtype.ext
    funext t s
    have he := congrArg
      (fun v : doubleEqualLattice q x L i j k => ((v : plane x) : Ambient) s)
      (congrFun hab t)
    change (a.val t s : ℝ) = (b.val t s : ℝ) at he
    exact_mod_cast he
  have hcard : (A.attach.image T).card = A.card := by
    rw [Finset.card_image_of_injective _ hTinj, Finset.card_attach]
  have hbound := FiniteIndexPlane.spanning_triples_card_le
    (plane_finrank x z hz) (doubleEqualLattice q x L i j k) (latticeIn x L)
    (doubleEqualLattice_le q x L i j k) (q ^ 2) (pow_pos (Fact.out : q.Prime).pos 2)
    (doubleEqualLattice_relIndex q x z hz L E hE hL i j k hij hik hspan₁ hspan₂)
    (A.attach.image T) R hR
    (by
      intro b hb t
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hnorm a.val a.property t)
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨t, l, hkl⟩ := hpair a.val a.property
      refine ⟨t, l, LinearIndependent.of_comp (plane x).subtype ?_⟩
      convert hkl using 1
      ext t
      fin_cases t <;> rfl)
  rw [hcard] at hbound
  refine hbound.trans_eq ?_
  push_cast
  ring_nf

theorem matrices_card_le (q : ℕ) [Fact q.Prime]
    (x z : Vector) (hz : dotProduct x z = 1)
    (L : Submodule ℤ Vector) (E : ℤ) (hE : IsUnit (E : ZMod q))
    (hL : ∀ v : Vector, E • v ∈ L) (i j : Fin 3) (hij : i ≠ j)
    (hspan : ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (A : Finset (Fin 3 → Vector)) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ a ∈ A, ∀ k, a k ∈ integerPlaneIn x L)
    (hcoord : ∀ a ∈ A, ∀ k, (a k i : ZMod q) = (a k j : ZMod q))
    (hnorm : ∀ a ∈ A, ∀ k, ‖castVec (a k)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (a k), castVec (a l)]) :
    (A.card : ℝ) ≤
      (9 * Real.pi * R ^ 2 / ((q : ℝ) * ZLattice.covolume (latticeIn x L))) ^ 3 := by
  classical
  have hEne : E ≠ 0 := by
    intro he
    have hu := hE.ne_zero
    simp [he] at hu
  let : IsZLattice ℝ (latticeIn x L) := latticeIn_isZLattice x z hz L E hEne hL
  let T : {a // a ∈ A} → Fin 3 → equalLattice q x L i j := fun a k =>
    row q x L i j ⟨a.val k, hrow a.val a.property k⟩ (hcoord a.val a.property k)
  have hTinj : Function.Injective T := by
    intro a b hab
    apply Subtype.ext
    funext k t
    have he := congrArg
      (fun v : equalLattice q x L i j => ((v : plane x) : Ambient) t)
      (congrFun hab k)
    change (a.val k t : ℝ) = (b.val k t : ℝ) at he
    exact_mod_cast he
  have hcard : (A.attach.image T).card = A.card := by
    rw [Finset.card_image_of_injective _ hTinj, Finset.card_attach]
  have hbound := FiniteIndexPlane.spanning_triples_card_le
    (plane_finrank x z hz) (equalLattice q x L i j) (latticeIn x L)
    (equalLattice_le q x L i j) q (Fact.out : q.Prime).pos
    (equalLattice_relIndex q x z hz L E hE hL i j hij hspan)
    (A.attach.image T) R hR
    (by
      intro b hb k
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact hnorm a.val a.property k)
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨k, l, hkl⟩ := hpair a.val a.property
      refine ⟨k, l, LinearIndependent.of_comp (plane x).subtype ?_⟩
      convert hkl using 1
      ext t
      fin_cases t <;> rfl)
  rwa [hcard] at hbound

end Problem355.EqualCoordinatePacking

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.ZeroEqualMatrices`. -/

namespace OAI


noncomputable section

namespace Problem355.ZeroEqualAdditional

open IntegralPlaneLattice

theorem weighted_matrix_shell_bound
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℤ) (hE : IsUnit (E : ZMod q)) (hL : ∀ v, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (hz : ∀ x ∈ S, dotProduct x (z x) = 1)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (A : (Fin 3 → ℤ) → Finset (Fin 3 → Fin 3 → ℤ))
    (weight : (Fin 3 → Fin 3 → ℤ) → ℝ)
    (R X I h W : ℝ) (hR : 1 ≤ R) (hX : 0 ≤ X) (hI : 0 < I) (hW : 0 ≤ W)
    (g : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcovol : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x)
    (hrow : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, a k ∈ integerPlaneIn x L)
    (hcoord : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, (a k i : ZMod q) = (a k j : ZMod q))
    (hnorm : ∀ x ∈ S, ∀ a ∈ A x, ∀ k, ‖castVec (a k)‖ ≤ X)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (a k), castVec (a l)])
    (hweight : ∀ x ∈ S, ∀ a ∈ A x, weight a ≤ W) :
    ∑ x ∈ S, ∑ a ∈ A x, weight a ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / ((q : ℝ) ^ 3 * I ^ 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  apply sum_shell_bound S R X I h q W hR hI hq hW g
    (fun x => ∑ a ∈ A x, weight a) hshell hg hpairing
  intro x hx
  have hc := EqualCoordinatePacking.matrices_card_le q x (z x) (hz x hx)
    L E hE hL i j hij (hspan x hx) (A x) X hX
    (hrow x hx) (hcoord x hx) (hnorm x hx) (hpair x hx)
  rw [hcovol x hx] at hc
  calc
    ∑ a ∈ A x, weight a ≤ ∑ _a ∈ A x, W := Finset.sum_le_sum (hweight x hx)
    _ = W * ((A x).card : ℝ) := by simp [mul_comm]
    _ ≤ W * (9 * Real.pi * X ^ 2 /
        ((q : ℝ) * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW

/-- Thin-shell variant of `sum_shell_bound`: if the shell normals lie in few
residue classes mod `q` (cardinality `≤ C₀ * R^3 / q`), the total improves by
the corresponding factor.  Here the bound is stated with an abstract constant
`c₀` absorbing the class count. -/
theorem sum_shell_bound_thin (S : Finset (Fin 3 → ℤ)) (R X I h q W c₀ : ℝ)
    (hR : 1 ≤ R) (hI : 0 < I) (hq : 0 < q) (hW : 0 ≤ W) (hc₀ : 0 ≤ c₀)
    (g F : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcard : (S.card : ℝ) ≤ c₀ * R ^ 3 / q)
    (hF : ∀ x ∈ S, F x ≤
      W * (9 * Real.pi * X ^ 2 /
        (q * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3) :
    ∑ x ∈ S, F x ≤
      c₀ * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / ((q ^ 2) * (q ^ 2) * I ^ 2) := by
  have hRp : 0 < R := by linarith
  let C := W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 /
    (q ^ 3 * I ^ 2 * R ^ 3)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound (x : Fin 3 → ℤ) (hx : x ∈ S) : F x ≤ C := by
    have hr : 0 < ‖LatticeBox.realVector x‖ := hRp.trans_le (hshell x hx).1
    refine (hF x hx).trans ((fiber_bound hI hq hr (hg x hx) hW (hpairing x hx)).trans ?_)
    dsimp [C]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
    exact (hshell x hx).1
  calc
    ∑ x ∈ S, F x ≤ ∑ _x ∈ S, C := Finset.sum_le_sum hbound
    _ = (S.card : ℝ) * C := by simp
    _ ≤ (c₀ * R ^ 3 / q) * C := mul_le_mul_of_nonneg_right hcard hC
    _ = c₀ * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / ((q ^ 2) * (q ^ 2) * I ^ 2) := by
      dsimp [C]
      field_simp

/-- All-equal weighted shell bound along thin (zero-sum residue) normals: the
fibre bound uses the plain equal-coordinate relIndex `q`, but the normals lie
in `q ^ 2` residue classes, giving the extra saving. -/
theorem weighted_matrix_shell_bound_allEqual_thin
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℤ) (hE : IsUnit (E : ZMod q)) (hL : ∀ v, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (hz : ∀ x ∈ S, dotProduct x (z x) = 1)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun t => (x t : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (A : (Fin 3 → ℤ) → Finset (Fin 3 → Fin 3 → ℤ))
    (weight : (Fin 3 → Fin 3 → ℤ) → ℝ)
    (R X I h W c₀ : ℝ) (hR : 1 ≤ R) (hX : 0 ≤ X) (hI : 0 < I) (hW : 0 ≤ W)
    (hc₀ : 0 ≤ c₀)
    (g : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcard : (S.card : ℝ) ≤ c₀ * R ^ 3 / q)
    (hcovol : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x)
    (hrow : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, a t ∈ integerPlaneIn x L)
    (hcoord : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, (a t i : ZMod q) = (a t j : ZMod q))
    (hnorm : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, ‖castVec (a t)‖ ≤ X)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ t l : Fin 3,
      LinearIndependent ℝ ![castVec (a t), castVec (a l)])
    (hweight : ∀ x ∈ S, ∀ a ∈ A x, weight a ≤ W) :
    ∑ x ∈ S, ∑ a ∈ A x, weight a ≤
      c₀ * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / ((q ^ 2) * (q ^ 2) * I ^ 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  apply sum_shell_bound_thin S R X I h q W c₀ hR hI hq hW hc₀ g
    (fun x => ∑ a ∈ A x, weight a) hshell hg hpairing hcard
  intro x hx
  have hc := EqualCoordinatePacking.matrices_card_le q x (z x) (hz x hx)
    L E hE hL i j hij (hspan x hx) (A x) X hX
    (hrow x hx) (hcoord x hx) (hnorm x hx) (hpair x hx)
  rw [hcovol x hx] at hc
  calc
    ∑ a ∈ A x, weight a ≤ ∑ _a ∈ A x, W := Finset.sum_le_sum (hweight x hx)
    _ = W * ((A x).card : ℝ) := by simp [mul_comm]
    _ ≤ W * (9 * Real.pi * X ^ 2 /
        ((q : ℝ) * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW

theorem weighted_matrix_shell_bound_allEqual
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℤ) (hE : IsUnit (E : ZMod q)) (hL : ∀ v, E • v ∈ L)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (S : Finset (Fin 3 → ℤ)) (z : (Fin 3 → ℤ) → (Fin 3 → ℤ))
    (hz : ∀ x ∈ S, dotProduct x (z x) = 1)
    (hspan₁ : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun t => (x t : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (hspan₂ : ∀ x ∈ S, ∀ lam : ZMod q, ¬ ∃ a : ZMod q,
      PlaneFunctional.coordinateDifference i k -
        lam • PlaneFunctional.coordinateDifference i j =
          a • (fun t => (x t : ZMod q)))
    (A : (Fin 3 → ℤ) → Finset (Fin 3 → Fin 3 → ℤ))
    (weight : (Fin 3 → Fin 3 → ℤ) → ℝ)
    (R X I h W : ℝ) (hR : 1 ≤ R) (hX : 0 ≤ X) (hI : 0 < I) (hW : 0 ≤ W)
    (g : (Fin 3 → ℤ) → ℝ)
    (hshell : ∀ x ∈ S, R ≤ ‖LatticeBox.realVector x‖ ∧
      ‖LatticeBox.realVector x‖ ≤ 2 * R)
    (hg : ∀ x ∈ S, 0 < g x)
    (hpairing : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2)
    (hcovol : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x)
    (hrow : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, a t ∈ integerPlaneIn x L)
    (hcoord₁ : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, (a t i : ZMod q) = (a t j : ZMod q))
    (hcoord₂ : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, (a t i : ZMod q) = (a t k : ZMod q))
    (hnorm : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, ‖castVec (a t)‖ ≤ X)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ t l : Fin 3,
      LinearIndependent ℝ ![castVec (a t), castVec (a l)])
    (hweight : ∀ x ∈ S, ∀ a ∈ A x, weight a ≤ W) :
    ∑ x ∈ S, ∑ a ∈ A x, weight a ≤
      125 * W * (9 * Real.pi) ^ 3 * X ^ 6 * h ^ 2 / (((q : ℝ) ^ 2) ^ 3 * I ^ 2) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  apply sum_shell_bound S R X I h ((q : ℝ) ^ 2) W hR hI (by positivity) hW g
    (fun x => ∑ a ∈ A x, weight a) hshell hg hpairing
  intro x hx
  have hc := EqualCoordinatePacking.matrices_card_le_allEqual q x (z x) (hz x hx)
    L E hE hL i j k hij hik (hspan₁ x hx) (hspan₂ x hx) (A x) X hX
    (hrow x hx) (hcoord₁ x hx) (hcoord₂ x hx) (hnorm x hx) (hpair x hx)
  rw [hcovol x hx] at hc
  calc
    ∑ a ∈ A x, weight a ≤ ∑ _a ∈ A x, W := Finset.sum_le_sum (hweight x hx)
    _ = W * ((A x).card : ℝ) := by simp [mul_comm]
    _ ≤ W * (9 * Real.pi * X ^ 2 /
        (((q : ℝ) ^ 2) * (I * ‖LatticeBox.realVector x‖ / g x))) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW

end Problem355.ZeroEqualAdditional

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.AffineShellCount`. -/

namespace OAI


namespace Problem355.ZeroShell

open scoped BigOperators

theorem affine_shell_sum_le {α : Type*} (S : Finset α)
    (f g len J : α → ℝ) (R I A C : ℝ)
    (hR : 0 < R) (hI : 0 < I) (hA : 0 ≤ A)
    (hg : ∀ x ∈ S, 0 < g x) (hlen : ∀ x ∈ S, R ≤ len x)
    (hJ : ∀ x ∈ S, J x = I * len x / g x)
    (hf : ∀ x ∈ S, f x ≤ A / (J x) ^ 3)
    (hmoment : ∑ x ∈ S, (g x) ^ 3 ≤ C * R ^ 3 * I) :
    ∑ x ∈ S, f x ≤ A * C / I ^ 2 := by
  have hpoint : ∀ x ∈ S, f x ≤ (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 := by
    intro x hx
    have hgx := hg x hx
    have hlx : 0 < len x := lt_of_lt_of_le hR (hlen x hx)
    have hlen3 : R ^ 3 ≤ (len x) ^ 3 := pow_le_pow_left₀ hR.le (hlen x hx) 3
    have hden : I ^ 3 * R ^ 3 ≤ I ^ 3 * (len x) ^ 3 :=
      mul_le_mul_of_nonneg_left hlen3 (pow_nonneg hI.le 3)
    calc
      f x ≤ A / (J x) ^ 3 := hf x hx
      _ = (A * (g x) ^ 3) / (I ^ 3 * (len x) ^ 3) := by
        rw [hJ x hx]
        field_simp
      _ ≤ (A * (g x) ^ 3) / (I ^ 3 * R ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _ = (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 := by ring
  calc
    (∑ x ∈ S, f x) ≤ ∑ x ∈ S, (A / (I ^ 3 * R ^ 3)) * (g x) ^ 3 :=
      Finset.sum_le_sum hpoint
    _ = (A / (I ^ 3 * R ^ 3)) * ∑ x ∈ S, (g x) ^ 3 := by rw [Finset.mul_sum]
    _ ≤ (A / (I ^ 3 * R ^ 3)) * (C * R ^ 3 * I) :=
      mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = A * C / I ^ 2 := by
      field_simp

theorem uniform_shell_sum_le {α : Type*} (S : Finset α)
    (f g len J : α → ℝ) (R I A C H : ℝ)
    (hR : 0 < R) (hI : 0 < I) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hg : ∀ x ∈ S, 0 < g x) (hlen : ∀ x ∈ S, R ≤ len x)
    (hJ : ∀ x ∈ S, J x = I * len x / g x)
    (hf : ∀ x ∈ S, f x ≤ A / (J x) ^ 3)
    (hdivisor : ∀ x ∈ S, (g x) ^ 3 ≤ H * I)
    (hcard : (S.card : ℝ) ≤ C * R ^ 3) :
    ∑ x ∈ S, f x ≤ A * (C * H) / I ^ 2 := by
  apply affine_shell_sum_le S f g len J R I A (C * H) hR hI hA hg hlen hJ hf
  calc
    (∑ x ∈ S, (g x) ^ 3) ≤ ∑ _x ∈ S, H * I := Finset.sum_le_sum hdivisor
    _ = (S.card : ℝ) * (H * I) := by simp [nsmul_eq_mul]
    _ ≤ (C * R ^ 3) * (H * I) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hH hI.le)
    _ = C * H * R ^ 3 * I := by ring

end Problem355.ZeroShell

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.ZeroAffineShell`. -/

namespace OAI


namespace Problem355.ZeroAffineShell

open scoped BigOperators Matrix
open PairingDivisor PrimitiveNormal

private lemma row_cubic_constant (W N J : ℝ) :
    W * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 =
      (W * (144 * Real.pi) ^ 3 * N ^ 6) / J ^ 3 := by
  ring

theorem weighted_spanning_triples_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (T : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ a ∈ T, W a ≤ W₀)
    (hshort : ∀ a ∈ T, ∀ i, ‖(a i : E)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ T, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)]) :
    (∑ a ∈ T, W a) ≤ (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) /
      ZLattice.covolume L ^ 3 := by
  have hc := LatticePacking.plane_spanning_triples_card_le hdim L T (4 * N)
    (by positivity) hshort hpair
  generalize hJ : ZLattice.covolume L MeasureTheory.volume = J at hc ⊢
  calc
    (∑ a ∈ T, W a) ≤ ∑ _a ∈ T, W₀ := Finset.sum_le_sum hW
    _ = W₀ * (T.card : ℝ) := by simp [mul_comm]
    _ ≤ W₀ * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 :=
      mul_le_mul_of_nonneg_left hc hW₀
    _ = _ := row_cubic_constant W₀ N (J)

theorem weighted_lattice_fibre_le
    (x z : Fin 3 → ℤ) (hz : dotProduct x z = 1)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (T : Finset (Fin 3 → IntegralPlaneLattice.latticeIn x L))
    (W : (Fin 3 → IntegralPlaneLattice.latticeIn x L) → ℝ)
    (N W₀ : ℝ) (hN : 0 ≤ N) (hW₀ : 0 ≤ W₀)
    (hW : ∀ a ∈ T, W a ≤ W₀)
    (hshort : ∀ a ∈ T, ∀ i,
      ‖(a i : IntegralPlaneLattice.plane x)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ T, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : IntegralPlaneLattice.plane x),
        (a j : IntegralPlaneLattice.plane x)]) :
    (∑ a ∈ T, W a) ≤ (W₀ * (144 * Real.pi) ^ 3 * N ^ 6) /
      ZLattice.covolume (IntegralPlaneLattice.latticeIn x L) ^ 3 := by
  let := IntegralPlaneLattice.latticeIn_isZLattice x z hz L
    (E : ℤ) (by exact_mod_cast Nat.ne_of_gt hE)
    (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
  exact weighted_spanning_triples_le (IntegralPlaneLattice.plane_finrank x z hz)
    (IntegralPlaneLattice.latticeIn x L) T W N W₀ hN hW₀ hW hshort hpair

theorem canonical_pairing_covolume
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L) :
    ZLattice.covolume (IntegralPlaneLattice.latticeIn x L) =
      (L.toAddSubgroup.index : ℝ) * ‖toEuclidean x‖ /
        (pairingDivisor L.toAddSubgroup x : ℝ) := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  have hg := (pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz E hE hcontain).1
  obtain ⟨u, hu, hval⟩ := exists_pairing_eq_divisor L.toAddSubgroup x
  have hc := IntegralPlaneLattice.latticeIn_covolume x z hz L (E : ℤ)
    (by exact_mod_cast Nat.ne_of_gt hE)
    (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    (pairingDivisor L.toAddSubgroup x : ℤ) (by exact_mod_cast hg)
    (fun v => pairingDivisor_dvd_pairing L.toAddSubgroup x v v.property)
    ⟨u, hu⟩ hval
  simpa only [Int.cast_natCast, IntegralPlaneLattice.castVec,
    PrimitiveNormal.toEuclidean] using hc

end Problem355.ZeroAffineShell

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.PlaneRowTransport`. -/

namespace OAI


noncomputable section

namespace Problem355.PlaneRowTransport

open Matrix IntegralPlaneLattice

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

abbrev PlaneMatrices (x : Fin 3 → ℤ) := {A : IntMatrix // A *ᵥ x = 0}

def rows (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3) : lattice x :=
  ⟨⟨castVec (A.val i), by
    change realDot x (castVec (A.val i)) = 0
    rw [realDot_castVec]
    have hi : A.val i ⬝ᵥ x = 0 := congrFun A.property i
    rw [dotProduct_comm] at hi
    exact_mod_cast hi⟩, castVec_mem _⟩

@[simp] theorem rows_coordinate (x : Fin 3 → ℤ) (A : PlaneMatrices x)
    (i j : Fin 3) : (((rows x A i : lattice x) : plane x) : Ambient) j =
      (A.val i j : ℝ) := rfl

theorem rows_injective (x : Fin 3 → ℤ) : Function.Injective (rows x) := by
  intro A B h
  apply Subtype.ext
  ext i j
  have hc := congrArg (fun f : Fin 3 → lattice x =>
    (((f i : lattice x) : plane x) : Ambient) j) h
  change (A.val i j : ℝ) = (B.val i j : ℝ) at hc
  exact_mod_cast hc

theorem linearIndependent_of_minor_ne_zero (u v : Ambient) (s t : Fin 3)
    (hminor : u s * v t - u t * v s ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  rw [linearIndependent_fin2]
  constructor
  · intro hv
    have hv' : v = 0 := hv
    apply hminor
    simp [hv']
  · intro a ha
    have ha' : a • v = u := ha
    have hs := congrArg (fun w : Ambient => w s) ha'
    have ht := congrArg (fun w : Ambient => w t) ha'
    change a * v s = u s at hs
    change a * v t = u t at ht
    apply hminor
    rw [← hs, ← ht]
    ring

theorem rows_pair_linearIndependent_of_minor
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i j s t : Fin 3)
    (hminor : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    LinearIndependent ℝ ![(rows x A i : plane x), (rows x A j : plane x)] := by
  have hm : castVec (A.val i) s * castVec (A.val j) t -
      castVec (A.val i) t * castVec (A.val j) s ≠ 0 := by
    simp only [castVec_apply]
    exact_mod_cast hminor
  apply LinearIndependent.of_comp (plane x).subtype
  convert linearIndependent_of_minor_ne_zero (castVec (A.val i))
    (castVec (A.val j)) s t hm using 1
  ext a
  fin_cases a <;> rfl

theorem rows_span_eq_top_of_minor
    (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (A : PlaneMatrices x) (i j s t : Fin 3)
    (hminor : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    Submodule.span ℝ (Set.range (fun a => (rows x A a : plane x))) = ⊤ := by
  have hlin := rows_pair_linearIndependent_of_minor x A i j s t hminor
  have hspan := hlin.span_eq_top_of_card_eq_finrank
    (by simpa using (plane_finrank x z hz).symm)
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  rintro v ⟨a, rfl⟩
  fin_cases a
  · exact ⟨i, rfl⟩
  · exact ⟨j, rfl⟩

@[simp] theorem norm_rows (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3) :
    ‖rows x A i‖ = ‖castVec (A.val i)‖ := rfl

theorem norm_rows_le_of_coordinate_bounds
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3)
    {R : ℝ} (hR : 0 ≤ R) (hA : ∀ j, |(A.val i j : ℝ)| ≤ R) :
    ‖rows x A i‖ ≤ Real.sqrt 3 * R := by
  rw [norm_rows]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ j, ‖(castVec (A.val i)).ofLp j‖ ^ 2 ≤ ∑ _j : Fin 3, R ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      apply (sq_le_sq₀ (norm_nonneg _) hR).mpr
      simpa only [Real.norm_eq_abs, castVec, WithLp.ofLp_toLp] using hA j
    _ = 3 * R ^ 2 := by simp

theorem card_rows_image (x : Fin 3 → ℤ) (S : Finset (PlaneMatrices x)) :
    (S.image (rows x)).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (rows_injective x)

def projectedColumn (A : IntMatrix) (j : Fin 3) : ℝ × ℝ :=
  ((A 0 j : ℝ) / (A 2 j : ℝ), (A 1 j : ℝ) / (A 2 j : ℝ))

theorem exists_minor_of_projected_columns_ne
    (A : IntMatrix) (s t : Fin 3)
    (hs : A 2 s ≠ 0) (ht : A 2 t ≠ 0)
    (hne : projectedColumn A s ≠ projectedColumn A t) :
    ∃ i : Fin 3, i ≠ 2 ∧ A i s * A 2 t - A i t * A 2 s ≠ 0 := by
  by_contra h
  push Not at h
  have h₀ := sub_eq_zero.mp (h 0 (by decide))
  have h₁ := sub_eq_zero.mp (h 1 (by decide))
  have hsR : (A 2 s : ℝ) ≠ 0 := by exact_mod_cast hs
  have htR : (A 2 t : ℝ) ≠ 0 := by exact_mod_cast ht
  apply hne
  apply Prod.ext
  · apply (div_eq_div_iff hsR htR).mpr
    exact_mod_cast h₀
  · apply (div_eq_div_iff hsR htR).mpr
    exact_mod_cast h₁

theorem rows_span_eq_top_of_projected_columns_ne
    (x z : Fin 3 → ℤ) (hz : x ⬝ᵥ z = 1)
    (A : PlaneMatrices x) (s t : Fin 3)
    (hs : A.val 2 s ≠ 0) (ht : A.val 2 t ≠ 0)
    (hne : projectedColumn A.val s ≠ projectedColumn A.val t) :
    Submodule.span ℝ (Set.range (fun a => (rows x A a : plane x))) = ⊤ := by
  obtain ⟨i, _, hi⟩ := exists_minor_of_projected_columns_ne A.val s t hs ht hne
  exact rows_span_eq_top_of_minor x z hz A i 2 s t hi

theorem norm_rows_le_four_mul
    (x : Fin 3 → ℤ) (A : PlaneMatrices x) (i : Fin 3)
    {N : ℝ} (hN : 0 ≤ N) (hA : ∀ j, |(A.val i j : ℝ)| ≤ 2 * N) :
    ‖rows x A i‖ ≤ 4 * N := by
  have hrow := norm_rows_le_of_coordinate_bounds x A i (by positivity) hA
  have hsqrt : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have hm := mul_le_mul_of_nonneg_right hsqrt (show 0 ≤ 2 * N by positivity)
  exact hrow.trans (by nlinarith)

abbrev MatricesIn (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x)) :=
  {A : PlaneMatrices x // ∀ i, (rows x A i : plane x) ∈ Γ}

def rowsIn (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (A : MatricesIn x Γ) (i : Fin 3) : Γ :=
  ⟨(rows x A.val i : plane x), A.property i⟩

@[simp] theorem rowsIn_coe (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (A : MatricesIn x Γ) (i : Fin 3) :
    (rowsIn x Γ A i : plane x) = (rows x A.val i : plane x) := rfl

theorem rowsIn_injective (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x)) :
    Function.Injective (rowsIn x Γ) := by
  intro A B h
  apply Subtype.ext
  apply rows_injective x
  funext i
  apply Subtype.ext
  exact congrArg (fun f : Fin 3 → Γ => (f i : plane x)) h

theorem card_rowsIn_image (x : Fin 3 → ℤ) (Γ : Submodule ℤ (plane x))
    (S : Finset (MatricesIn x Γ)) :
    (S.image (rowsIn x Γ)).card = S.card := by
  classical
  exact Finset.card_image_of_injective S (rowsIn_injective x Γ)

end Problem355.PlaneRowTransport

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.RowLatticeMatrices`. -/

namespace OAI


noncomputable section

namespace Problem355.RowLatticeMatrices

open Matrix IntegralPlaneLattice

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

abbrev RowMatrices (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :=
  {A : IntMatrix // A *ᵥ x = 0 ∧ ∀ i, A i ∈ L}

def rowsEquiv (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ)) :
    RowMatrices x L ≃ (Fin 3 → latticeIn x L) where
  toFun A i := kernelEquivIn x L ⟨A.val i, A.property.2 i, by
    change x ⬝ᵥ A.val i = 0
    rw [dotProduct_comm]
    exact congrFun A.property.1 i⟩
  invFun u := ⟨fun i => ((kernelEquivIn x L).symm (u i)).val, by
    constructor
    · funext i
      change (((kernelEquivIn x L).symm (u i)).val) ⬝ᵥ x = 0
      rw [dotProduct_comm]
      exact ((kernelEquivIn x L).symm (u i)).property.2
    · intro i
      exact ((kernelEquivIn x L).symm (u i)).property.1⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((kernelEquivIn x L).symm_apply_apply
      ⟨A.val i, A.property.2 i, by
        change x ⬝ᵥ A.val i = 0
        rw [dotProduct_comm]
        exact congrFun A.property.1 i⟩)
  right_inv u := by
    funext i
    exact (kernelEquivIn x L).apply_symm_apply (u i)

@[simp] theorem rowsEquiv_coordinate (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i j : Fin 3) :
    (((rowsEquiv x L A i : plane x) : Ambient) j) = (A.val i j : ℝ) := rfl

@[simp] theorem rowsEquiv_norm (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i : Fin 3) :
    ‖rowsEquiv x L A i‖ = ‖castVec (A.val i)‖ := rfl

theorem rowsEquiv_independent_of_minor (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i j s t : Fin 3)
    (hm : A.val i s * A.val j t - A.val i t * A.val j s ≠ 0) :
    LinearIndependent ℝ ![(rowsEquiv x L A i : plane x),
      (rowsEquiv x L A j : plane x)] := by
  exact PlaneRowTransport.rows_pair_linearIndependent_of_minor x
    ⟨A.val, A.property.1⟩ i j s t hm

theorem rowsEquiv_independent_of_projections (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (s t : Fin 3)
    (hs : A.val 2 s ≠ 0) (ht : A.val 2 t ≠ 0)
    (hne : PlaneRowTransport.projectedColumn A.val s ≠
      PlaneRowTransport.projectedColumn A.val t) :
    ∃ i j : Fin 3, LinearIndependent ℝ ![(rowsEquiv x L A i : plane x),
      (rowsEquiv x L A j : plane x)] := by
  obtain ⟨i, _, hi⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
    A.val s t hs ht hne
  exact ⟨i, 2, rowsEquiv_independent_of_minor x L A i 2 s t hi⟩

theorem rowsEquiv_norm_le_four_mul (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (A : RowMatrices x L) (i : Fin 3)
    {N : ℝ} (hN : 0 ≤ N) (hA : ∀ j, |(A.val i j : ℝ)| ≤ 2 * N) :
    ‖rowsEquiv x L A i‖ ≤ 4 * N := by
  exact PlaneRowTransport.norm_rows_le_four_mul x ⟨A.val, A.property.1⟩ i hN hA

def rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L) :
    Finset (Fin 3 → latticeIn x L) := by
  classical
  exact S.attach.image (fun A => rowsEquiv x L ⟨A.val, hS A.val A.property⟩)

@[simp] theorem mem_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (u : Fin 3 → latticeIn x L) :
    u ∈ rowFamily x L S hS ↔ ((rowsEquiv x L).symm u).val ∈ S := by
  classical
  constructor
  · intro hu
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hu
    simp
  · intro hu
    apply Finset.mem_image.mpr
    refine ⟨⟨((rowsEquiv x L).symm u).val, hu⟩, Finset.mem_attach _ _, ?_⟩
    change rowsEquiv x L ((rowsEquiv x L).symm u) = u
    exact (rowsEquiv x L).apply_symm_apply u

theorem card_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L) :
    (rowFamily x L S hS).card = S.card := by
  classical
  rw [rowFamily, Finset.card_image_of_injective]
  · exact Finset.card_attach
  · intro A B h
    apply Subtype.ext
    exact congrArg (fun M : RowMatrices x L => M.val) ((rowsEquiv x L).injective h)

theorem sum_rowFamily (x : Fin 3 → ℤ) (L : Submodule ℤ (Fin 3 → ℤ))
    (S : Finset IntMatrix) (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (W : IntMatrix → ℝ) :
    ∑ u ∈ rowFamily x L S hS, W ((rowsEquiv x L).symm u).val =
      ∑ A ∈ S, W A := by
  classical
  rw [rowFamily, Finset.sum_image]
  · simp only [Equiv.symm_apply_apply]
    exact Finset.sum_attach S W
  · intro A hA B hB h
    apply Subtype.ext
    exact congrArg (fun M : RowMatrices x L => M.val) ((rowsEquiv x L).injective h)

theorem rowFamily_norm_le_four_mul (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (S : Finset IntMatrix)
    (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    {N : ℝ} (hN : 0 ≤ N)
    (hbound : ∀ A ∈ S, ∀ i j, |(A i j : ℝ)| ≤ 2 * N) :
    ∀ u ∈ rowFamily x L S hS, ∀ i, ‖(u i : plane x)‖ ≤ 4 * N := by
  intro u hu i
  have hm := (mem_rowFamily x L S hS u).mp hu
  have h := rowsEquiv_norm_le_four_mul x L ((rowsEquiv x L).symm u) i hN
    (hbound _ hm i)
  change ‖u i‖ ≤ 4 * N
  simpa only [Equiv.apply_symm_apply] using h

theorem rowFamily_independent_of_projections (x : Fin 3 → ℤ)
    (L : Submodule ℤ (Fin 3 → ℤ)) (S : Finset IntMatrix)
    (hS : ∀ A ∈ S, A *ᵥ x = 0 ∧ ∀ i, A i ∈ L)
    (hproj : ∀ A ∈ S, ∃ s t : Fin 3, A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t) :
    ∀ u ∈ rowFamily x L S hS, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(u i : plane x), (u j : plane x)] := by
  intro u hu
  have hm := (mem_rowFamily x L S hS u).mp hu
  obtain ⟨s, t, hs, ht, hne⟩ := hproj _ hm
  have h := rowsEquiv_independent_of_projections x L ((rowsEquiv x L).symm u)
    s t hs ht hne
  simpa only [Equiv.apply_symm_apply] using h

end Problem355.RowLatticeMatrices

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.RowLatticeEqualShell`. -/

namespace OAI


noncomputable section

namespace Problem355.RowLatticeEqualShell

open Matrix IntegralPlaneLattice PrimitiveNormal PairingDivisor
open scoped BigOperators

theorem weighted_matrix_shell_bound
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℕ) (hE : 0 < E) (hEq : IsUnit (E : ZMod q))
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun k => (x k : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (F : (Fin 3 → ℤ) → Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hF : ∀ x ∈ S, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ k, A k ∈ L)
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (R N I h W₀ : ℝ) (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hI : 0 < I) (hW₀ : 0 ≤ W₀)
    (hindex : (L.toAddSubgroup.index : ℝ) = I)
    (hEbound : (E : ℝ) ^ 3 ≤ I * h ^ 2)
    (hshell : ∀ x ∈ S, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, (A k i : ZMod q) = (A k j : ZMod q))
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ k l, |(A k l : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W A ≤ W₀) :
    (∑ x ∈ S, ∑ A ∈ F x, W A) ≤
      125 * (144 * Real.pi) ^ 3 * W₀ * N ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 3 * I ^ 2) := by
  classical
  let z : (Fin 3 → ℤ) → Fin 3 → ℤ := fun x =>
    if hx : IsPrimitive x then
      Classical.choose ((isPrimitive_iff_exists_dot_eq_one x).mp hx)
    else 0
  have hz : ∀ x ∈ S, dotProduct x (z x) = 1 := by
    intro x hx
    dsimp [z]
    rw [dif_pos (hprimitive x hx)]
    exact Classical.choose_spec ((isPrimitive_iff_exists_dot_eq_one x).mp
      (hprimitive x hx))
  let g : (Fin 3 → ℤ) → ℝ := fun x => (pairingDivisor L.toAddSubgroup x : ℝ)
  have hgdata (x : Fin 3 → ℤ) (hx : x ∈ S) :
      0 < pairingDivisor L.toAddSubgroup x ∧ pairingDivisor L.toAddSubgroup x ∣ E :=
    pairingDivisor_pos_and_dvd L.toAddSubgroup x (z x) (hz x hx) E hE hcontain
  have hg : ∀ x ∈ S, 0 < g x := by
    intro x hx
    dsimp [g]
    exact_mod_cast (hgdata x hx).1
  have hg3 : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2 := by
    intro x hx
    have hle : g x ≤ (E : ℝ) := by
      dsimp [g]
      exact_mod_cast Nat.le_of_dvd hE (hgdata x hx).2
    exact (pow_le_pow_left₀ (hg x hx).le hle 3).trans hEbound
  have hcov : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x := by
    intro x hx
    have hc := ZeroAffineShell.canonical_pairing_covolume x (hprimitive x hx)
      L E hE hcontain
    rw [hindex] at hc
    exact hc
  have hrow : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, A k ∈ integerPlaneIn x L := by
    intro x hx A hA k
    refine ⟨(hF x hx A hA).2 k, ?_⟩
    change x ⬝ᵥ A k = 0
    rw [dotProduct_comm]
    exact congrFun (hF x hx A hA).1 k
  have hnorm : ∀ x ∈ S, ∀ A ∈ F x, ∀ k, ‖castVec (A k)‖ ≤ 4 * N := by
    intro x hx A hA k
    exact PlaneRowTransport.norm_rows_le_four_mul x
      ⟨A, (hF x hx A hA).1⟩ k hN (hcoord x hx A hA k)
  have hpair : ∀ x ∈ S, ∀ A ∈ F x, ∃ k l : Fin 3,
      LinearIndependent ℝ ![castVec (A k), castVec (A l)] := by
    intro x hx A hA
    obtain ⟨s, t, hs, ht, hne⟩ := hproj x hx A hA
    obtain ⟨k, _, hk⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
      A s t hs ht hne
    refine ⟨k, 2, PlaneRowTransport.linearIndependent_of_minor_ne_zero
      (castVec (A k)) (castVec (A 2)) s t ?_⟩
    simp only [castVec_apply]
    exact_mod_cast hk
  have hb := ZeroEqualAdditional.weighted_matrix_shell_bound q L (E : ℤ)
    (by simpa using hEq) (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    i j hij S z hz hspan F W R (4 * N) I h W₀ hR (by positivity) hI hW₀
    g hshell hg hg3 hcov hrow hequal hnorm hpair hW
  calc
    _ ≤ 125 * W₀ * (9 * Real.pi) ^ 3 * (4 * N) ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 3 * I ^ 2) := hb
    _ = _ := by ring


/-- Row-lattice wrapper for the all-equal (double equal-coordinate) shell bound
with relIndex `q ^ 2`. -/
theorem weighted_matrix_shell_bound_allEqual
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℕ) (hE : 0 < E) (hEq : IsUnit (E : ZMod q))
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k)
    (S : Finset (Fin 3 → ℤ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hspan₁ : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun t => (x t : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (hspan₂ : ∀ x ∈ S, ∀ lam : ZMod q, ¬ ∃ a : ZMod q,
      PlaneFunctional.coordinateDifference i k -
        lam • PlaneFunctional.coordinateDifference i j =
          a • (fun t => (x t : ZMod q)))
    (F : (Fin 3 → ℤ) → Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hF : ∀ x ∈ S, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ t, A t ∈ L)
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (R N I h W₀ : ℝ) (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hI : 0 < I) (hW₀ : 0 ≤ W₀)
    (hindex : (L.toAddSubgroup.index : ℝ) = I)
    (hEbound : (E : ℝ) ^ 3 ≤ I * h ^ 2)
    (hshell : ∀ x ∈ S, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal₁ : ∀ x ∈ S, ∀ A ∈ F x, ∀ t, (A t i : ZMod q) = (A t j : ZMod q))
    (hequal₂ : ∀ x ∈ S, ∀ A ∈ F x, ∀ t, (A t i : ZMod q) = (A t k : ZMod q))
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ t l, |(A t l : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W A ≤ W₀) :
    (∑ x ∈ S, ∑ A ∈ F x, W A) ≤
      125 * (144 * Real.pi) ^ 3 * W₀ * N ^ 6 * h ^ 2 /
        (((q : ℝ) ^ 2) ^ 3 * I ^ 2) := by
  classical
  let z : (Fin 3 → ℤ) → Fin 3 → ℤ := fun x =>
    if hx : IsPrimitive x then
      Classical.choose ((isPrimitive_iff_exists_dot_eq_one x).mp hx)
    else 0
  have hz : ∀ x ∈ S, dotProduct x (z x) = 1 := by
    intro x hx
    dsimp [z]
    rw [dif_pos (hprimitive x hx)]
    exact Classical.choose_spec ((isPrimitive_iff_exists_dot_eq_one x).mp
      (hprimitive x hx))
  let g : (Fin 3 → ℤ) → ℝ := fun x => (pairingDivisor L.toAddSubgroup x : ℝ)
  have hgdata (x : Fin 3 → ℤ) (hx : x ∈ S) :
      0 < pairingDivisor L.toAddSubgroup x ∧ pairingDivisor L.toAddSubgroup x ∣ E :=
    pairingDivisor_pos_and_dvd L.toAddSubgroup x (z x) (hz x hx) E hE hcontain
  have hg : ∀ x ∈ S, 0 < g x := by
    intro x hx
    dsimp [g]
    exact_mod_cast (hgdata x hx).1
  have hg3 : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2 := by
    intro x hx
    have hle : g x ≤ (E : ℝ) := by
      dsimp [g]
      exact_mod_cast Nat.le_of_dvd hE (hgdata x hx).2
    exact (pow_le_pow_left₀ (hg x hx).le hle 3).trans hEbound
  have hcov : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x := by
    intro x hx
    have hc := ZeroAffineShell.canonical_pairing_covolume x (hprimitive x hx)
      L E hE hcontain
    rw [hindex] at hc
    exact hc
  have hrow : ∀ x ∈ S, ∀ A ∈ F x, ∀ t, A t ∈ integerPlaneIn x L := by
    intro x hx A hA t
    refine ⟨(hF x hx A hA).2 t, ?_⟩
    change x ⬝ᵥ A t = 0
    rw [dotProduct_comm]
    exact congrFun (hF x hx A hA).1 t
  have hnorm : ∀ x ∈ S, ∀ A ∈ F x, ∀ t, ‖castVec (A t)‖ ≤ 4 * N := by
    intro x hx A hA t
    exact PlaneRowTransport.norm_rows_le_four_mul x
      ⟨A, (hF x hx A hA).1⟩ t hN (hcoord x hx A hA t)
  have hpair : ∀ x ∈ S, ∀ A ∈ F x, ∃ t l : Fin 3,
      LinearIndependent ℝ ![castVec (A t), castVec (A l)] := by
    intro x hx A hA
    obtain ⟨s, t, hs, ht, hne⟩ := hproj x hx A hA
    obtain ⟨t', _, hk⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
      A s t hs ht hne
    refine ⟨t', 2, PlaneRowTransport.linearIndependent_of_minor_ne_zero
      (castVec (A t')) (castVec (A 2)) s t ?_⟩
    simp only [castVec_apply]
    exact_mod_cast hk
  have hb := ZeroEqualAdditional.weighted_matrix_shell_bound_allEqual q L (E : ℤ)
    (by simpa using hEq) (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    i j k hij hik S z hz hspan₁ hspan₂ F W R (4 * N) I h W₀ hR (by positivity) hI hW₀
    g hshell hg hg3 hcov hrow hequal₁ hequal₂ hnorm hpair hW
  calc
    _ ≤ 125 * W₀ * (9 * Real.pi) ^ 3 * (4 * N) ^ 6 * h ^ 2 /
        (((q : ℝ) ^ 2) ^ 3 * I ^ 2) := hb
    _ = _ := by ring

/-- Row-lattice wrapper for the all-equal shell bound along thin normals. -/
theorem weighted_matrix_shell_bound_allEqual_thin
    (q : ℕ) [Fact q.Prime] (L : Submodule ℤ (Fin 3 → ℤ))
    (E : ℕ) (hE : 0 < E) (hEq : IsUnit (E : ZMod q))
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (i j : Fin 3) (hij : i ≠ j)
    (S : Finset (Fin 3 → ℤ))
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hspan : ∀ x ∈ S, ¬ ∃ a : ZMod q, (fun t => (x t : ZMod q)) =
      a • PlaneFunctional.coordinateDifference i j)
    (F : (Fin 3 → ℤ) → Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (hF : ∀ x ∈ S, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ t, A t ∈ L)
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ)
    (R N I h W₀ : ℝ) (hR : 1 ≤ R) (hN : 0 ≤ N)
    (hI : 0 < I) (hW₀ : 0 ≤ W₀)
    (hcard : (S.card : ℝ) ≤ 64 * R ^ 3 / q)
    (hindex : (L.toAddSubgroup.index : ℝ) = I)
    (hEbound : (E : ℝ) ^ 3 ≤ I * h ^ 2)
    (hshell : ∀ x ∈ S, R ≤ ‖toEuclidean x‖ ∧ ‖toEuclidean x‖ ≤ 2 * R)
    (hequal : ∀ x ∈ S, ∀ A ∈ F x, ∀ t, (A t i : ZMod q) = (A t j : ZMod q))
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ t l, |(A t l : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W A ≤ W₀) :
    (∑ x ∈ S, ∑ A ∈ F x, W A) ≤
      64 * W₀ * (144 * Real.pi) ^ 3 * N ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 4 * I ^ 2) := by
  classical
  let z : (Fin 3 → ℤ) → Fin 3 → ℤ := fun x =>
    if hx : IsPrimitive x then
      Classical.choose ((isPrimitive_iff_exists_dot_eq_one x).mp hx)
    else 0
  have hz : ∀ x ∈ S, dotProduct x (z x) = 1 := by
    intro x hx
    dsimp [z]
    rw [dif_pos (hprimitive x hx)]
    exact Classical.choose_spec ((isPrimitive_iff_exists_dot_eq_one x).mp
      (hprimitive x hx))
  let g : (Fin 3 → ℤ) → ℝ := fun x => (pairingDivisor L.toAddSubgroup x : ℝ)
  have hgdata (x : Fin 3 → ℤ) (hx : x ∈ S) :
      0 < pairingDivisor L.toAddSubgroup x ∧ pairingDivisor L.toAddSubgroup x ∣ E :=
    pairingDivisor_pos_and_dvd L.toAddSubgroup x (z x) (hz x hx) E hE hcontain
  have hg : ∀ x ∈ S, 0 < g x := by
    intro x hx
    dsimp [g]
    exact_mod_cast (hgdata x hx).1
  have hg3 : ∀ x ∈ S, g x ^ 3 ≤ I * h ^ 2 := by
    intro x hx
    have hle : g x ≤ (E : ℝ) := by
      dsimp [g]
      exact_mod_cast Nat.le_of_dvd hE (hgdata x hx).2
    exact (pow_le_pow_left₀ (hg x hx).le hle 3).trans hEbound
  have hcov : ∀ x ∈ S, ZLattice.covolume (latticeIn x L) =
      I * ‖LatticeBox.realVector x‖ / g x := by
    intro x hx
    have hc := ZeroAffineShell.canonical_pairing_covolume x (hprimitive x hx)
      L E hE hcontain
    rw [hindex] at hc
    exact hc
  have hrow : ∀ x ∈ S, ∀ A ∈ F x, ∀ t, A t ∈ integerPlaneIn x L := by
    intro x hx A hA t
    refine ⟨(hF x hx A hA).2 t, ?_⟩
    change x ⬝ᵥ A t = 0
    rw [dotProduct_comm]
    exact congrFun (hF x hx A hA).1 t
  have hnorm : ∀ x ∈ S, ∀ A ∈ F x, ∀ t, ‖castVec (A t)‖ ≤ 4 * N := by
    intro x hx A hA t
    exact PlaneRowTransport.norm_rows_le_four_mul x
      ⟨A, (hF x hx A hA).1⟩ t hN (hcoord x hx A hA t)
  have hpair : ∀ x ∈ S, ∀ A ∈ F x, ∃ t l : Fin 3,
      LinearIndependent ℝ ![castVec (A t), castVec (A l)] := by
    intro x hx A hA
    obtain ⟨s, t, hs, ht, hne⟩ := hproj x hx A hA
    obtain ⟨t', _, hk⟩ := PlaneRowTransport.exists_minor_of_projected_columns_ne
      A s t hs ht hne
    refine ⟨t', 2, PlaneRowTransport.linearIndependent_of_minor_ne_zero
      (castVec (A t')) (castVec (A 2)) s t ?_⟩
    simp only [castVec_apply]
    exact_mod_cast hk
  have hcard' : (S.card : ℝ) ≤ 64 * R ^ 3 / q := hcard
  have hb := ZeroEqualAdditional.weighted_matrix_shell_bound_allEqual_thin q L (E : ℤ)
    (by simpa using hEq) (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
    i j hij S z hz hspan F W R (4 * N) I h W₀ 64 hR (by positivity) hI hW₀
    (by norm_num) g hshell hg hg3 hcard' hcov hrow hequal hnorm hpair hW
  calc
    _ ≤ 64 * W₀ * (9 * Real.pi) ^ 3 * (4 * N) ^ 6 * h ^ 2 /
        ((q : ℝ) ^ 2 * (q : ℝ) ^ 2 * I ^ 2) := hb
    _ = _ := by ring

end Problem355.RowLatticeEqualShell

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.LatticeResidues`. -/

namespace OAI


namespace Problem355.LatticeResidues

open Finset

theorem eq_of_ediv_eq_of_emod_eq {a b q : ℤ}
    (hdiv : a / q = b / q) (hmod : a % q = b % q) : a = b := by
  calc
    a = a / q * q + a % q := (Int.ediv_mul_add_emod a q).symm
    _ = b / q * q + b % q := by rw [hdiv, hmod]
    _ = b := Int.ediv_mul_add_emod b q

theorem card_residue_interval_le (S : Finset ℤ) (lo hi q r : ℤ)
    (hq : 0 < q)
    (hS : ∀ x ∈ S, lo ≤ x ∧ x ≤ hi ∧ x % q = r) :
    S.card ≤ (hi / q - lo / q + 1).toNat := by
  have hinj : Set.InjOn (fun x : ℤ => x / q) S := by
    intro a ha b hb hab
    exact eq_of_ediv_eq_of_emod_eq hab ((hS a ha).2.2.trans (hS b hb).2.2.symm)
  have hsub : S.image (fun x : ℤ => x / q) ⊆ Icc (lo / q) (hi / q) := by
    intro x hx
    rcases mem_image.mp hx with ⟨a, ha, rfl⟩
    exact mem_Icc.mpr ⟨Int.ediv_le_ediv hq (hS a ha).1,
      Int.ediv_le_ediv hq (hS a ha).2.1⟩
  calc
    S.card = (S.image (fun x : ℤ => x / q)).card := (card_image_of_injOn hinj).symm
    _ ≤ (Icc (lo / q) (hi / q)).card := card_le_card hsub
    _ = (hi / q - lo / q + 1).toNat := by
      rw [Int.card_Icc]
      congr 1
      omega

theorem card_residue_box_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℤ)) (lo hi r : ι → ℤ) (q : ℤ)
    (hq : 0 < q)
    (hS : ∀ x ∈ S, ∀ i, lo i ≤ x i ∧ x i ≤ hi i ∧ x i % q = r i) :
    S.card ≤ ∏ i, (hi i / q - lo i / q + 1).toNat := by
  classical
  let T : ι → Finset ℤ := fun i => (Icc (lo i) (hi i)).filter (fun x => x % q = r i)
  have hsub : S ⊆ Fintype.piFinset T := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(hS x hx i).1, (hS x hx i).2.1⟩,
      (hS x hx i).2.2⟩
  calc
    S.card ≤ (Fintype.piFinset T).card := card_le_card hsub
    _ = ∏ i, (T i).card := Fintype.card_piFinset T
    _ ≤ ∏ i, (hi i / q - lo i / q + 1).toNat := by
      apply Finset.prod_le_prod (fun i _ => Nat.zero_le _)
      intro i _
      apply card_residue_interval_le (T i) (lo i) (hi i) q (r i) hq
      intro x hx
      rcases mem_filter.mp hx with ⟨hbox, hmod⟩
      exact ⟨(mem_Icc.mp hbox).1, (mem_Icc.mp hbox).2, hmod⟩

theorem card_residue_cube_le (d : ℕ) (S : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (r : Fin d → ℤ) (hq : 0 < q)
    (hS : ∀ x ∈ S, ∀ i, lo ≤ x i ∧ x i ≤ hi ∧ x i % q = r i) :
    S.card ≤ (hi / q - lo / q + 1).toNat ^ d := by
  simpa using card_residue_box_le S (fun _ => lo) (fun _ => hi) r q hq hS

theorem card_residue_classes_cube_le (d : ℕ) (S A : Finset (Fin d → ℤ))
    (lo hi q : ℤ) (hq : 0 < q)
    (hbox : ∀ x ∈ S, ∀ i, lo ≤ x i ∧ x i ≤ hi)
    (hres : ∀ x ∈ S, (fun i => x i % q) ∈ A) :
    S.card ≤ A.card * (hi / q - lo / q + 1).toNat ^ d := by
  classical
  calc
    S.card = ∑ r ∈ A, (S.filter (fun x => (fun i => x i % q) = r)).card :=
      card_eq_sum_card_fiberwise hres
    _ ≤ ∑ _r ∈ A, (hi / q - lo / q + 1).toNat ^ d := by
      apply sum_le_sum
      intro r _hr
      apply card_residue_cube_le d _ lo hi q r hq
      intro x hx i
      rcases mem_filter.mp hx with ⟨hxS, hxres⟩
      exact ⟨(hbox x hxS i).1, (hbox x hxS i).2, congrFun hxres i⟩
    _ = A.card * (hi / q - lo / q + 1).toNat ^ d := by simp

theorem symmetric_quotient_bound (R q : ℤ) (_hR : 0 ≤ R) (hq : 0 < q) :
    (R / q - (-R) / q + 1).toNat ≤ (2 * (R / q) + 2).toNat := by
  apply Int.toNat_le_toNat
  rw [Int.neg_ediv]
  have hsign : q.sign = 1 := Int.sign_eq_one_of_pos hq
  rw [hsign]
  split_ifs <;> omega

theorem card_symmetric_residue_classes_le (d : ℕ) (S A : Finset (Fin d → ℤ))
    (R q : ℤ) (hR : 0 ≤ R) (hq : 0 < q)
    (hbox : ∀ x ∈ S, ∀ i, -R ≤ x i ∧ x i ≤ R)
    (hres : ∀ x ∈ S, (fun i => x i % q) ∈ A) :
    S.card ≤ A.card * (2 * (R / q) + 2).toNat ^ d := by
  exact (card_residue_classes_cube_le d S A (-R) R q hq hbox hres).trans
    (Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left (symmetric_quotient_bound R q hR hq) d))

theorem card_symmetric_residue_classes_mul_pow_le (d : ℕ)
    (S A : Finset (Fin d → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hres : ∀ x ∈ S, (fun i => x i % (q : ℤ)) ∈ A) :
    S.card * q ^ d ≤ A.card * (4 * R) ^ d := by
  have hs : S.card ≤ A.card * (2 * (R / q) + 2) ^ d := by
    have h := card_symmetric_residue_classes_le d S A (R : ℤ) (q : ℤ)
      (by positivity) (by exact_mod_cast hq) hbox hres
    rw [← Int.natCast_ediv, ← Nat.cast_ofNat, ← Nat.cast_mul,
      ← Nat.cast_ofNat, ← Nat.cast_add, Int.toNat_natCast] at h
    exact h
  have hscale : (2 * (R / q) + 2) * q ≤ 4 * R := by
    have hfloor : R / q * q ≤ R := Nat.div_mul_le_self R q
    nlinarith
  calc
    S.card * q ^ d ≤ (A.card * (2 * (R / q) + 2) ^ d) * q ^ d :=
      Nat.mul_le_mul_right (q ^ d) hs
    _ = A.card * ((2 * (R / q) + 2) * q) ^ d := by rw [mul_pow]; ring
    _ ≤ A.card * (4 * R) ^ d :=
      Nat.mul_le_mul_left A.card (Nat.pow_le_pow_left hscale d)

theorem card_thin_residue_classes_mul_sq_le
    (S A : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (hA : A.card ≤ q)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hres : ∀ x ∈ S, (fun i => x i % (q : ℤ)) ∈ A) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  have h := card_symmetric_residue_classes_mul_pow_le 3 S A R q hq hqR hbox hres
  have h' : (S.card * q ^ 2) * q ≤ ((4 * R) ^ 3) * q := by
    calc
      (S.card * q ^ 2) * q = S.card * q ^ 3 := by ring
      _ ≤ A.card * (4 * R) ^ 3 := h
      _ ≤ q * (4 * R) ^ 3 := Nat.mul_le_mul_right _ hA
      _ = ((4 * R) ^ 3) * q := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_right h' hq

theorem card_modular_line_mul_sq_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (delta : Fin 3 → ZMod q)
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ (R : ℤ))
    (hline : ∀ x ∈ S, ∃ a : ZMod q, ∀ i, (x i : ZMod q) = a * delta i) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  classical
  let : NeZero q := ⟨Nat.ne_of_gt hq⟩
  let A : Finset (Fin 3 → ℤ) :=
    univ.image (fun a : ZMod q => fun i => ((a * delta i).val : ℤ))
  apply card_thin_residue_classes_mul_sq_le S A R q hq hqR
  · calc
      A.card ≤ (univ : Finset (ZMod q)).card := card_image_le
      _ = q := by simp
  · exact hbox
  · intro x hx
    obtain ⟨a, ha⟩ := hline x hx
    apply mem_image.mpr
    refine ⟨a, mem_univ _, ?_⟩
    funext i
    rw [← ha i, ZMod.val_intCast]

end Problem355.LatticeResidues

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.SpecialNormals`. -/

namespace OAI


namespace Problem355.SpecialNormals

variable {ι : Type*} [DecidableEq ι]

theorem outside_coordinate_zero {R : Type*} [CommRing R]
    (v : ι → R) (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j)
    (hv : v ∈ Submodule.span R {Pi.single i (1 : R) - Pi.single j 1}) :
    v k = 0 := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  have hk := congrFun ha k
  simpa [hki, hkj, Ne.symm hki, Ne.symm hkj] using hk.symm

theorem outside_coordinate_dvd (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    (q : ℤ) ∣ x k := by
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (x k) q).mp
    (outside_coordinate_zero _ i j k hki hkj hx)

theorem modulus_le_outside_natAbs (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j) (hxk : x k ≠ 0)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    q ≤ (x k).natAbs := by
  simpa using Int.natAbs_le_of_dvd_ne_zero
    (outside_coordinate_dvd q x i j k hki hkj hx) hxk

theorem half_modulus_lt_shell (q : ℕ) (x : ι → ℤ)
    (i j k : ι) (hki : k ≠ i) (hkj : k ≠ j) (hxk : x k ≠ 0)
    (hx : (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (R : ℝ) (hR : ((x k).natAbs : ℝ) < 2 * R) :
    (q : ℝ) / 2 < R := by
  have hq : (q : ℝ) ≤ (x k).natAbs := by
    exact_mod_cast modulus_le_outside_natAbs q x i j k hki hkj hxk hx
  linarith

theorem card_difference_line {q : ℕ} [Fact q.Prime]
    {i j : ι} (hij : i ≠ j) :
    Nat.card (Submodule.span (ZMod q)
      {(Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q)}) = q := by
  have hd : (Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q) ≠ 0 := by
    intro hz
    have hi := congrFun hz i
    simp [hij] at hi
  rw [← Nat.card_congr (LinearEquiv.toSpanNonzeroSingleton (ZMod q)
    (ι → ZMod q) _ hd).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem card_le_modulus_mul_fiber_bound [Fintype ι]
    {q : ℕ} [Fact q.Prime] {i j : ι} (hij : i ≠ j)
    (S : Finset (ι → ℤ)) (M : ℕ)
    (hS : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (hbound : ∀ y : ι → ZMod q,
      (S.filter fun x => (fun t => (x t : ZMod q)) = y).card ≤ M) :
    S.card ≤ q * M := by
  classical
  let L : Set (ι → ZMod q) :=
    ↑(Submodule.span (ZMod q)
      {(Pi.single i (1 : ZMod q) - Pi.single j 1 : ι → ZMod q)})
  have hcard : L.toFinset.card = q := by
    rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
    exact card_difference_line hij
  by_contra hn
  have hlt : L.toFinset.card * M < S.card := by
    rw [hcard]
    exact lt_of_not_ge hn
  obtain ⟨y, hy, hlarge⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S) (t := L.toFinset) (f := fun x => fun t => (x t : ZMod q))
      (fun x hx => Set.mem_toFinset.mpr (hS x hx)) hlt
  exact (not_lt_of_ge (hbound y)) hlarge

theorem card_exceptional_normals_mul_sq_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t, -(R : ℤ) ≤ x t ∧ x t ≤ (R : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    S.card * q ^ 2 ≤ (4 * R) ^ 3 := by
  classical
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · simp [hS]
  have hheight : (x k).natAbs ≤ R := by
    have h := abs_le.mpr (hbox x hx k)
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  have hqR : q ≤ R :=
    (modulus_le_outside_natAbs q x i j k hki hkj (hnonzero x hx) (hline x hx)).trans hheight
  apply LatticeResidues.card_modular_line_mul_sq_le S R q hq hqR
    (Pi.single i 1 - Pi.single j 1) hbox
  intro y hy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hline y hy)
  refine ⟨a, fun t => ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul] using (congrFun ha t).symm

theorem card_exceptional_normals_le
    (S : Finset (Fin 3 → ℤ)) (R q : ℕ) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t, -(R : ℤ) ≤ x t ∧ x t ≤ (R : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1}) :
    (S.card : ℝ) ≤ 64 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  apply (le_div_iff₀ (sq_pos_of_pos hqpos)).mpr
  have h := card_exceptional_normals_mul_sq_le S R q hq i j k hki hkj hbox hnonzero hline
  have hreal : (S.card : ℝ) * (q : ℝ) ^ 2 ≤ (4 * (R : ℝ)) ^ 3 := by
    exact_mod_cast h
  nlinarith

end Problem355.SpecialNormals

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.SpecialRankTwo`. -/

namespace OAI


namespace Problem355.SpecialRankTwo

open scoped BigOperators

theorem sum_weights_le {α : Type*} (A : Finset α) (W : α → ℝ)
    (M C : ℝ) (hM : 0 ≤ M) (hW : ∀ a ∈ A, W a ≤ M)
    (hc : (A.card : ℝ) ≤ C) : ∑ a ∈ A, W a ≤ M * C := by
  calc
    ∑ a ∈ A, W a ≤ ∑ _a ∈ A, M := Finset.sum_le_sum hW
    _ = M * (A.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_comm _ _
    _ ≤ M * C := mul_le_mul_of_nonneg_left hc hM

theorem weighted_bound_of_covol_cube {T N R I h M J : ℝ}
    (_hN : 0 ≤ N) (hR : 0 < R) (hI : 0 < I) (hM : 0 ≤ M)
    (hJ : 0 < J) (hcov : I ^ 2 * R ^ 3 ≤ h ^ 2 * J ^ 3)
    (hcount : T ≤ M * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3) :
    T ≤ (144 * Real.pi) ^ 3 * M * N ^ 6 * h ^ 2 / (I ^ 2 * R ^ 3) := by
  have hden : 0 < I ^ 2 * R ^ 3 := by positivity
  have hinv : 1 / J ^ 3 ≤ h ^ 2 / (I ^ 2 * R ^ 3) := by
    apply (div_le_div_iff₀ (by positivity) hden).mpr
    simpa using hcov
  calc
    T ≤ M * (9 * Real.pi * (4 * N) ^ 2 / J) ^ 3 := hcount
    _ = ((144 * Real.pi) ^ 3 * M * N ^ 6) * (1 / J ^ 3) := by ring
    _ ≤ ((144 * Real.pi) ^ 3 * M * N ^ 6) *
        (h ^ 2 / (I ^ 2 * R ^ 3)) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = _ := by ring

section OnePlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weighted_spanning_triples_le
    (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (R M : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ R)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)])
    (hW : ∀ a ∈ A, W a ≤ M) :
    ∑ a ∈ A, W a ≤ M * (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 := by
  have hc : (A.card : ℝ) ≤ (9 * Real.pi * R ^ 2 / ZLattice.covolume L) ^ 3 :=
    LatticePacking.plane_spanning_triples_card_le (E := E) hdim L A R hR hA hpair
  exact sum_weights_le A W M _ hM hW hc

theorem weighted_spanning_triples_le_shell
    (hdim : Module.finrank ℝ E = 2)
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : Finset (Fin 3 → L)) (W : (Fin 3 → L) → ℝ)
    (N R I h M : ℝ) (hN : 0 ≤ N) (hR : 0 < R) (hI : 0 < I)
    (hM : 0 ≤ M)
    (hA : ∀ a ∈ A, ∀ i, ‖(a i : E)‖ ≤ 4 * N)
    (hpair : ∀ a ∈ A, ∃ i j : Fin 3,
      LinearIndependent ℝ ![(a i : E), (a j : E)])
    (hW : ∀ a ∈ A, W a ≤ M)
    (hcov : I ^ 2 * R ^ 3 ≤ h ^ 2 * ZLattice.covolume L ^ 3) :
    ∑ a ∈ A, W a ≤ (144 * Real.pi) ^ 3 * M * N ^ 6 * h ^ 2 /
      (I ^ 2 * R ^ 3) := by
  exact weighted_bound_of_covol_cube hN hR hI hM
    (ZLattice.covolume_pos L MeasureTheory.volume) hcov
    (weighted_spanning_triples_le hdim L A W (4 * N) M
      (by positivity) hM hA hpair hW)

end OnePlane

theorem covolume_cube_lower {I R r g h J : ℝ}
    (hI : 0 < I) (hR : 0 ≤ R) (hr : R ≤ r) (hg : 0 < g)
    (hJ : J = I * r / g) (hg3 : g ^ 3 ≤ I * h ^ 2) :
    I ^ 2 * R ^ 3 ≤ h ^ 2 * J ^ 3 := by
  have hr0 : 0 ≤ r := hR.trans hr
  have hpow : R ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ hR hr 3
  have hmul : I ^ 2 * R ^ 3 * g ^ 3 ≤ I ^ 3 * r ^ 3 * h ^ 2 := by
    calc
      I ^ 2 * R ^ 3 * g ^ 3 ≤ I ^ 2 * r ^ 3 * g ^ 3 := by gcongr
      _ ≤ I ^ 2 * r ^ 3 * (I * h ^ 2) :=
        mul_le_mul_of_nonneg_left hg3 (by positivity)
      _ = _ := by ring
  rw [hJ, div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < g ^ 3)).mpr
  nlinarith only [hmul]

theorem special_rank_two_shell
    (E : (Fin 3 → ℤ) → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [∀ x, MeasurableSpace (E x)] [∀ x, BorelSpace (E x)]
    (L : ∀ x, Submodule ℤ (E x))
    [∀ x, DiscreteTopology (L x)] [∀ x, IsZLattice ℝ (L x)]
    (S : Finset (Fin 3 → ℤ))
    (A : ∀ x, Finset (Fin 3 → L x))
    (W : ∀ x, (Fin 3 → L x) → ℝ)
    (R q : ℕ) (hR : 0 < R) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (N I h Cw : ℝ) (hN : 0 ≤ N) (hI : 0 < I) (hCw : 0 ≤ Cw)
    (hparam : h ^ 4 ≤ (q : ℝ))
    (hdim : ∀ x ∈ S, Module.finrank ℝ (E x) = 2)
    (hA : ∀ x ∈ S, ∀ a ∈ A x, ∀ t, ‖(a t : E x)‖ ≤ 4 * N)
    (hpair : ∀ x ∈ S, ∀ a ∈ A x, ∃ s t : Fin 3,
      LinearIndependent ℝ ![(a s : E x), (a t : E x)])
    (hW : ∀ x ∈ S, ∀ a ∈ A x, W x a ≤ Cw * (q : ℝ) * h ^ 2)
    (hcov : ∀ x ∈ S,
      I ^ 2 * (R : ℝ) ^ 3 ≤ h ^ 2 * ZLattice.covolume (L x) ^ 3) :
    ∑ x ∈ S, ∑ a ∈ A x, W x a ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2 := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  let F : ℝ := (144 * Real.pi) ^ 3 * (Cw * (q : ℝ) * h ^ 2) *
    N ^ 6 * h ^ 2 / (I ^ 2 * (R : ℝ) ^ 3)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hfiber : ∀ x ∈ S, ∑ a ∈ A x, W x a ≤ F := by
    intro x hx
    exact weighted_spanning_triples_le_shell (hdim x hx) (L x) (A x) (W x)
      N R I h (Cw * (q : ℝ) * h ^ 2) hN hRreal hI (by positivity)
      (hA x hx) (hpair x hx) (hW x hx) (hcov x hx)
  have hcard : (S.card : ℝ) ≤ 512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) ≤ 64 * ((2 * R : ℕ) : ℝ) ^ 3 / (q : ℝ) ^ 2 :=
        SpecialNormals.card_exceptional_normals_le S (2 * R) q hq
          i j k hki hkj hbox hnonzero hline
      _ = _ := by push_cast; ring
  have hratio : h ^ 4 / (q : ℝ) ≤ 1 :=
    (div_le_one hqreal).mpr hparam
  calc
    ∑ x ∈ S, ∑ a ∈ A x, W x a ≤ ∑ _x ∈ S, F :=
      Finset.sum_le_sum hfiber
    _ = (S.card : ℝ) * F := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2) * F :=
      mul_le_mul_of_nonneg_right hcard hF
    _ = (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) *
        (h ^ 4 / (q : ℝ)) := by
      dsimp [F]
      field_simp
    _ ≤ (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

theorem special_rank_two_shell_subtype
    (S : Finset (Fin 3 → ℤ)) (E : S → Type*)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [∀ x, FiniteDimensional ℝ (E x)]
    [∀ x, MeasurableSpace (E x)] [∀ x, BorelSpace (E x)]
    (L : ∀ x, Submodule ℤ (E x))
    [∀ x, DiscreteTopology (L x)] [∀ x, IsZLattice ℝ (L x)]
    (A : ∀ x, Finset (Fin 3 → L x))
    (W : ∀ x, (Fin 3 → L x) → ℝ)
    (R q : ℕ) (hR : 0 < R) (hq : 0 < q)
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ))
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (N I h Cw : ℝ) (hN : 0 ≤ N) (hI : 0 < I) (hCw : 0 ≤ Cw)
    (hparam : h ^ 4 ≤ (q : ℝ))
    (hdim : ∀ x, Module.finrank ℝ (E x) = 2)
    (hA : ∀ x, ∀ a ∈ A x, ∀ t, ‖(a t : E x)‖ ≤ 4 * N)
    (hpair : ∀ x, ∀ a ∈ A x, ∃ s t : Fin 3,
      LinearIndependent ℝ ![(a s : E x), (a t : E x)])
    (hW : ∀ x, ∀ a ∈ A x, W x a ≤ Cw * (q : ℝ) * h ^ 2)
    (hcov : ∀ x,
      I ^ 2 * (R : ℝ) ^ 3 ≤ h ^ 2 * ZLattice.covolume (L x) ^ 3) :
    ∑ x : S, ∑ a ∈ A x, W x a ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2 := by
  have hRreal : (0 : ℝ) < R := by exact_mod_cast hR
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  let F : ℝ := (144 * Real.pi) ^ 3 * (Cw * (q : ℝ) * h ^ 2) *
    N ^ 6 * h ^ 2 / (I ^ 2 * (R : ℝ) ^ 3)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hfiber : ∀ x : S, ∑ a ∈ A x, W x a ≤ F := by
    intro x
    exact weighted_spanning_triples_le_shell (hdim x) (L x) (A x) (W x)
      N R I h (Cw * (q : ℝ) * h ^ 2) hN hRreal hI (by positivity)
      (hA x) (hpair x) (hW x) (hcov x)
  have hcard : (S.card : ℝ) ≤ 512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2 := by
    calc
      (S.card : ℝ) ≤ 64 * ((2 * R : ℕ) : ℝ) ^ 3 / (q : ℝ) ^ 2 :=
        SpecialNormals.card_exceptional_normals_le S (2 * R) q hq
          i j k hki hkj hbox hnonzero hline
      _ = _ := by push_cast; ring
  have hratio : h ^ 4 / (q : ℝ) ≤ 1 :=
    (div_le_one hqreal).mpr hparam
  calc
    ∑ x : S, ∑ a ∈ A x, W x a ≤ ∑ _x : S, F :=
      Finset.sum_le_sum (fun x _ => hfiber x)
    _ = (S.card : ℝ) * F := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    _ ≤ (512 * (R : ℝ) ^ 3 / (q : ℝ) ^ 2) * F :=
      mul_le_mul_of_nonneg_right hcard hF
    _ = (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) *
        (h ^ 4 / (q : ℝ)) := by
      dsimp [F]
      field_simp
    _ ≤ (512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / I ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := mul_one _

end Problem355.SpecialRankTwo

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.MatrixSpecialRankTwo`. -/

namespace OAI


noncomputable section

namespace Problem355.MatrixSpecialRankTwo

open scoped BigOperators Matrix
open Matrix RowLatticeMatrices PrimitiveNormal IntegralPlaneLattice PairingDivisor

theorem canonical_covolume_cube_lower
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E I : ℕ)
    (hE : 0 < E) (hI : 0 < I)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hindex : L.toAddSubgroup.index = I)
    (R h : ℝ) (hR : 0 ≤ R) (hnorm : R ≤ ‖toEuclidean x‖)
    (hcube : (E : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2) :
    (I : ℝ) ^ 2 * R ^ 3 ≤ h ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  obtain ⟨z, hz⟩ := (isPrimitive_iff_exists_dot_eq_one x).mp hx
  obtain ⟨hgpos, hgdvd⟩ := pairingDivisor_pos_and_dvd L.toAddSubgroup x z hz
    E hE hcontain
  have hgE : (pairingDivisor L.toAddSubgroup x : ℝ) ≤ E := by
    exact_mod_cast Nat.le_of_dvd hE hgdvd
  have hg3 : (pairingDivisor L.toAddSubgroup x : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hgE 3).trans hcube
  apply SpecialRankTwo.covolume_cube_lower (by exact_mod_cast hI) hR hnorm
    (by exact_mod_cast hgpos) _ hg3
  rw [ZeroAffineShell.canonical_pairing_covolume x hx L E hE hcontain, hindex]

theorem canonical_covolume_cube_lower_of_bounds
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (E h : ℕ) (hE : 0 < E)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hEindex : E ≤ L.toAddSubgroup.index) (hEh : E ≤ h)
    (R : ℝ) (hR : 0 ≤ R) (hr : R ≤ ‖toEuclidean x‖) :
    (L.toAddSubgroup.index : ℝ) ^ 2 * R ^ 3 ≤
      (h : ℝ) ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  apply canonical_covolume_cube_lower x hx L E L.toAddSubgroup.index hE
    (hE.trans_le hEindex) hcontain rfl R h hR hr
  have hEI : (E : ℝ) ≤ L.toAddSubgroup.index := by exact_mod_cast hEindex
  have hEhR : (E : ℝ) ≤ h := by exact_mod_cast hEh
  calc
    (E : ℝ) ^ 3 = (E : ℝ) * (E : ℝ) ^ 2 := by ring
    _ ≤ (L.toAddSubgroup.index : ℝ) * (h : ℝ) ^ 2 := by gcongr

theorem prime_power_cube_bound (B b e k : ℕ) (hB : 1 ≤ B) (hek : e ≤ k) :
    ((B ^ e : ℕ) : ℝ) ^ 3 ≤ ((B ^ (b + e) : ℕ) : ℝ) *
      (((B ^ k : ℕ) : ℝ)) ^ 2 := by
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hexp : e * 3 ≤ b + e + k * 2 := by omega
  have hp := pow_le_pow_right₀ hBR hexp
  push_cast
  simpa only [← pow_mul, ← pow_add] using hp

theorem canonical_covolume_cube_lower_prime_power
    (x : Fin 3 → ℤ) (hx : IsPrimitive x)
    (L : Submodule ℤ (Fin 3 → ℤ)) (B b e k : ℕ)
    (hB : 0 < B) (hek : e ≤ k)
    (hcontain : ∀ v : Fin 3 → ℤ, (B ^ e) • v ∈ L)
    (hindex : L.toAddSubgroup.index = B ^ (b + e))
    (R : ℝ) (hR : 0 ≤ R) (hnorm : R ≤ ‖toEuclidean x‖) :
    ((B : ℝ) ^ (b + e)) ^ 2 * R ^ 3 ≤
      ((B : ℝ) ^ k) ^ 2 * ZLattice.covolume (latticeIn x L) ^ 3 := by
  have h := canonical_covolume_cube_lower x hx L (B ^ e) (B ^ (b + e))
    (pow_pos hB _) (pow_pos hB _) hcontain hindex R (B ^ k : ℕ) hR hnorm
    (prime_power_cube_bound B b e k hB hek)
  simpa only [Nat.cast_pow] using h

theorem weighted_matrix_shell_le
    (S : Finset (Fin 3 → ℤ)) (L : Submodule ℤ (Fin 3 → ℤ))
    (E I R q : ℕ) (hE : 0 < E) (hI : 0 < I) (hR : 0 < R) (hq : 0 < q)
    (hprimitive : ∀ x ∈ S, IsPrimitive x)
    (hcontain : ∀ v : Fin 3 → ℤ, E • v ∈ L)
    (hindex : L.toAddSubgroup.index = I)
    (hnorm : ∀ x ∈ S, (R : ℝ) ≤ ‖toEuclidean x‖ ∧
      ‖toEuclidean x‖ < 2 * (R : ℝ))
    (i j k : Fin 3) (hki : k ≠ i) (hkj : k ≠ j)
    (hnonzero : ∀ x ∈ S, x k ≠ 0)
    (hline : ∀ x ∈ S, (fun t => (x t : ZMod q)) ∈
      Submodule.span (ZMod q) {Pi.single i (1 : ZMod q) - Pi.single j 1})
    (F : (Fin 3 → ℤ) → Finset IntMatrix)
    (hF : ∀ x, ∀ A ∈ F x, A *ᵥ x = 0 ∧ ∀ a, A a ∈ L)
    (W : (Fin 3 → ℤ) → IntMatrix → ℝ)
    (N h Cw : ℝ) (hN : 0 ≤ N) (hCw : 0 ≤ Cw)
    (hparam : h ^ 4 ≤ (q : ℝ))
    (hcube : (E : ℝ) ^ 3 ≤ (I : ℝ) * h ^ 2)
    (hW : ∀ x ∈ S, ∀ A ∈ F x, W x A ≤ Cw * (q : ℝ) * h ^ 2)
    (hcoord : ∀ x ∈ S, ∀ A ∈ F x, ∀ a b, |(A a b : ℝ)| ≤ 2 * N)
    (hproj : ∀ x ∈ S, ∀ A ∈ F x, ∃ s t : Fin 3,
      A 2 s ≠ 0 ∧ A 2 t ≠ 0 ∧
      PlaneRowTransport.projectedColumn A s ≠ PlaneRowTransport.projectedColumn A t) :
    (∑ x ∈ S, ∑ A ∈ F x, W x A) ≤
      512 * (144 * Real.pi) ^ 3 * Cw * N ^ 6 / (I : ℝ) ^ 2 := by
  classical
  have hz : ∀ x : S, ∃ z : Fin 3 → ℤ, dotProduct (x : Fin 3 → ℤ) z = 1 :=
    fun x => (isPrimitive_iff_exists_dot_eq_one x.val).mp (hprimitive x.val x.property)
  choose z hz using hz
  let : ∀ x : S, IsZLattice ℝ (latticeIn x.val L) := fun x =>
    latticeIn_isZLattice x.val (z x) (hz x) L (E : ℤ)
      (by exact_mod_cast Nat.ne_of_gt hE)
      (by simpa only [Nat.cast_smul_eq_nsmul] using hcontain)
  let T := fun x : S => rowFamily x.val L (F x.val) (hF x.val)
  let V := fun (x : S) u => W x.val ((rowsEquiv x.val L).symm u).val
  have hbox : ∀ x ∈ S, ∀ t,
      -((2 * R : ℕ) : ℤ) ≤ x t ∧ x t ≤ ((2 * R : ℕ) : ℤ) := by
    intro x hx t
    have hc : |(x t : ℝ)| ≤ ‖toEuclidean x‖ := by
      change ‖(toEuclidean x).ofLp t‖ ≤ ‖toEuclidean x‖
      exact PiLp.norm_apply_le _ _
    have hb : |(x t : ℝ)| ≤ (2 * R : ℕ) := by
      push_cast
      exact hc.trans (hnorm x hx).2.le
    exact abs_le.mp (show |x t| ≤ ((2 * R : ℕ) : ℤ) by exact_mod_cast hb)
  have hbound := SpecialRankTwo.special_rank_two_shell_subtype S
    (fun x => plane x.val) (fun x => latticeIn x.val L) T V
    R q hR hq i j k hki hkj hbox hnonzero hline N I h Cw hN
    (by exact_mod_cast hI) hCw hparam
    (fun x => plane_finrank x.val (z x) (hz x))
    (fun x => rowFamily_norm_le_four_mul x.val L (F x.val) (hF x.val)
      hN (hcoord x.val x.property))
    (fun x => rowFamily_independent_of_projections x.val L (F x.val) (hF x.val)
      (hproj x.val x.property))
    (fun x u hu => hW x.val x.property _
      ((mem_rowFamily x.val L (F x.val) (hF x.val) u).mp hu))
    (fun x => canonical_covolume_cube_lower x.val (hprimitive x.val x.property)
      L E I hE hI hcontain hindex R h (Nat.cast_nonneg R)
      (hnorm x.val x.property).1 hcube)
  have heq : (∑ x : S, ∑ u ∈ T x, V x u) = ∑ x ∈ S, ∑ A ∈ F x, W x A := by
    calc
      (∑ x : S, ∑ u ∈ T x, V x u) = ∑ x : S, ∑ A ∈ F x.val, W x.val A := by
        apply Finset.sum_congr rfl
        intro x hx
        exact sum_rowFamily x.val L (F x.val) (hF x.val) (W x.val)
      _ = _ := Finset.sum_attach S (fun x => ∑ A ∈ F x, W x A)
  rw [heq] at hbound
  exact hbound

end Problem355.MatrixSpecialRankTwo

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.WeightedZeroPartition`. -/

namespace OAI


noncomputable section

namespace Problem355.WeightedZeroPartition

open scoped BigOperators
attribute [local instance] Classical.propDecidable

def columnPair : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

def EqualPair {F : Type*} (v : Fin 3 → (Fin 3 → F)) (p : Fin 3) : Prop :=
  v (columnPair p).1 = v (columnPair p).2

theorem affine_or_equalPair_of_cap {F : Type*} [Field F]
    (v : Fin 3 → (Fin 3 → F)) (T : Set (Fin 3 → F))
    (hT : AuxiliaryCap.IsCap T) (hv : ∀ i, v i ∈ T) :
    AffineIndependent F v ∨ ∃ p : Fin 3, EqualPair v p := by
  by_cases h01 : v 0 = v 1
  · exact Or.inr ⟨0, h01⟩
  by_cases h02 : v 0 = v 2
  · exact Or.inr ⟨1, h02⟩
  by_cases h12 : v 1 = v 2
  · exact Or.inr ⟨2, h12⟩
  left
  have h := (affineIndependent_iff_not_collinear_set).mpr
    (hT (v 0) (hv 0) (v 1) (hv 1) (v 2) (hv 2) h01 h02 h12)
  convert h using 1
  funext i
  fin_cases i <;> rfl

theorem sum_le_four_case_sums {α : Type*}
    (S : Finset α) (W : α → ℝ)
    (affine : α → Prop) (equalPair : Fin 3 → α → Prop)
    (exceptional : Fin 3 → Prop) (lowRank : α → Prop)
    (hW : ∀ a ∈ S, 0 ≤ W a)
    (hsupport : ∀ a ∈ S, 0 < W a → affine a ∨ ∃ p, equalPair p a) :
    (∑ a ∈ S, W a) ≤
      (∑ a ∈ S.filter affine, W a) +
      ∑ p : Fin 3,
        ((∑ a ∈ S.filter (fun a => equalPair p a ∧ ¬ exceptional p), W a) +
         (∑ a ∈ S.filter (fun a => equalPair p a ∧ exceptional p ∧ ¬ lowRank a), W a) +
         (∑ a ∈ S.filter (fun a => equalPair p a ∧ exceptional p ∧ lowRank a), W a)) := by
  classical
  have hpoint (a : α) (ha : a ∈ S) :
      W a ≤ (if affine a then W a else 0) +
        ∑ p : Fin 3, if equalPair p a then W a else 0 := by
    have hnonneg (p : Fin 3) : 0 ≤ if equalPair p a then W a else 0 := by
      split_ifs <;> first | exact hW a ha | rfl
    by_cases hw : 0 < W a
    · rcases hsupport a ha hw with haf | ⟨p, hp⟩
      · simp only [if_pos haf]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hnonneg p)
      · have hs := Finset.single_le_sum
          (s := Finset.univ) (f := fun p => if equalPair p a then W a else 0)
          (fun p _ => hnonneg p) (Finset.mem_univ p)
        have hs' : W a ≤ ∑ p : Fin 3, if equalPair p a then W a else 0 := by
          simpa only [if_pos hp] using hs
        exact hs'.trans (le_add_of_nonneg_left (by split_ifs <;> positivity))
    · have hz : W a = 0 := le_antisymm (not_lt.mp hw) (hW a ha)
      simp [hz]
  have hsplit (p : Fin 3) (a : α) :
      (if equalPair p a then W a else 0) =
        (if equalPair p a ∧ ¬ exceptional p then W a else 0) +
        (if equalPair p a ∧ exceptional p ∧ ¬ lowRank a then W a else 0) +
        (if equalPair p a ∧ exceptional p ∧ lowRank a then W a else 0) := by
    by_cases he : equalPair p a <;> by_cases hx : exceptional p <;>
      by_cases hl : lowRank a <;> simp [he, hx, hl]
  calc
    (∑ a ∈ S, W a) ≤ ∑ a ∈ S,
        ((if affine a then W a else 0) +
          ∑ p : Fin 3, if equalPair p a then W a else 0) :=
      Finset.sum_le_sum hpoint
    _ = _ := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.sum_add_distrib, ← Finset.sum_filter]

theorem shell_sum_le_of_four_case_bounds {α β : Type*}
    (X : Finset β) (S : β → Finset α) (W : α → ℝ)
    (affine : α → Prop) (equalPair : Fin 3 → α → Prop)
    (exceptional : β → Fin 3 → Prop) (lowRank : α → Prop)
    (hW : ∀ x ∈ X, ∀ a ∈ S x, 0 ≤ W a)
    (hsupport : ∀ x ∈ X, ∀ a ∈ S x, 0 < W a →
      affine a ∨ ∃ p, equalPair p a)
    (Caff Cadd Chigh Clow : ℝ)
    (haff : (∑ x ∈ X, ∑ a ∈ (S x).filter affine, W a) ≤ Caff)
    (hadd : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ ¬ exceptional x p), W a) ≤ Cadd)
    (hhigh : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) ≤ Chigh)
    (hlow : ∀ p : Fin 3,
      (∑ x ∈ X, ∑ a ∈ (S x).filter
        (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a) ≤ Clow) :
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤ Caff + 3 * (Cadd + Chigh + Clow) := by
  classical
  calc
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤
        ∑ x ∈ X, ((∑ a ∈ (S x).filter affine, W a) +
          ∑ p : Fin 3,
            ((∑ a ∈ (S x).filter (fun a => equalPair p a ∧ ¬ exceptional x p), W a) +
             (∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) +
             (∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a))) := by
      exact Finset.sum_le_sum fun x hx =>
        sum_le_four_case_sums (S x) W affine equalPair (exceptional x) lowRank
          (hW x hx) (hsupport x hx)
    _ = (∑ x ∈ X, ∑ a ∈ (S x).filter affine, W a) +
        ∑ p : Fin 3,
          ((∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ ¬ exceptional x p), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ ¬ lowRank a), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => equalPair p a ∧ exceptional x p ∧ lowRank a), W a)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ Caff + ∑ _p : Fin 3, (Cadd + Chigh + Clow) := by
      apply add_le_add haff
      exact Finset.sum_le_sum fun p _ => add_le_add (add_le_add (hadd p) (hhigh p)) (hlow p)
    _ = Caff + 3 * (Cadd + Chigh + Clow) := by simp; ring

abbrev IntMatrix := Matrix (Fin 3) (Fin 3) ℤ

def residueColumns (q : ℕ) (A : IntMatrix) : Fin 3 → (Fin 3 → ZMod q) :=
  fun j i => (A i j : ZMod q)

def Exceptional (q : ℕ) (x : Fin 3 → ℤ) (p : Fin 3) : Prop :=
  (fun i => (x i : ZMod q)) ∈ Submodule.span (ZMod q)
    {Pi.single (columnPair p).1 (1 : ZMod q) - Pi.single (columnPair p).2 1}

def LowRowRank (q : ℕ) [Fact q.Prime] (A : IntMatrix) : Prop :=
  Module.finrank (ZMod q)
    (Submodule.span (ZMod q) (Set.range (A.map fun z : ℤ => (z : ZMod q)))) ≤ 1

theorem matrix_sum_le_four_case_sums
    (q : ℕ) [Fact q.Prime] (x : Fin 3 → ℤ)
    (S : Finset IntMatrix) (W : IntMatrix → ℝ)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, residueColumns q A i ∈ T) :
    (∑ A ∈ S, W A) ≤
      (∑ A ∈ S.filter (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A) +
      ∑ p : Fin 3,
        ((∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ ¬ Exceptional q x p), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ Exceptional q x p ∧ ¬ LowRowRank q A), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧ Exceptional q x p ∧ LowRowRank q A), W A)) := by
  apply sum_le_four_case_sums S W
    (fun A => AffineIndependent (ZMod q) (residueColumns q A))
    (fun p A => EqualPair (residueColumns q A) p)
    (Exceptional q x) (LowRowRank q) hW
  intro A hA hpos
  obtain ⟨T, hT, hcols⟩ := hcap A hA hpos
  exact affine_or_equalPair_of_cap (residueColumns q A) T hT hcols

end Problem355.WeightedZeroPartition

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.AuxiliaryThreeCase`. -/

namespace OAI


noncomputable section

namespace Problem355.AuxiliaryThreeCase

open WeightedZeroPartition
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def ExceptionalVector {F : Type*} [Field F] (x : Fin 3 → F) (p : Fin 3) : Prop :=
  x ∈ Submodule.span F
    {Pi.single (columnPair p).1 (1 : F) - Pi.single (columnPair p).2 1}

theorem not_exceptional_zero_one {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) :
    ¬ (ExceptionalVector x 0 ∧ ExceptionalVector x 1) := by
  rintro ⟨h0, h1⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp h1
  have ha2 := congrFun ha 2
  have hb2 := congrFun hb 2
  simp [columnPair] at ha2 hb2
  have hb0 : b = 0 := by simpa [← ha2] using hb2
  apply hx
  rw [← hb, hb0, zero_smul]

theorem exists_nonexceptional {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) :
    ∃ p : Fin 3, ¬ ExceptionalVector x p := by
  by_cases h0 : ExceptionalVector x 0
  · exact ⟨1, fun h1 => not_exceptional_zero_one x hx ⟨h0, h1⟩⟩
  · exact ⟨0, h0⟩

theorem three_case_cover {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (v : Fin 3 → (Fin 3 → F))
    (hsupport : AffineIndependent F v ∨ ∃ p : Fin 3, EqualPair v p) :
    AffineIndependent F v ∨
      (∃ p : Fin 3, EqualPair v p ∧ ¬ ExceptionalVector x p) ∨
      (∃ p : Fin 3, EqualPair v p ∧ ExceptionalVector x p ∧
        ∃ i j : Fin 3, v i ≠ v j) := by
  rcases hsupport with ha | ⟨p, hp⟩
  · exact Or.inl ha
  right
  by_cases he : ExceptionalVector x p
  · by_cases hn : ∃ i j : Fin 3, v i ≠ v j
    · exact Or.inr ⟨p, hp, he, hn⟩
    · obtain ⟨p', hp'⟩ := exists_nonexceptional x hx
      left
      refine ⟨p', ?_, hp'⟩
      exact not_not.mp (fun h => hn ⟨(columnPair p').1, (columnPair p').2, h⟩)
  · exact Or.inl ⟨p, hp, he⟩

theorem three_case_cover_of_cap {F : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (v : Fin 3 → (Fin 3 → F))
    (T : Set (Fin 3 → F)) (hT : AuxiliaryCap.IsCap T) (hv : ∀ i, v i ∈ T) :
    AffineIndependent F v ∨
      (∃ p : Fin 3, EqualPair v p ∧ ¬ ExceptionalVector x p) ∨
      (∃ p : Fin 3, EqualPair v p ∧ ExceptionalVector x p ∧
        ∃ i j : Fin 3, v i ≠ v j) :=
  three_case_cover x hx v (affine_or_equalPair_of_cap v T hT hv)

theorem sum_le_three_case_sums {F α : Type*} [Field F]
    (x : Fin 3 → F) (hx : x ≠ 0) (S : Finset α) (W : α → ℝ)
    (v : α → Fin 3 → (Fin 3 → F))
    (hW : ∀ a ∈ S, 0 ≤ W a)
    (hsupport : ∀ a ∈ S, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, EqualPair (v a) p) :
    (∑ a ∈ S, W a) ≤
      (∑ a ∈ S.filter (fun a => AffineIndependent F (v a)), W a) +
      ∑ p : Fin 3,
        ((∑ a ∈ S.filter (fun a => EqualPair (v a) p ∧
          ¬ ExceptionalVector x p), W a) +
         (∑ a ∈ S.filter (fun a => EqualPair (v a) p ∧
          ExceptionalVector x p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a)) := by
  classical
  let eq' := fun p a => EqualPair (v a) p ∧
    (¬ ExceptionalVector x p ∨ ∃ i j : Fin 3, v a i ≠ v a j)
  have hcover : ∀ a ∈ S, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, eq' p a := by
    intro a ha hw
    rcases three_case_cover x hx (v a) (hsupport a ha hw) with
      h | ⟨p, he, hp⟩ | ⟨p, he, hp, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨p, he, Or.inl hp⟩
    · exact Or.inr ⟨p, he, Or.inr hn⟩
  have H := sum_le_four_case_sums S W
    (fun a => AffineIndependent F (v a)) eq' (ExceptionalVector x)
    (fun _ => False) hW hcover
  have heq (p : Fin 3) (a : α) :
      (eq' p a ∧ ¬ ExceptionalVector x p) ↔
        (EqualPair (v a) p ∧ ¬ ExceptionalVector x p) := by
    simp only [eq']
    tauto
  have hne (p : Fin 3) (a : α) :
      (eq' p a ∧ ExceptionalVector x p ∧ ¬ False) ↔
        (EqualPair (v a) p ∧ ExceptionalVector x p ∧
          ∃ i j : Fin 3, v a i ≠ v a j) := by
    simp only [eq']
    tauto
  simp_rw [heq, hne] at H
  simpa only [and_false, Finset.filter_false, Finset.sum_empty, add_zero] using H

theorem special_weight_le_four {F : Type*} [Field F] [Fintype F]
    [Fintype ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))]
    (S : Finset (Fin 3 → F)) (hS : S.Nonempty)
    (T : Finset ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F))) (hT : T.Nonempty)
    (hsize : Fintype.card ((Fin 3 → F) ≃ᵃ[F] (Fin 3 → F)) ≤ 2 * T.card)
    (v : Fin 3 → (Fin 3 → F)) (hne : ∃ i j : Fin 3, v i ≠ v j) :
    AuxiliaryWeights.affineInclusionWeight S T v ≤
      4 * ((Fintype.card F : ℝ) ^ 3 / S.card) := by
  obtain ⟨i, j, hij⟩ := hne
  exact AuxiliaryWeights.affineInclusionWeight_le_four_of_ne S hS T hT hsize v i j hij

theorem shell_sum_le_of_three_case_bounds {F α β : Type*} [Field F]
    (X : Finset β) (normal : β → Fin 3 → F)
    (hnormal : ∀ x ∈ X, normal x ≠ 0)
    (S : β → Finset α) (W : α → ℝ) (v : α → Fin 3 → (Fin 3 → F))
    (hW : ∀ x ∈ X, ∀ a ∈ S x, 0 ≤ W a)
    (hsupport : ∀ x ∈ X, ∀ a ∈ S x, 0 < W a →
      AffineIndependent F (v a) ∨ ∃ p : Fin 3, EqualPair (v a) p)
    (Caff Cadd Cspecial : ℝ)
    (haff : (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => AffineIndependent F (v a)), W a) ≤ Caff)
    (hadd : ∀ p : Fin 3, (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => EqualPair (v a) p ∧ ¬ ExceptionalVector (normal x) p), W a) ≤ Cadd)
    (hspecial : ∀ p : Fin 3, (∑ x ∈ X, ∑ a ∈ (S x).filter
      (fun a => EqualPair (v a) p ∧ ExceptionalVector (normal x) p ∧
        ∃ i j : Fin 3, v a i ≠ v a j), W a) ≤ Cspecial) :
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤ Caff + 3 * (Cadd + Cspecial) := by
  classical
  calc
    (∑ x ∈ X, ∑ a ∈ S x, W a) ≤
        ∑ x ∈ X, ((∑ a ∈ (S x).filter
          (fun a => AffineIndependent F (v a)), W a) +
        ∑ p : Fin 3,
          ((∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ¬ ExceptionalVector (normal x) p), W a) +
           (∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ExceptionalVector (normal x) p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a))) := by
      exact Finset.sum_le_sum fun x hx =>
        sum_le_three_case_sums (normal x) (hnormal x hx) (S x) W v
          (hW x hx) (hsupport x hx)
    _ = (∑ x ∈ X, ∑ a ∈ (S x).filter
          (fun a => AffineIndependent F (v a)), W a) +
        ∑ p : Fin 3,
          ((∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ¬ ExceptionalVector (normal x) p), W a) +
           (∑ x ∈ X, ∑ a ∈ (S x).filter (fun a => EqualPair (v a) p ∧
            ExceptionalVector (normal x) p ∧ ∃ i j : Fin 3, v a i ≠ v a j), W a)) := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_add_distrib]
    _ ≤ Caff + ∑ _p : Fin 3, (Cadd + Cspecial) := by
      apply add_le_add haff
      exact Finset.sum_le_sum fun p _ => add_le_add (hadd p) (hspecial p)
    _ = Caff + 3 * (Cadd + Cspecial) := by simp; ring

@[simp] theorem exceptionalVector_reduction (q : ℕ) [Fact q.Prime]
    (x : Fin 3 → ℤ) (p : Fin 3) :
    ExceptionalVector (fun i => (x i : ZMod q)) p ↔ Exceptional q x p := Iff.rfl

theorem matrix_sum_le_three_case_sums
    (q : ℕ) [Fact q.Prime] (x : Fin 3 → ℤ) (hx : PrimitiveNormal.IsPrimitive x)
    (S : Finset IntMatrix) (W : IntMatrix → ℝ)
    (hW : ∀ A ∈ S, 0 ≤ W A)
    (hcap : ∀ A ∈ S, 0 < W A → ∃ T : Set (Fin 3 → ZMod q),
      AuxiliaryCap.IsCap T ∧ ∀ i, residueColumns q A i ∈ T) :
    (∑ A ∈ S, W A) ≤
      (∑ A ∈ S.filter (fun A => AffineIndependent (ZMod q) (residueColumns q A)), W A) +
      ∑ p : Fin 3,
        ((∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧
          ¬ Exceptional q x p), W A) +
         (∑ A ∈ S.filter (fun A => EqualPair (residueColumns q A) p ∧
          Exceptional q x p ∧ ∃ i j : Fin 3, residueColumns q A i ≠ residueColumns q A j), W A)) := by
  obtain ⟨z, hz⟩ := (PrimitiveNormal.isPrimitive_iff_exists_dot_eq_one x).mp hx
  have hnormal := PlaneReduction.normal_reduction_ne_zero q x z hz
  have hs : ∀ A ∈ S, 0 < W A → AffineIndependent (ZMod q) (residueColumns q A) ∨
      ∃ p : Fin 3, EqualPair (residueColumns q A) p := by
    intro A hA hp
    obtain ⟨T, hT, hcols⟩ := hcap A hA hp
    exact affine_or_equalPair_of_cap (residueColumns q A) T hT hcols
  have H := sum_le_three_case_sums (fun i => (x i : ZMod q)) hnormal S W
    (residueColumns q) hW hs
  simpa only [exceptionalVector_reduction] using H

end Problem355.AuxiliaryThreeCase

end

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.WeightedNormalReduction`. -/

namespace OAI


namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix BigOperators

noncomputable def normalBox (X : ℤ) : Finset Vector := by
  classical
  exact (Finset.Icc (fun _ => -(2 * X ^ 2)) (fun _ => 2 * X ^ 2)).filter
    (fun w => IsPrimitive w ∧ ∀ i, w i ≠ 0)

lemma mem_normalBox (X : ℤ) (w : Vector) : w ∈ normalBox X ↔
    IsPrimitive w ∧ (∀ i, w i ≠ 0) ∧ (∀ i, |w i| ≤ 2 * X ^ 2) := by
  simp only [normalBox, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp, hn⟩
    exact ⟨hp, hn, fun i => abs_le.mpr ⟨hlo i, hhi i⟩⟩
  · rintro ⟨hp, hn, hb⟩
    exact ⟨⟨fun i => (abs_le.mp (hb i)).1, fun i => (abs_le.mp (hb i)).2⟩, hp, hn⟩

lemma normalBox_norm_bounds {X : ℤ} {w : Vector} (hw : w ∈ normalBox X) :
    1 ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ ≤ 6 * (X : ℝ) ^ 2 := by
  obtain ⟨hp, _, hb⟩ := (mem_normalBox X w).mp hw
  refine ⟨one_le_norm_of_ne_zero w hp.ne_zero, ?_⟩
  have h := norm_le_three_mul_of_coordinate_bound w (2 * (X : ℝ) ^ 2)
    (by positivity) (fun i => by exact_mod_cast hb i)
  nlinarith

lemma exists_normalBox_kernel (A : Matrix (Fin 3) (Fin 3) ℤ)
    (hdet : A.det = 0) (hheight : ∀ i, A 2 i ≠ 0)
    (hproj : ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ i j, |A i j| ≤ X) :
    ∃ w ∈ normalBox X, A *ᵥ w = 0 := by
  obtain ⟨w, hp, hk, hn, hb⟩ :=
    exists_primitive_right_null_of_projections A hdet hheight hproj X hX hbound
  exact ⟨w, (mem_normalBox X w).mpr ⟨hp, hn, hb⟩, hk⟩

theorem weighted_count_le_sum_normal_fibers
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 0 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X) :
    (∑ A ∈ S, W A) ≤
      ∑ w ∈ normalBox X, ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A := by
  classical
  calc
    (∑ A ∈ S, W A) ≤ ∑ A ∈ S, ∑ w ∈ normalBox X,
        if A *ᵥ w = 0 then W A else 0 := by
      apply Finset.sum_le_sum
      intro A hA
      obtain ⟨w, hw, hk⟩ := exists_normalBox_kernel A (hdet A hA) (hheight A hA)
        (hproj A hA) X hX (hbound A hA)
      have hs := Finset.single_le_sum (s := normalBox X)
        (f := fun w => if A *ᵥ w = 0 then W A else 0)
        (fun x hx => by split_ifs <;> first | exact hW A hA | rfl) hw
      simpa [hk] using hs
    _ = ∑ w ∈ normalBox X, ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w hw
      rw [Finset.sum_filter]

end Problem355.PrimitiveNormal

end OAI

/-! Port of `OAI.Geometry.HeilbronnTriangle.ZeroNormalDyadic`. -/

namespace OAI


namespace Problem355.PrimitiveNormal

open Matrix
open scoped Matrix BigOperators

theorem weighted_count_le_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 1 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    {K : ℝ} (hK : 0 ≤ K)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (normalBox X).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ K) :
    ∑ A ∈ S, W A ≤ K * (Real.log (12 * (X : ℝ) ^ 2) / Real.log 2) := by
  classical
  have hXR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hR : (1 : ℝ) ≤ 6 * (X : ℝ) ^ 2 := by nlinarith
  have hagg := Anisotropic.sum_le_of_single_dyadic_shell_estimates
    (normalBox X) (fun w => ‖toEuclidean w‖)
    (fun w => ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A)
    hR hK
    (fun w _ => Finset.sum_nonneg (fun A hA => hW A (Finset.mem_filter.mp hA).1))
    (fun w hw => normalBox_norm_bounds hw) hshell
  have hcover := weighted_count_le_sum_normal_fibers S W hW hdet hheight hproj
    X (by omega) hbound
  simpa only [show (2 : ℝ) * (6 * (X : ℝ) ^ 2) = 12 * (X : ℝ) ^ 2 by ring] using
    hcover.trans hagg

lemma normal_range_log_le {X : ℝ} (hX : 1 ≤ X) :
    Real.log (12 * X ^ 2) / Real.log 2 ≤
      4 * (Real.log (2 * X) / Real.log 2) := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 < 12 * X ^ 2 := by positivity
  have hsq : 1 ≤ X ^ 2 := by nlinarith
  have hfour : 12 * X ^ 2 ≤ (2 * X) ^ 4 := by
    nlinarith [sq_nonneg (X ^ 2 - 1)]
  have hlog := Real.log_le_log hpos hfour
  rw [Real.log_pow] at hlog
  have hquot := div_le_div_of_nonneg_right hlog hlog2.le
  simpa [mul_div_assoc] using hquot

theorem weighted_count_le_log_of_normal_shell_bound
    (S : Finset (Matrix (Fin 3) (Fin 3) ℤ))
    (W : Matrix (Fin 3) (Fin 3) ℤ → ℝ) (hW : ∀ A ∈ S, 0 ≤ W A)
    (hdet : ∀ A ∈ S, A.det = 0) (hheight : ∀ A ∈ S, ∀ i, A 2 i ≠ 0)
    (hproj : ∀ A ∈ S, ∀ i j : Fin 3, i ≠ j →
      ((A 0 i : ℝ) / A 2 i, (A 1 i : ℝ) / A 2 i) ≠
      ((A 0 j : ℝ) / A 2 j, (A 1 j : ℝ) / A 2 j))
    (X : ℤ) (hX : 1 ≤ X) (hbound : ∀ A ∈ S, ∀ i j, |A i j| ≤ X)
    {K : ℝ} (hK : 0 ≤ K)
    (hshell : ∀ i : ℕ,
      ∑ w ∈ (normalBox X).filter (fun w =>
        (2 : ℝ) ^ i ≤ ‖toEuclidean w‖ ∧ ‖toEuclidean w‖ < 2 ^ (i + 1)),
        ∑ A ∈ S.filter (fun A => A *ᵥ w = 0), W A ≤ K) :
    ∑ A ∈ S, W A ≤ 4 * K * (Real.log (2 * (X : ℝ)) / Real.log 2) := by
  have h := weighted_count_le_of_normal_shell_bound S W hW hdet hheight hproj
    X hX hbound hK hshell
  have hxR : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hmul := mul_le_mul_of_nonneg_left (normal_range_log_le hxR) hK
  calc
    _ ≤ K * (Real.log (12 * (X : ℝ) ^ 2) / Real.log 2) := h
    _ ≤ K * (4 * (Real.log (2 * (X : ℝ)) / Real.log 2)) := hmul
    _ = _ := by ring

end Problem355.PrimitiveNormal

end OAI

#print axioms OAI.Problem355.MatrixSpecialRankTwo.weighted_matrix_shell_le
#print axioms OAI.Problem355.RowLatticeEqualShell.weighted_matrix_shell_bound


