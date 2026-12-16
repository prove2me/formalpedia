-- Prove2me | solution 1 for RamanujanPetersson.SpaceFillB.exists_spaceFillingCurve_map_pi1geo_eq_of_ladic
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T19:21:23.85612+00:00
-- url     : https://prove2.me/submissions/fecee49b-aa36-4b9d-9920-db587f4103fd

import Mathlib
import Definitions.hex_8a.hex_09.Def_RPLib_FX_SpFA_002
set_option autoImplicit false

open Polynomial
open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.FibBoundB RamanujanPetersson.SpaceFillA

namespace SFBAux

section Pink

variable {A : Type*} [Ring A]

/-- `(1 + y) ^ n = 1 + n y + y ^ 2 Q` in any ring. -/
theorem one_add_pow_eq (y : A) (n : ℕ) : ∃ Q : A, (1 + y) ^ n = 1 + (n : A) * y + y * y * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨(n : A) + Q * (1 + y), ?_⟩
    have h : (n : A) * y * y = y * y * (n : A) := by
      rw [mul_assoc, (Nat.cast_commute n (y * y)).eq]
    rw [pow_succ, hQ, Nat.cast_succ, mul_add (y * y), ← h]
    noncomm_ring

/-- The `l`-th power of `1 + l ^ m X` is `1 + l ^ (m + 1) X'` with `X' = X` modulo `l`, for `m ≥ 2`. -/
theorem one_add_pow_mul_pow (l m : ℕ) (hm : 2 ≤ m) (X : A) :
    ∃ Z : A, (1 + (l : A) ^ m * X) ^ l = 1 + (l : A) ^ (m + 1) * (X + (l : A) * Z) := by
  obtain ⟨Q, hQ⟩ := one_add_pow_eq ((l : A) ^ m * X) l
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨(l : A) ^ c * (X * X * Q), ?_⟩
  have hc : X * (l : A) ^ (2 + c) = (l : A) ^ (2 + c) * X := ((Nat.cast_commute l X).pow_left _).eq.symm
  rw [hQ, mul_add, ← add_assoc]
  congr 1
  · rw [← mul_assoc, ← pow_succ']
  · calc (l : A) ^ (2 + c) * X * ((l : A) ^ (2 + c) * X) * Q
        = (l : A) ^ (2 + c) * (X * (l : A) ^ (2 + c)) * X * Q := by noncomm_ring
      _ = (l : A) ^ (2 + c) * (l : A) ^ (2 + c) * (X * X * Q) := by rw [hc]; noncomm_ring
      _ = (l : A) ^ (2 + c + 1) * ((l : A) * ((l : A) ^ c * (X * X * Q))) := by
        have e : (l : A) ^ (2 + c) * (l : A) ^ (2 + c) = (l : A) ^ (2 + c + 1) * ((l : A) * (l : A) ^ c) := by
          rw [← pow_succ', ← pow_add, ← pow_add]
          congr 1
          omega
        rw [e]
        simp only [mul_assoc]

/-- The classes `φ X` of the `X` with `1 + l ^ m X ∈ K`. -/
def grSet {S : Type*} (φ : A → S) (l : ℕ) (K : Subgroup Aˣ) (m : ℕ) : Set S :=
  {x | ∃ (X : A) (k : Aˣ), k ∈ K ∧ (k : A) = 1 + (l : A) ^ m * X ∧ φ X = x}

variable {S : Type*} {φ : A → S} {l : ℕ}

theorem grSet_mono_succ (hφ : ∀ X Y : A, φ X = φ Y ↔ ∃ Z, X = Y + (l : A) * Z) (K : Subgroup Aˣ) {m : ℕ}
    (hm : 2 ≤ m) : grSet φ l K m ⊆ grSet φ l K (m + 1) := by
  rintro x ⟨X, k, hk, hkX, rfl⟩
  obtain ⟨Z, hZ⟩ := one_add_pow_mul_pow l m hm X
  exact ⟨X + (l : A) * Z, k ^ l, K.pow_mem hk l, by rw [Units.val_pow_eq_pow_val, hkX, hZ], (hφ _ _).2 ⟨Z, rfl⟩⟩

/-- The chain `grSet φ l K m` is constant from some `m0 ≥ 2` on. -/
theorem exists_grSet_const [Finite S] (hφ : ∀ X Y : A, φ X = φ Y ↔ ∃ Z, X = Y + (l : A) * Z) (K : Subgroup Aˣ) :
    ∃ m0, 2 ≤ m0 ∧ ∀ m, m0 ≤ m → grSet φ l K m = grSet φ l K m0 := by
  obtain ⟨a, ha⟩ := WellFoundedGT.monotone_chain_condition
    ⟨fun m => grSet φ l K (m + 2), monotone_nat_of_le_succ fun m => grSet_mono_succ hφ K (Nat.le_add_left 2 m)⟩
  refine ⟨a + 2, Nat.le_add_left 2 a, fun m hm => ?_⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := ha (a + c) (Nat.le_add_right a c)
  have e : a + 2 + c = a + c + 2 := by omega
  rw [e]
  exact h.symm

/-- **Pink's lemma.** If `A / lA` is finite and `K ≤ Aˣ`, there is `d` such that any `H ≤ K` with the same image as `K`
modulo `l ^ d` has the same image as `K` modulo `l ^ n` for every `n`. -/
theorem pink [Finite S] (hφ : ∀ X Y : A, φ X = φ Y ↔ ∃ Z, X = Y + (l : A) * Z) (K : Subgroup Aˣ) :
    ∃ d, ∀ H : Subgroup Aˣ, H ≤ K → (∀ k ∈ K, ∃ h ∈ H, ∃ Z : A, (k : A) = h + (l : A) ^ d * Z) →
      ∀ n, ∀ k ∈ K, ∃ h ∈ H, ∃ Z : A, (k : A) = h + (l : A) ^ n * Z := by
  obtain ⟨m0, hm0, hc⟩ := exists_grSet_const hφ K
  refine ⟨m0 + 1, fun H hHK hd => ?_⟩
  -- `H` has the same graded pieces as `K` from `m0` on
  have key : ∀ m, m0 ≤ m → grSet φ l K m ⊆ grSet φ l H m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rintro x ⟨X, k, hk, hkX, rfl⟩
      obtain ⟨h, hh, Z, hZ⟩ := hd k hk
      refine ⟨X - (l : A) * Z, h, hh, ?_, (hφ _ _).2 ⟨-Z, by rw [mul_neg, sub_eq_add_neg]⟩⟩
      rw [mul_sub, ← mul_assoc, ← pow_succ, ← add_sub_assoc, ← hkX, hZ, add_sub_cancel_right]
    | succ m hm ih =>
      rw [hc (m + 1) (hm.trans (Nat.le_succ m)), ← hc m hm]
      exact ih.trans (grSet_mono_succ hφ H (hm0.trans hm))
  intro n
  rcases le_total n (m0 + 1) with hn | hn
  · intro k hk
    obtain ⟨h, hh, Z, hZ⟩ := hd k hk
    refine ⟨h, hh, (l : A) ^ (m0 + 1 - n) * Z, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn, hZ]
  · induction n, hn using Nat.le_induction with
    | base => exact hd
    | succ n hn ih =>
      intro k hk
      obtain ⟨h, hh, Z, hZ⟩ := ih k hk
      have hmem : φ ((h⁻¹ : Aˣ) * Z) ∈ grSet φ l K n := by
        refine ⟨_, h⁻¹ * k, K.mul_mem (K.inv_mem (hHK hh)) hk, ?_, rfl⟩
        rw [Units.val_mul, hZ, mul_add, Units.inv_mul, ← mul_assoc, ← mul_assoc,
          ((Nat.cast_commute l ((h⁻¹ : Aˣ) : A)).pow_left n).eq]
      obtain ⟨Z', h', hh', hZ', hφ'⟩ := key n ((Nat.le_succ m0).trans hn) hmem
      obtain ⟨W, hW⟩ := (hφ _ _).1 hφ'.symm
      refine ⟨h * h', H.mul_mem hh hh', (h : A) * W, ?_⟩
      have hZ2 : Z = h * (Z' + (l : A) * W) := by rw [← hW, Units.mul_inv_cancel_left]
      have hcn : (h : A) * (l : A) ^ n = (l : A) ^ n * h := ((Nat.cast_commute l (h : A)).pow_left n).eq.symm
      have hcl : (h : A) * (l : A) = (l : A) * h := (Nat.cast_commute l (h : A)).eq.symm
      have e1 : (h : A) * (1 + (l : A) ^ n * Z') = h + (l : A) ^ n * (h * Z') := by
        rw [mul_add, mul_one, ← mul_assoc, hcn, mul_assoc]
      have e2 : (l : A) ^ (n + 1) * ((h : A) * W) = (l : A) ^ n * (h * ((l : A) * W)) := by
        rw [pow_succ, mul_assoc, ← mul_assoc (l : A), ← hcl, mul_assoc]
      rw [hZ, Units.val_mul, hZ', e1, e2, hZ2, mul_add (h : A), mul_add, add_assoc]

end Pink

section Level

variable {l : ℕ} [Fact l.Prime]

/-- multiples of `l ^ n` in a finite `ℤ_l`-subalgebra: a compact set -/
theorem isCompact_lpow {B : Type} [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [Algebra ℤ_[l] B]
    [ContinuousSMul ℤ_[l] B] (A : Subalgebra ℤ_[l] B) (hA : A.toSubmodule.FG) (n : ℕ) :
    IsCompact {x : B | ∃ a ∈ A, x = (l : B) ^ n * a} := by
  have hc : IsCompact (A : Set B) := Submodule.isCompact_of_fg hA
  have h := hc.image (continuous_const_mul ((l : B) ^ n))
  convert h using 1
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

/-- `A / l ^ n A` is finite. -/
theorem finite_quot {A : Type} [Ring A] [Algebra ℤ_[l] A] [Module.Finite ℤ_[l] A] (n : ℕ) :
    Finite (A ⧸ Ideal.span {(l : A) ^ n}) := by
  have hR : Finite (ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ n}) := by
    rw [← PadicInt.ker_toZModPow]
    have : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
    exact Finite.of_injective _ (RingHom.kerLift_injective (PadicInt.toZModPow (p := l) n))
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' ℤ_[l] A
  let q : (Fin m → ℤ_[l]) → A ⧸ Ideal.span {(l : A) ^ n} := fun v => Submodule.Quotient.mk (f v)
  have hq : Function.Surjective q := (Submodule.Quotient.mk_surjective _).comp hf
  let s : (Fin m → ℤ_[l] ⧸ Ideal.span {(l : ℤ_[l]) ^ n}) → (Fin m → ℤ_[l]) := fun v i => (v i).out
  refine Finite.of_surjective (fun v => q (s v)) fun x => ?_
  obtain ⟨v, rfl⟩ := hq x
  refine ⟨fun i => Ideal.Quotient.mk _ (v i), ?_⟩
  refine (Submodule.Quotient.eq _).2 ?_
  have h : ∀ i, ∃ c, s (fun i => Ideal.Quotient.mk (Ideal.span {(l : ℤ_[l]) ^ n}) (v i)) i - v i = (l : ℤ_[l]) ^ n * c := by
    intro i
    have : Ideal.Quotient.mk (Ideal.span {(l : ℤ_[l]) ^ n})
        (s (fun i => Ideal.Quotient.mk (Ideal.span {(l : ℤ_[l]) ^ n}) (v i)) i) = Ideal.Quotient.mk _ (v i) :=
      Quotient.out_eq _
    exact Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 this) |>.imp fun c hc => by rw [← hc, mul_comm]
  choose c hc using h
  have e : s (fun i => Ideal.Quotient.mk (Ideal.span {(l : ℤ_[l]) ^ n}) (v i)) - v = (l : ℤ_[l]) ^ n • c := by
    ext i; exact hc i
  rw [← map_sub, e, map_smul]
  refine Ideal.mem_span_singleton'.2 ⟨f c, ?_⟩
  rw [Algebra.smul_def, map_pow, map_natCast, ((Nat.cast_commute l (f c)).pow_left n).eq]

/-- A compact group of units of a finite-dimensional `ℚ_l`-algebra lies in a finite `ℤ_l`-subalgebra. -/
theorem exists_finite_subalgebra {B : Type} [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    [Algebra ℚ_[l] B] [ContinuousSMul ℚ_[l] B] [FiniteDimensional ℚ_[l] B] [Algebra ℤ_[l] B]
    (hs : ∀ (a : ℤ_[l]) (b : B), a • b = (a : ℚ_[l]) • b) (M : Submonoid B) (hM : IsCompact (M : Set B)) :
    ∃ A : Subalgebra ℤ_[l] B, A.toSubmodule.FG ∧ ∀ x ∈ M, x ∈ A := by
  refine ⟨Algebra.adjoin ℤ_[l] (M : Set B), ?_, fun x hx => Algebra.subset_adjoin hx⟩
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
  let b := Module.finBasis ℚ_[l] B
  let f : B →ₗ[ℚ_[l]] (Fin (Module.finrank ℚ_[l] B) → ℚ_[l]) := b.equivFun.toLinearMap
  have hf : Continuous f := LinearMap.continuous_of_finiteDimensional f
  obtain ⟨C, hC⟩ := (hM.image hf).isBounded.exists_norm_le
  have hl1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C hl1
  have hl0 : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hL : (Submodule.span ℤ_[l] (Set.range fun i => ((l : ℚ_[l]) ^ m)⁻¹ • b i)).FG :=
    Submodule.fg_span (Set.finite_range _)
  have hle : Submodule.span ℤ_[l] (M : Set B) ≤ Submodule.span ℤ_[l] (Set.range fun i => ((l : ℚ_[l]) ^ m)⁻¹ • b i) := by
    rw [Submodule.span_le]
    intro x hx
    have hx' : ‖f x‖ ≤ C := hC _ ⟨x, hx, rfl⟩
    have hn : ∀ i, ‖(l : ℚ_[l]) ^ m * f x i‖ ≤ 1 := by
      intro i
      have h1 : ‖f x i‖ ≤ (l : ℝ) ^ m := ((norm_le_pi_norm (f x) i).trans hx').trans hm.le
      rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
      have h2 : (0 : ℝ) < (l : ℝ) ^ m := by positivity
      rw [inv_mul_le_iff₀ h2, mul_one]
      exact h1
    let c : Fin (Module.finrank ℚ_[l] B) → ℤ_[l] := fun i => ⟨(l : ℚ_[l]) ^ m * f x i, hn i⟩
    have e : x = ∑ i, c i • (((l : ℚ_[l]) ^ m)⁻¹ • b i) := by
      conv_lhs => rw [← b.sum_equivFun x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs, smul_smul]
      congr 1
      show b.equivFun x i = (l : ℚ_[l]) ^ m * b.equivFun x i * ((l : ℚ_[l]) ^ m)⁻¹
      field_simp
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : IsNoetherian ℤ_[l] (Submodule.span ℤ_[l] (Set.range fun i => ((l : ℚ_[l]) ^ m)⁻¹ • b i)) :=
    isNoetherian_of_fg_of_noetherian _ hL
  exact Submodule.FG.of_le hL hle

open Filter Topology in
/-- `l ^ n` tends to `0` uniformly on compact sets. -/
theorem tendsto_lpow_mul {B : Type} [Ring B] [TopologicalSpace B] [Algebra ℤ_[l] B] [ContinuousSMul ℤ_[l] B]
    {S : Set B} (hS : IsCompact S) (Z : ℕ → B) (hZ : ∀ n, Z n ∈ S) :
    Tendsto (fun n => (l : B) ^ n * Z n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => (l : ℤ_[l]) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt))
  have e : ∀ n, (l : B) ^ n * Z n = (l : ℤ_[l]) ^ n • Z n := fun n => by
    rw [Algebra.smul_def, map_pow, map_natCast]
  simp only [e]
  rw [tendsto_nhds]
  intro U hU h0
  have hV : IsOpen ((fun x : ℤ_[l] × B => x.1 • x.2) ⁻¹' U) := hU.preimage continuous_smul
  obtain ⟨u, v, hu, -, h0u, hSv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℤ_[l]))) hS hV (by
    rintro ⟨a, b⟩ ⟨ha, -⟩
    have ha' : a = 0 := ha
    change a • b ∈ U
    rw [ha', zero_smul]
    exact h0)
  filter_upwards [hl (hu.mem_nhds (h0u rfl))] with n hn
  have h := huv (Set.mk_mem_prod (show (l : ℤ_[l]) ^ n ∈ u from hn) (hSv (hZ n)))
  exact h

/-- The image of a compact group `K` in the units of a finite-dimensional `ℚ_l`-algebra is seen at a finite level. -/
theorem exists_level {B : Type} [Ring B] [TopologicalSpace B] [IsTopologicalRing B] [T2Space B]
    [Algebra ℚ_[l] B] [ContinuousSMul ℚ_[l] B] [FiniteDimensional ℚ_[l] B]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (ρ : G →* Bˣ) (hρ : Continuous ρ) (K : Subgroup G) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), IsOpen (φ.ker : Set G) ∧
      ∀ H : Subgroup G, IsCompact (H : Set G) → H ≤ K → H.map φ = K.map φ → H.map ρ = K.map ρ := by
  let _ : Algebra ℤ_[l] B := Algebra.compHom B (algebraMap ℤ_[l] ℚ_[l])
  have hs : ∀ (a : ℤ_[l]) (b : B), a • b = (a : ℚ_[l]) • b := fun _ _ => rfl
  have : ContinuousSMul ℤ_[l] B := ⟨by
    have h : Continuous fun x : ℤ_[l] × B => ((x.1 : ℚ_[l]), x.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (continuous_smul (M := ℚ_[l]) (X := B)).comp h⟩
  have hρB : Continuous fun g => ((ρ g : Bˣ) : B) := Units.continuous_val.comp hρ
  obtain ⟨A, hA, hMA⟩ := exists_finite_subalgebra (l := l) hs (MonoidHom.mrange ((Units.coeHom B).comp ρ)) (by
    rw [MonoidHom.coe_mrange]
    exact isCompact_range hρB)
  have : Module.Finite ℤ_[l] A := Module.Finite.iff_fg.2 hA
  let ρ₀ : G →* A :=
    { toFun := fun g => ⟨ρ g, hMA _ ⟨g, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  let ρ' : G →* Aˣ := MonoidHom.toHomUnits ρ₀
  have hρ' : ∀ g, (((ρ' g : Aˣ) : A) : B) = ρ g := fun _ => rfl
  have hcast : ∀ n : ℕ, (((l : A) ^ n : A) : B) = (l : B) ^ n := fun n => by push_cast; rfl
  have hS : Finite (A ⧸ Ideal.span {(l : A)}) := by
    have := finite_quot (l := l) (A := A) 1
    rwa [pow_one] at this
  have hmem : ∀ (n : ℕ) (X : A), X ∈ Ideal.span {(l : A) ^ n} ↔ ∃ Z, X = (l : A) ^ n * Z := fun n X => by
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, ((Nat.cast_commute l a).pow_left n).eq.symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, ((Nat.cast_commute l a).pow_left n).eq.symm⟩
  obtain ⟨n0, hn0⟩ := pink (A := A) (l := l) (S := A ⧸ Ideal.span {(l : A)})
    (φ := fun X => (Submodule.Quotient.mk X : A ⧸ Ideal.span {(l : A)})) (fun X Y => by
      have h := hmem 1 (X - Y)
      rw [pow_one] at h
      refine (Submodule.Quotient.eq _).trans (h.trans ⟨?_, ?_⟩)
      · rintro ⟨Z, hZ⟩; exact ⟨Z, by rw [← hZ]; abel⟩
      · rintro ⟨Z, hZ⟩; exact ⟨Z, by rw [hZ]; abel⟩) (K.map ρ')
  have : (Ideal.span {(l : A) ^ n0}).IsTwoSided := ⟨fun {a} b ha => by
    obtain ⟨Z, rfl⟩ := (hmem n0 _).1 ha
    exact (hmem n0 _).2 ⟨Z * b, mul_assoc _ _ _⟩⟩
  have : Finite (A ⧸ Ideal.span {(l : A) ^ n0}) := finite_quot (l := l) n0
  let φ : G →* (A ⧸ Ideal.span {(l : A) ^ n0})ˣ :=
    (Units.map (Ideal.Quotient.mk (Ideal.span {(l : A) ^ n0}) : A →* A ⧸ Ideal.span {(l : A) ^ n0})).comp ρ'
  have hφ : ∀ g g', φ g = φ g' ↔ ∃ Z : A, (ρ' g : A) = ρ' g' + (l : A) ^ n0 * Z := fun g g' => by
    rw [Units.ext_iff]
    refine (Ideal.Quotient.eq (I := Ideal.span {(l : A) ^ n0}) (x := (ρ' g : A)) (y := (ρ' g' : A))).trans ?_
    rw [hmem]
    constructor
    · rintro ⟨Z, hZ⟩; exact ⟨Z, by rw [← hZ]; abel⟩
    · rintro ⟨Z, hZ⟩; exact ⟨Z, by rw [hZ]; abel⟩
  refine ⟨_, inferInstance, inferInstance, φ, ?_, fun H hH hHK hφH => ?_⟩
  · have hcl : IsClosed (φ.ker : Set G) := by
      have h1 : IsClosed {x : B | ∃ a ∈ A, x = (l : B) ^ n0 * a} := (isCompact_lpow A hA n0).isClosed
      have h2 : Continuous fun g => ((ρ g : Bˣ) : B) - 1 := hρB.sub continuous_const
      convert h1.preimage h2 using 1
      ext g
      rw [SetLike.mem_coe, MonoidHom.mem_ker, ← map_one φ, hφ]
      constructor
      · rintro ⟨Z, hZ⟩
        refine ⟨Z, Z.2, ?_⟩
        have := congrArg (Subtype.val : A → B) hZ
        rw [map_one] at this
        change ((ρ g : Bˣ) : B) = 1 + (((l : A) ^ n0 : A) : B) * Z at this
        change ((ρ g : Bˣ) : B) - 1 = _
        rw [this, hcast, add_sub_cancel_left]
      · rintro ⟨a, ha, h⟩
        have h' : ((ρ g : Bˣ) : B) - 1 = (l : B) ^ n0 * a := h
        refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
        rw [map_one]
        change ((ρ g : Bˣ) : B) = 1 + (((l : A) ^ n0 : A) : B) * a
        rw [hcast, ← h', add_sub_cancel]
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl
  · refine le_antisymm (Subgroup.map_mono hHK) ?_
    rintro _ ⟨k, hk, rfl⟩
    have h1 := hn0 (H.map ρ') (Subgroup.map_mono hHK) (by
      rintro _ ⟨k, hk, rfl⟩
      obtain ⟨h, hh, e⟩ : φ k ∈ H.map φ := by rw [hφH]; exact ⟨k, hk, rfl⟩
      exact ⟨ρ' h, ⟨h, hh, rfl⟩, (hφ k h).1 e.symm⟩)
    have h2 : ∀ n : ℕ, ∃ h ∈ H, ∃ Z : A, ((ρ k : Bˣ) : B) = ρ h + (l : B) ^ n * Z := fun n => by
      obtain ⟨_, ⟨h, hh, rfl⟩, Z, hZ⟩ := h1 n (ρ' k) ⟨k, hk, rfl⟩
      refine ⟨h, hh, Z, ?_⟩
      have := congrArg (Subtype.val : A → B) hZ
      change ((ρ k : Bˣ) : B) = ρ h + (((l : A) ^ n : A) : B) * Z at this
      rwa [hcast] at this
    choose h hh Z hZ using h2
    have hlim := tendsto_lpow_mul (l := l) (Submodule.isCompact_of_fg hA) (fun n => ((Z n : A) : B)) (fun n => (Z n).2)
    have hlim2 : Filter.Tendsto (fun n => ((ρ (h n) : Bˣ) : B)) Filter.atTop (nhds (ρ k : B)) := by
      have := (tendsto_const_nhds (x := ((ρ k : Bˣ) : B))).sub hlim
      rw [sub_zero] at this
      refine this.congr fun n => ?_
      rw [hZ n, add_sub_cancel_right]
    obtain ⟨g, hg, e⟩ := (hH.image hρB).isClosed.mem_of_tendsto hlim2 (Filter.Eventually.of_forall fun n => ⟨h n, hh n, rfl⟩)
    exact ⟨g, hg, Units.ext e⟩

end Level

section Geo

open RamanujanPetersson RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)

/-- Stabilizers are open: they contain `Gal(K_U/K(x))` with `K(x)/K` finite. -/
theorem fixElt_isOpen (x : maxUnram A K) : IsOpen (fixElt A K x : Set (Pi1 A K)) := by
  have hx : IsIntegral K x := (Algebra.IsSeparable.isSeparable K x).isIntegral
  have : FiniteDimensional K (IntermediateField.adjoin K {x}) := IntermediateField.adjoin.finiteDimensional hx
  refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin K {x}).fixingSubgroup) ?_
    (IntermediateField.fixingSubgroup_isOpen _)
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact hσ x (IntermediateField.subset_adjoin K {x} (Set.mem_singleton x))

theorem pi1geo_isClosed : IsClosed (pi1geo A K q : Set (Pi1 A K)) := by
  have h : (pi1geo A K q : Set (Pi1 A K)) =
      ⋂ (x : maxUnram A K) (_ : IsConst q x), (fixElt A K x : Set (Pi1 A K)) := by
    ext σ
    simp only [Set.mem_iInter, SetLike.mem_coe]
    rfl
  rw [h]
  exact isClosed_iInter fun x => isClosed_iInter fun _ => Subgroup.isClosed_of_isOpen _ (fixElt_isOpen A K x)

end Geo

end SFBAux

theorem solution
    (p : ℕ) [Fact p.Prime] (Fq : Type) [Field Fq] [Fintype Fq] [CharP Fq p]
    (l : ℕ) [Fact l.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] (d : ℕ)
    (ρ : Pi1 Fq[X][X] (FractionRing Fq[X][X]) →* GL (Fin d) E) (hρ : Continuous ρ) :
    ∃ r₀ N : ℕ, 0 < N ∧ ∀ r : ℕ, r₀ ≤ r → N ∣ r →
      ∃ (w : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X] →+*
          proChart (BCn Fq r) (LCn Fq r) (BCn Fq r))
        (i : Pi1 (BCn Fq r) (LCn Fq r) →* Pi1 Fq[X][X] (FractionRing Fq[X][X])),
        (∀ a : Fq[X][X], w (algebraMap Fq[X][X] _ a) =
          Algebra.ofId (BCn Fq r) _ (Ideal.Quotient.mk (Ideal.span {FCn Fq r}) a)) ∧
        (∀ (σ : Pi1 (BCn Fq r) (LCn Fq r)) (b : proChart Fq[X][X] (FractionRing Fq[X][X]) Fq[X][X]),
          w (i σ • b) = σ • w b) ∧
        (pi1geo (BCn Fq r) (LCn Fq r) p).map (ρ.comp i) =
          (pi1geo Fq[X][X] (FractionRing Fq[X][X]) p).map ρ := by
  obtain ⟨n, -, hq⟩ := FiniteField.card Fq p
  have hcF : CharP (FractionRing Fq[X][X]) p := 
    charP_of_injective_algebraMap (algebraMap Fq (FractionRing Fq[X][X])).injective p
  obtain ⟨Q, hQ, hQf, φ, hφ, hlev⟩ := SFBAux.exists_level (l := l) (B := Matrix (Fin d) (Fin d) E) ρ hρ
    (pi1geo Fq[X][X] (FractionRing Fq[X][X]) (p ^ (n : ℕ)))
  obtain ⟨r0, N, hN, h⟩ :=
    RamanujanPetersson.SpaceFillA.spaceFill_geo_eq_closure p (Fq := Fq) n.pos hq φ hφ
  refine ⟨r0 + 1, N, hN, fun r hr hNr => ?_⟩
  have hr0 : 0 < r := by omega
  have h1 := h r hr0 (by omega) hNr
  refine ⟨wC Fq hr0, RamanujanPetersson.EtArithB3.iStar (wC Fq hr0) (hwC Fq hr0), hwC Fq hr0,
    RamanujanPetersson.EtArithB3.iStar_spec (wC Fq hr0) (hwC Fq hr0), ?_⟩
  rw [← RamanujanPetersson.Lefschetz.pi1geo_pow (BCn Fq r) (LCn Fq r) p n.pos,
    ← RamanujanPetersson.Lefschetz.pi1geo_pow Fq[X][X] (FractionRing Fq[X][X]) p n.pos, ← Subgroup.map_map]
  rw [← Subgroup.map_map] at h1
  refine hlev _ ?_ ?_ h1
  · rw [Subgroup.coe_map]
    exact (SFBAux.pi1geo_isClosed (BCn Fq r) (LCn Fq r) _).isCompact.image
      (RamanujanPetersson.EtArithB3.continuous_iStar (wC Fq hr0) (hwC Fq hr0))
  · rintro _ ⟨σ, hσ, rfl⟩
    exact RamanujanPetersson.EtArithB3.iStar_mem_pi1geo (wC Fq hr0) (hwC Fq hr0) n.pos hσ
