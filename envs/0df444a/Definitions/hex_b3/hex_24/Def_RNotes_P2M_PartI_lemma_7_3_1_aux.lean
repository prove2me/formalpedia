-- Prove2me | Definitions.hex_b3.hex_24.Def_RNotes_P2M_PartI_lemma_7_3_1_aux
-- name    : RNotes_P2M_PartI_lemma_7_3_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-08T23:11:40.207044+00:00
-- url     : https://prove2.me/theorems/b324c2cf-27b5-5b0e-a0f4-f1473ac87299
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_7_3_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_7_3_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 81 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_7_3_1_aux of the rnote repository at a2ae6367.

import Mathlib
import Definitions.hex_7a.hex_45.Def_RamanujanLostNotebook_PartI_ch07_ch07Character
import Definitions.hex_32.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Gauss
import Definitions.hex_6f.hex_53.Def_RamanujanLostNotebook_PartI_ch07_ch07LTerm
import Definitions.hex_c3.hex_00.Def_RamanujanLostNotebook_PartI_ch07_ch07Moment
import Definitions.hex_38.hex_3e.Def_RamanujanLostNotebook_PartI_ch07_ch07Primitive
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.Fourier.ZMod

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliary machinery for Lemma 7.3.1 (odd-character L-values)

General-prime Gauss-sum / Bernoulli-polynomial computation for real primitive odd
Dirichlet characters.  No `# Prove2Me node` header: this is a helper file imported by
`lemma_7_3_1_s1`, `_s3`, `_s5`, `_s7`.
-/
namespace RNotes.P2M.PartI.Lemma731

open RamanujanLostNotebook.PartI
open Filter Topology
open scoped BigOperators

variable {k : ℕ} {χ : ℕ → ℝ}

/-- A `k`-periodic function is constant on residue classes, shifted by multiples of `k`. -/
lemma periodic_add_mul (hper : ∀ n, χ (n + k) = χ n) (n t : ℕ) :
    χ (n + k * t) = χ n := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.mul_succ, ← add_assoc, hper, ih]

/-- A `k`-periodic function depends only on `n % k`. -/
lemma periodic_eq_mod (hper : ∀ n, χ (n + k) = χ n) (n : ℕ) :
    χ n = χ (n % k) := by
  conv_lhs => rw [← Nat.mod_add_div n k]
  exact periodic_add_mul hper (n % k) (n / k)

/-- A `k`-periodic function is constant on `MOD k` classes. -/
lemma periodic_eq_of_modEq (hper : ∀ n, χ (n + k) = χ n) {a b : ℕ}
    (h : a ≡ b [MOD k]) : χ a = χ b := by
  rw [periodic_eq_mod hper a, periodic_eq_mod hper b, h]

/-- The character viewed as a function of `ZMod k` is multiplicative on representatives. -/
lemma ch07_mul_rep (hchar : ch07Character k χ) {a b : ℕ}
    (hcop : Nat.gcd (a * b) k = 1) :
    χ ((a * b) % k) = χ (a % k) * χ (b % k) := by
  rw [← periodic_eq_mod hchar.2.2.1 (a * b), ← periodic_eq_mod hchar.2.2.1 a,
    ← periodic_eq_mod hchar.2.2.1 b]
  exact hchar.2.2.2.1 a b

/-- The `k`-periodic multiplicative function `χ` defines a monoid hom on `ZMod k`. -/
noncomputable def ch07ToMonoidHom (hk : 3 ≤ k) (hchar : ch07Character k χ) :
    ZMod k →* ℂ :=
  letI : NeZero k := ⟨by omega⟩
  { toFun := fun a => (χ a.val : ℝ)
    map_one' := by
      have h1 : ((1 : ZMod k).val) = 1 := by
        rw [ZMod.val_one_eq_one_mod k]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, hchar.2.1]
      norm_num
    map_mul' := by
      intro a b
      have hmod : (a * b).val ≡ a.val * b.val [MOD k] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp only [ZMod.natCast_zmod_val, Nat.cast_mul]
      rw [periodic_eq_of_modEq hchar.2.2.1 hmod, hchar.2.2.2.1]
      push_cast
      rfl }

/-- The real character viewed as a Dirichlet character of level `k`. -/
noncomputable def ch07ToDirichlet (hk : 3 ≤ k) (hchar : ch07Character k χ) :
    DirichletCharacter ℂ k :=
  MulChar.ofUnitHom (Units.map (ch07ToMonoidHom hk hchar))

/-- On every residue, the Dirichlet character agrees with the real character. -/
lemma ch07ToDirichlet_apply_val (hk : 3 ≤ k) (hchar : ch07Character k χ) (a : ZMod k) :
    ch07ToDirichlet hk hchar a = (χ a.val : ℂ) := by
  haveI : NeZero k := ⟨by omega⟩
  by_cases h : IsUnit a
  · have h1 : ch07ToDirichlet hk hchar a = ch07ToMonoidHom hk hchar h.unit := by
      have hcoe := MulChar.ofUnitHom_coe (Units.map (ch07ToMonoidHom hk hchar)) h.unit
      rw [h.unit_spec] at hcoe
      simpa [ch07ToDirichlet] using hcoe
    rw [h1]
    rfl
  · have hnot : ¬ Nat.Coprime a.val k := by
      intro hc
      exact h (by rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]; exact hc)
    have hgcd : Nat.gcd a.val k ≠ 1 := fun hg => hnot (Nat.coprime_iff_gcd_eq_one.mpr hg)
    have hzero : χ a.val = 0 := (hchar.2.2.2.2.1 a.val).mpr hgcd
    rw [ch07ToDirichlet, MulChar.map_nonunit _ h, hzero]
    simp

/-- On natural numbers, the Dirichlet character is the periodic extension of `χ`. -/
lemma ch07ToDirichlet_apply_nat (hk : 3 ≤ k) (hchar : ch07Character k χ) (n : ℕ) :
    ch07ToDirichlet hk hchar (n : ZMod k) = (χ (n % k) : ℂ) := by
  rw [ch07ToDirichlet_apply_val, ZMod.val_natCast]

/-- A primitive real character gives a primitive Dirichlet character. -/
lemma ch07ToDirichlet_primitive (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    DirichletCharacter.IsPrimitive (ch07ToDirichlet hk hprim.1) := by
  haveI : NeZero k := ⟨by omega⟩
  let ψ : DirichletCharacter ℂ k := ch07ToDirichlet hk hprim.1
  have hψval : ∀ a : ZMod k, ψ a = (χ a.val : ℂ) := ch07ToDirichlet_apply_val hk hprim.1
  have hψne : ψ ≠ 1 := by
    intro h1
    obtain ⟨n, hcop, hn⟩ := hprim.2.1
    have hunit : IsUnit (n : ZMod k) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.coprime_iff_gcd_eq_one.mpr hcop
    have hcongr := DFunLike.congr_fun h1 (n : ZMod k)
    rw [hψval, ZMod.val_natCast, MulChar.one_apply hunit] at hcongr
    have hper : χ (n % k) = χ n := (periodic_eq_mod hprim.1.2.2.1 n).symm
    rw [hper, hn] at hcongr
    exact (by norm_num : ((-1 : ℝ) : ℂ) ≠ 1) hcongr
  rw [DirichletCharacter.isPrimitive_def]
  have hle : DirichletCharacter.conductor ψ ≤ k :=
    Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level ψ)
  have hge : k ≤ DirichletCharacter.conductor ψ := by
    by_contra hlt
    push Not at hlt
    let d := DirichletCharacter.conductor ψ
    have hmem : d ∈ DirichletCharacter.conductorSet ψ :=
      DirichletCharacter.conductor_mem_conductorSet ψ
    have hdvd : d ∣ k := DirichletCharacter.conductor_dvd_level ψ
    have hdne : d ≠ 0 := DirichletCharacter.conductor_ne_zero ψ
    have hdpos : 0 < d := Nat.pos_of_ne_zero hdne
    have hdlt : d < k := hlt
    have hfact : DirichletCharacter.FactorsThrough ψ d := hmem
    rcases lt_or_ge d 2 with hd2 | hd2
    · have hd1 : d = 1 := by omega
      rw [hd1] at hfact
      exact hψne ((DirichletCharacter.factorsThrough_one_iff (χ := ψ)).mp hfact)
    · -- main case: `2 ≤ d < k`
      let χ₀ : DirichletCharacter ℂ d := hfact.χ₀
      have hchange : ψ = DirichletCharacter.changeLevel hfact.dvd χ₀ := hfact.eq_changeLevel
      -- `χ₀` is real-valued, and its value on a unit is a value of `χ` on a lift.
      have hχ₀lift : ∀ u : (ZMod d)ˣ, ∃ U : (ZMod k)ˣ,
          χ₀ (u : ZMod d) = (χ ((U : ZMod k).val) : ℂ) := by
        intro u
        obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective hfact.dvd u
        refine ⟨U, ?_⟩
        have hu : (u : ZMod d) = ((ZMod.unitsMap hfact.dvd U : (ZMod d)ˣ) : ZMod d) := by rw [hU]
        rw [hu, ZMod.unitsMap_val]
        rw [← DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := χ₀) hfact.dvd U]
        rw [← hchange]
        exact hψval U
      have hχ₀real_all : ∀ n : ℕ, (χ₀ (n : ZMod d)).re = χ₀ (n : ZMod d) := by
        intro n
        by_cases hn : IsUnit (n : ZMod d)
        · obtain ⟨U, hU⟩ := hχ₀lift hn.unit
          rw [← hn.unit_spec, hU]
          simp
        · rw [MulChar.map_nonunit _ hn]
          simp
      let ψ₀ : ℕ → ℝ := fun n => (χ₀ (n : ZMod d)).re
      have hψ₀eq : ∀ n : ℕ, χ₀ (n : ZMod d) = (ψ₀ n : ℂ) := by
        intro n
        rw [hχ₀real_all n]
      have hchar₀ : ch07Character d ψ₀ := by
        refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
        · simp [ψ₀]
        · intro n
          simp [ψ₀]
        · intro m n
          have hmul : χ₀ ((m * n : ℕ) : ZMod d) = χ₀ (m : ZMod d) * χ₀ (n : ZMod d) := by
            rw [Nat.cast_mul, map_mul]
          simp only [ψ₀]
          rw [hmul, hψ₀eq m, hψ₀eq n]
          simp
        · intro n
          have hz : ψ₀ n = 0 ↔ χ₀ (n : ZMod d) = 0 := by
            rw [hψ₀eq n, Complex.ofReal_eq_zero]
          rw [hz, MulChar.apply_eq_zero_iff, ZMod.isUnit_iff_coprime]
        · intro n
          by_cases hn : IsUnit (n : ZMod d)
          · obtain ⟨U, hU⟩ := hχ₀lift hn.unit
            have hval : ψ₀ n = χ ((U : ZMod k).val) := by
              simp only [ψ₀]
              rw [← hn.unit_spec, hU]
              simp
            rw [hval]
            exact hprim.1.2.2.2.2.2 ((U : ZMod k).val)
          · have hz : χ₀ (n : ZMod d) = 0 := MulChar.map_nonunit _ hn
            have hzero : ψ₀ n = 0 := by simp only [ψ₀]; rw [hz]; simp
            rw [hzero]
            exact Or.inr (Or.inl rfl)
      have hmatch : ∀ n, Nat.gcd n k = 1 → ψ₀ n = χ n := by
        intro n hcop
        have hcop' : Nat.Coprime n k := Nat.coprime_iff_gcd_eq_one.mpr hcop
        have hcopd : Nat.Coprime n d := hcop'.of_dvd_right hfact.dvd
        have hunit : IsUnit (n : ZMod k) := (ZMod.isUnit_iff_coprime n k).mpr hcop'
        have hunitd : IsUnit (n : ZMod d) := (ZMod.isUnit_iff_coprime n d).mpr hcopd
        let u : (ZMod d)ˣ := hunitd.unit
        have hu : (u : ZMod d) = (n : ZMod d) := hunitd.unit_spec
        obtain ⟨U, hU⟩ := hχ₀lift u
        have hval : ψ₀ n = χ ((U : ZMod k).val) := by
          simp only [ψ₀]
          rw [← hu, hU]
          simp
        rw [hval]
        -- `U` and `n` have the same image mod `d`, hence the same `ψ`-value.
        have hmap : ZMod.unitsMap hfact.dvd hunit.unit = hunitd.unit := by
          apply Units.ext
          rw [ZMod.unitsMap_val, hunit.unit_spec, hunitd.unit_spec,
            ZMod.cast_natCast (R := ZMod d) hfact.dvd n]
        have hψn : ψ (n : ZMod k) = χ₀ (u : ZMod d) := by
          rw [← hunit.unit_spec, hchange,
            DirichletCharacter.changeLevel_eq_cast_of_dvd (χ := χ₀) hfact.dvd hunit.unit,
            ← ZMod.unitsMap_val hfact.dvd hunit.unit, hmap, hunitd.unit_spec]
        have hchain : ((χ ((U : ZMod k).val) : ℝ) : ℂ) = ((χ (n % k) : ℝ) : ℂ) := by
          rw [← hU, ← hψn, hψval, ZMod.val_natCast]
        have hχeq : χ ((U : ZMod k).val) = χ (n % k) := by
          exact_mod_cast hchain
        exact hχeq.trans (periodic_eq_mod hprim.1.2.2.1 n).symm
      exact hprim.2.2 d hfact.dvd (by omega) hdlt ⟨ψ₀, hchar₀, hmatch⟩
  exact le_antisymm hle hge

/-- Sums over `ZMod k` are sums over `range k`. -/
lemma sum_zmod_eq_sum_range [NeZero k] (f : ZMod k → ℂ) :
    (∑ a : ZMod k, f a) = ∑ r ∈ Finset.range k, f (r : ZMod k) := by
  refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_univ, Finset.mem_range]
    exact ZMod.val_lt a
  · intro a _ b _ hab
    exact ZMod.val_injective k hab
  · intro r hr
    exact ⟨(r : ZMod k), Finset.mem_univ _,
      by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]⟩
  · intro a _
    rw [ZMod.natCast_zmod_val]

/-- The Gauss sum of the associated Dirichlet character is `ch07Gauss`. -/
lemma gaussSum_ch07ToDirichlet [NeZero k] (hk : 3 ≤ k) (hchar : ch07Character k χ) :
    gaussSum (ch07ToDirichlet hk hchar) (ZMod.stdAddChar (N := k)) = ch07Gauss k χ := by
  rw [gaussSum, ch07Gauss, sum_zmod_eq_sum_range]
  have hterm : ∀ r ∈ Finset.range k,
      ch07ToDirichlet hk hchar (r : ZMod k) * ZMod.stdAddChar (r : ZMod k) =
        (χ r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (k : ℂ)) := by
    intro r hr
    rw [ch07ToDirichlet_apply_nat hk hchar r, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    rw [show (r : ZMod k) = ((r : ℤ) : ZMod k) by norm_num]
    rw [ZMod.stdAddChar_coe]
    norm_num
  rw [Finset.sum_congr rfl hterm]
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hzero : (0 : ℕ) ∉ Finset.Icc 1 (k - 1) := by
    intro h
    simp only [Finset.mem_Icc] at h
    omega
  rw [hrange, Finset.sum_insert hzero]
  have hχ0 : χ 0 = 0 := (hchar.2.2.2.2.1 0).mpr (by simp only [Nat.gcd_zero_left]; omega)
  rw [hχ0]
  norm_num

open scoped ZMod

/-- Fourier inversion for a primitive real character:
`k * χ(j) = G * Σ_m χ(m) e(-mj)`. -/
lemma dft_inv [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) (j : ZMod k) :
    (k : ℂ) * ch07ToDirichlet hk hprim.1 j =
      ch07Gauss k χ * ∑ m : ZMod k,
        ch07ToDirichlet hk hprim.1 m * ZMod.stdAddChar (-(m * j)) := by
  let ψ : DirichletCharacter ℂ k := ch07ToDirichlet hk hprim.1
  set G : ℂ := gaussSum ψ (ZMod.stdAddChar (N := k)) with hGdef
  have hG : G = ch07Gauss k χ := gaussSum_ch07ToDirichlet hk hprim.1
  have hprimψ : DirichletCharacter.IsPrimitive ψ := ch07ToDirichlet_primitive hk hprim
  have hψinv : ψ⁻¹ = ψ := by
    apply MulChar.ext'
    intro a
    have ha : ψ a = (χ (ZMod.val a) : ℂ) := ch07ToDirichlet_apply_val hk hprim.1 a
    rw [MulChar.inv_apply_eq_inv', ha]
    rcases hprim.1.2.2.2.2.2 (ZMod.val a) with h | h | h <;> rw [h] <;> norm_num
  have h1 : (k : ℂ) * ψ j = ZMod.dft (ZMod.dft ψ) (-j) := by
    rw [ZMod.dft_dft]
    simp
  have h2 : ZMod.dft ψ = fun m => ψ⁻¹ (-m) * G := by
    funext m
    rw [hGdef]
    exact DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum hprimψ m
  have h3 : ZMod.dft (fun m => ψ⁻¹ (-m) * G) (-j) =
      G * ∑ m : ZMod k, ψ m * ZMod.stdAddChar (-(m * j)) := by
    rw [ZMod.dft_apply]
    simp only [smul_eq_mul]
    rw [hψinv]
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => ?_)
    simp only [Equiv.neg_apply]
    rw [show -(x * -j) = -((-x) * j) by ring]
    ring
  rw [h1, h2, h3, hG]

/-- Conjugation of the standard additive character. -/
lemma star_stdAddChar [NeZero k] (x : ZMod k) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, Complex.star_def,
    ← Circle.coe_inv_eq_conj, ← AddChar.inv_apply', AddChar.inv_apply]

/-- The Gauss sum is purely imaginary and equals `-I` times the sine sum. -/
lemma dft_inv_sin [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (j : ZMod k) :
    ∑ m : ZMod k, ch07ToDirichlet hk hprim.1 m * ZMod.stdAddChar (-(m * j)) =
      -Complex.I * (∑ r ∈ Finset.range k,
        χ r * Real.sin (2 * Real.pi * r * (ZMod.val j) / k) : ℝ) := by
  let ψ : DirichletCharacter ℂ k := ch07ToDirichlet hk hprim.1
  set n : ℕ := ZMod.val j with hn
  set θ : ℕ → ℝ := fun r => 2 * Real.pi * r * n / k with hθ
  set S : ℂ := ∑ m : ZMod k, ψ m * ZMod.stdAddChar (-(m * j)) with hS
  set T : ℝ := ∑ r ∈ Finset.range k, χ r * Real.sin (θ r) with hT
  have hψodd : ψ.Odd := by
    rw [DirichletCharacter.Odd]
    rw [show ψ = ch07ToDirichlet hk hprim.1 from rfl]
    rw [ch07ToDirichlet_apply_val hk hprim.1]
    have hneg1 : (-1 : ZMod k) = ((k - 1 : ℕ) : ZMod k) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      simp
    rw [hneg1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact_mod_cast hodd
  have hψreal : ∀ m : ZMod k, star (ψ m) = ψ m := by
    intro m
    rw [show ψ m = (χ (ZMod.val m) : ℂ) by
      rw [show ψ = ch07ToDirichlet hk hprim.1 from rfl]
      exact ch07ToDirichlet_apply_val hk hprim.1 m]
    simp
  -- Reindex the `ZMod` sum to a sum over `range k` with complex exponentials.
  have hS_exp : S = ∑ r ∈ Finset.range k,
      (χ r : ℂ) * Complex.exp (((-θ r : ℝ) : ℂ) * Complex.I) := by
    rw [hS, sum_zmod_eq_sum_range]
    apply Finset.sum_congr rfl
    intro r hr
    have hψr : ψ (r : ZMod k) = (χ r : ℂ) := by
      rw [show ψ = ch07ToDirichlet hk hprim.1 from rfl]
      rw [ch07ToDirichlet_apply_nat hk hprim.1 r, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
    rw [hψr]
    congr 1
    rw [show ((r : ZMod k) * j) = ((r * n : ℕ) : ZMod k) by
      rw [← ZMod.natCast_zmod_val j, ← hn]
      push_cast
      ring]
    rw [show -(((r * n : ℕ) : ZMod k)) = ((-(r * n : ℤ) : ℤ) : ZMod k) by
      push_cast
      ring]
    rw [ZMod.stdAddChar_coe]
    congr 1
    simp only [θ]
    push_cast
    ring
  -- Conjugation: `star S = -S`.
  have hstarS : star S = -S := by
    rw [hS]
    simp only [star_sum, star_mul, hψreal, star_stdAddChar, neg_neg]
    have hreindex : (∑ m : ZMod k, ZMod.stdAddChar (m * j) * ψ m) =
        ∑ m : ZMod k, ZMod.stdAddChar ((-m) * j) * ψ (-m) :=
      (Equiv.sum_comp (Equiv.neg _) (fun m => ZMod.stdAddChar (m * j) * ψ m)).symm
    rw [hreindex]
    rw [show (∑ m : ZMod k, ZMod.stdAddChar ((-m) * j) * ψ (-m)) =
        ∑ m : ZMod k, -(ψ m * ZMod.stdAddChar (-(m * j))) by
      apply Finset.sum_congr rfl
      intro m _
      rw [DirichletCharacter.Odd.eval_neg ψ m hψodd, neg_mul]
      ring]
    rw [Finset.sum_neg_distrib]
  have hS_re : S.re = 0 := by
    have h := congrArg Complex.re hstarS
    rw [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
    linarith
  have hS_im : S.im = -T := by
    rw [hS_exp, Complex.im_sum, hT, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hmain : S = -Complex.I * (T : ℂ) := by
    apply Complex.ext
    · rw [hS_re]
      simp
    · rw [hS_im]
      simp
  exact hmain

/-- For a primitive odd character, `χ (k - r) = -χ r` for `r < k`. -/
lemma ch07_neg [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) {r : ℕ} (hr : r < k) : χ (k - r) = -χ r := by
  let ψ : DirichletCharacter ℂ k := ch07ToDirichlet hk hprim.1
  have hψodd : ψ.Odd := by
    rw [DirichletCharacter.Odd]
    rw [show ψ = ch07ToDirichlet hk hprim.1 from rfl]
    rw [ch07ToDirichlet_apply_val hk hprim.1]
    have hneg1 : (-1 : ZMod k) = ((k - 1 : ℕ) : ZMod k) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]
      simp
    rw [hneg1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    exact_mod_cast hodd
  have h1 : ψ ((k - r : ℕ) : ZMod k) = (χ (k - r) : ℂ) := by
    rw [show ψ = ch07ToDirichlet hk hprim.1 from rfl]
    rw [ch07ToDirichlet_apply_nat hk hprim.1 (k - r)]
    by_cases hr0 : r = 0
    · subst r
      rw [Nat.sub_zero, Nat.mod_self, ← hprim.1.2.2.1 0]
      simp
    · rw [Nat.mod_eq_of_lt (by omega)]
  have h2 : ψ (r : ZMod k) = (χ r : ℂ) := by
    rw [show ψ = ch07ToDirichlet hk hprim.1 from rfl]
    rw [ch07ToDirichlet_apply_nat hk hprim.1 r, Nat.mod_eq_of_lt hr]
  have h3 : ((k - r : ℕ) : ZMod k) = -(r : ZMod k) := by
    rw [Nat.cast_sub (by omega : r ≤ k)]
    simp
  have h4 : ψ (-(r : ZMod k)) = -ψ (r : ZMod k) :=
    DirichletCharacter.Odd.eval_neg ψ r hψodd
  have h5 : (χ (k - r) : ℂ) = -(χ r : ℂ) := by
    rw [← h1, h3, h4, ← h2]
  exact_mod_cast h5

/-- The period power sum `Σ_{r<k} χ(r) r^j`. -/
noncomputable def ch07PowerSum (k : ℕ) (χ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ r ∈ Finset.range k, χ r * (r : ℝ) ^ j

/-- The period power sum agrees with the moment `M_j`. -/
lemma powerSum_eq_moment (hk : 3 ≤ k) (hchar : ch07Character k χ) (j : ℕ) :
    ch07PowerSum k χ j = ch07Moment k χ j := by
  unfold ch07PowerSum ch07Moment
  have h0 : χ 0 = 0 :=
    (hchar.2.2.2.2.1 0).mpr (by simp only [Nat.gcd_zero_left]; omega)
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert]
  · rw [h0]; simp
  · simp

/-- Shifting the index by one: `Σ_{r<k} χ(1+r) r^j = M_j`. -/
lemma powerSum_shift [NeZero k] (hk : 3 ≤ k) (hchar : ch07Character k χ) (j : ℕ) :
    (∑ i ∈ Finset.range k, χ (1 + i) * ((1 + i : ℕ) : ℝ) ^ j) = ch07Moment k χ j := by
  have hIco : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have h1 : (∑ i ∈ Finset.range k, χ (1 + i) * ((1 + i : ℕ) : ℝ) ^ j)
      = ∑ s ∈ Finset.Ico 1 (k + 1), χ s * (s : ℝ) ^ j := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp
  rw [h1, hIco]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0 : χ 0 = 0 :=
    (hchar.2.2.2.2.1 0).mpr (by simp only [Nat.gcd_zero_left]; omega)
  have hkχ : χ k = 0 := by
    rw [← Nat.zero_add k, hchar.2.2.1 0]
    exact h0
  rw [hIcc, Finset.sum_insert]
  · rw [hkχ]
    simp only [zero_mul, zero_add, ch07Moment]
  · intro h
    simp only [Finset.mem_Icc] at h
    omega

/-- Reflection: `S_j = Σ_{r<k} χ(k-r) (k-r)^j`. -/
lemma powerSum_reflect [NeZero k] (hk : 3 ≤ k) (hchar : ch07Character k χ) (j : ℕ) :
    ch07PowerSum k χ j
      = ∑ r ∈ Finset.range k, χ (k - r) * ((k - r : ℕ) : ℝ) ^ j := by
  have h := Finset.sum_range_reflect
    (fun r => χ (k - r) * ((k - r : ℕ) : ℝ) ^ j) k
  rw [← h]
  have hshift := powerSum_shift hk hchar j
  have hcongr : (∑ i ∈ Finset.range k, χ (k - (k - 1 - i)) * ((k - (k - 1 - i) : ℕ) : ℝ) ^ j)
      = ∑ i ∈ Finset.range k, χ (1 + i) * ((1 + i : ℕ) : ℝ) ^ j := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h1 : k - (k - 1 - i) = 1 + i := by omega
    rw [h1]
  rw [hcongr, hshift, powerSum_eq_moment hk hchar]

/-- `S_j = -Σ_{r<k} χ(r) (k-r)^j`. -/
lemma powerSum_neg [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (j : ℕ) :
    ch07PowerSum k χ j = -∑ r ∈ Finset.range k, χ r * ((k - r : ℕ) : ℝ) ^ j := by
  rw [powerSum_reflect hk hprim.1 j]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  rw [ch07_neg hk hprim hodd (Finset.mem_range.mp hr)]
  ring

/-- Expanding `(k-r)^j`: `Σ_r χ(r)(k-r)^j = Σ_i (-1)^i C(j,i) k^{j-i} S_i`. -/
lemma powerSum_expand [NeZero k] (hk : 3 ≤ k) (hchar : ch07Character k χ) (j : ℕ) :
    (∑ r ∈ Finset.range k, χ r * ((k - r : ℕ) : ℝ) ^ j)
      = ∑ i ∈ Finset.range (j + 1),
          (-1:ℝ)^i * (Nat.choose j i : ℝ) * (k:ℝ)^(j-i) * ch07PowerSum k χ i := by
  have hstep1 : (∑ r ∈ Finset.range k, χ r * ((k - r : ℕ) : ℝ) ^ j)
      = ∑ r ∈ Finset.range k, χ r * ((k:ℝ) - (r:ℝ))^j := by
    apply Finset.sum_congr rfl
    intro r hr
    have hr' := Finset.mem_range.mp hr
    rw [Nat.cast_sub (by omega : r ≤ k)]
  rw [hstep1]
  have hstep2 : (∑ r ∈ Finset.range k, χ r * ((k:ℝ) - (r:ℝ))^j)
      = ∑ r ∈ Finset.range k, ∑ m ∈ Finset.range (j + 1),
          χ r * ((k:ℝ)^m * (-(r:ℝ))^(j-m) * (Nat.choose j m : ℝ)) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [show (k:ℝ) - (r:ℝ) = (k:ℝ) + (-(r:ℝ)) by ring]
    rw [Commute.add_pow (Commute.all (k:ℝ) (-(r:ℝ))) j]
    rw [Finset.mul_sum]
  rw [hstep2, Finset.sum_comm]
  have hinner : ∀ m, (∑ r ∈ Finset.range k,
      χ r * ((k:ℝ)^m * (-(r:ℝ))^(j-m) * (Nat.choose j m : ℝ)))
      = (k:ℝ)^m * (-1:ℝ)^(j-m) * (Nat.choose j m : ℝ) * ch07PowerSum k χ (j-m) := by
    intro m
    rw [ch07PowerSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [neg_pow]
    ring
  rw [Finset.sum_congr rfl (fun m _ => hinner m)]
  have hreindex : (∑ m ∈ Finset.range (j + 1),
        (k:ℝ)^m * (-1:ℝ)^(j-m) * (Nat.choose j m : ℝ) * ch07PowerSum k χ (j-m))
      = ∑ i ∈ Finset.range (j + 1),
          (-1:ℝ)^i * (Nat.choose j i : ℝ) * (k:ℝ)^(j-i) * ch07PowerSum k χ i := by
    have h := Finset.sum_range_reflect
      (fun m => (k:ℝ)^m * (-1:ℝ)^(j-m) * (Nat.choose j m : ℝ) * ch07PowerSum k χ (j-m)) (j+1)
    rw [← h]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have h1 : j - (j - i) = i := by omega
    have h2 : j + 1 - 1 - i = j - i := by omega
    rw [h2, h1, ← Nat.choose_symm (by omega : i ≤ j)]
    ring
  rw [hreindex]

/-- The moment relation: `S_j = -Σ_{i≤j} (-1)^i C(j,i) k^{j-i} S_i`. -/
lemma powerSum_eq [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (j : ℕ) :
    ch07PowerSum k χ j =
      -∑ i ∈ Finset.range (j + 1),
          (-1:ℝ)^i * (Nat.choose j i : ℝ) * (k:ℝ)^(j-i) * ch07PowerSum k χ i := by
  rw [powerSum_neg hk hprim hodd j, powerSum_expand hk hprim.1 j]

/-- `S_0 = 0`. -/
lemma powerSum_zero [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) : ch07PowerSum k χ 0 = 0 := by
  have h := powerSum_eq hk hprim hodd 0
  rw [Finset.sum_range_one] at h
  norm_num at h
  linarith

/-- `S_2 = k * S_1`. -/
lemma powerSum_two [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    ch07PowerSum k χ 2 = (k:ℝ) * ch07PowerSum k χ 1 := by
  have h := powerSum_eq hk hprim hodd 2
  have h0 : ch07PowerSum k χ 0 = 0 := powerSum_zero hk hprim hodd
  have hsum : (∑ i ∈ Finset.range 3,
      (-1:ℝ)^i * (Nat.choose 2 i : ℝ) * (k:ℝ)^(2-i) * ch07PowerSum k χ i)
      = (k:ℝ)^2 * ch07PowerSum k χ 0 - 2*(k:ℝ) * ch07PowerSum k χ 1
        + ch07PowerSum k χ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose]
    ring
  rw [hsum, h0] at h
  linarith

/-- `S_4 = -k^3 * S_1 + 2 k * S_3`. -/
lemma powerSum_four [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    ch07PowerSum k χ 4 = -(k:ℝ)^3 * ch07PowerSum k χ 1 + 2*(k:ℝ) * ch07PowerSum k χ 3 := by
  have h := powerSum_eq hk hprim hodd 4
  have h0 : ch07PowerSum k χ 0 = 0 := powerSum_zero hk hprim hodd
  have h2 : ch07PowerSum k χ 2 = (k:ℝ) * ch07PowerSum k χ 1 :=
    powerSum_two hk hprim hodd
  have hsum : (∑ i ∈ Finset.range 5,
      (-1:ℝ)^i * (Nat.choose 4 i : ℝ) * (k:ℝ)^(4-i) * ch07PowerSum k χ i)
      = (k:ℝ)^4 * ch07PowerSum k χ 0 - 4*(k:ℝ)^3 * ch07PowerSum k χ 1
        + 6*(k:ℝ)^2 * ch07PowerSum k χ 2 - 4*(k:ℝ) * ch07PowerSum k χ 3
        + ch07PowerSum k χ 4 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [Nat.choose]
    ring
  rw [hsum, h0, h2] at h
  linarith

/-- `S_6 = 3 k^5 * S_1 - 5 k^3 * S_3 + 3 k * S_5`. -/
lemma powerSum_six [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    ch07PowerSum k χ 6 = 3*(k:ℝ)^5 * ch07PowerSum k χ 1
      - 5*(k:ℝ)^3 * ch07PowerSum k χ 3 + 3*(k:ℝ) * ch07PowerSum k χ 5 := by
  have h := powerSum_eq hk hprim hodd 6
  have h0 : ch07PowerSum k χ 0 = 0 := powerSum_zero hk hprim hodd
  have h2 : ch07PowerSum k χ 2 = (k:ℝ) * ch07PowerSum k χ 1 :=
    powerSum_two hk hprim hodd
  have h4 : ch07PowerSum k χ 4 = -(k:ℝ)^3 * ch07PowerSum k χ 1
      + 2*(k:ℝ) * ch07PowerSum k χ 3 := powerSum_four hk hprim hodd
  have hsum : (∑ i ∈ Finset.range 7,
      (-1:ℝ)^i * (Nat.choose 6 i : ℝ) * (k:ℝ)^(6-i) * ch07PowerSum k χ i)
      = (k:ℝ)^6 * ch07PowerSum k χ 0 - 6*(k:ℝ)^5 * ch07PowerSum k χ 1
        + 15*(k:ℝ)^4 * ch07PowerSum k χ 2 - 20*(k:ℝ)^3 * ch07PowerSum k χ 3
        + 15*(k:ℝ)^2 * ch07PowerSum k χ 4 - 6*(k:ℝ) * ch07PowerSum k χ 5
        + ch07PowerSum k χ 6 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [Nat.choose]
    ring
  rw [hsum, h0, h2, h4] at h
  linarith

/-! ## Bernoulli polynomials -/

/-- `B_3(x) = x^3 - 3x^2/2 + x/2`. -/
lemma bernoulli3_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 3).eval x = x^3 - (3/2)*x^2 + (1/2)*x := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_add, Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add]
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 3) (by decide : 1 < 3)]
  norm_num [Nat.choose]
  ring

/-- `B_5(x) = x^5 - 5x^4/2 + 5x^3/3 - x/6`. -/
lemma bernoulli5_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 5).eval x = x^5 - (5/2)*x^4 + (5/3)*x^3 - x/6 := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_add, Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add]
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 3) (by decide : 1 < 3)]
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one
      (by decide : 4 ≠ 1), _root_.bernoulli'_four]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 5) (by decide : 1 < 5)]
  norm_num [Nat.choose]
  ring

/-- `B_7(x) = x^7 - 7x^6/2 + 7x^5/2 - 7x^3/6 + x/6`. -/
lemma bernoulli7_eval_rat (x : ℚ) :
    (Polynomial.bernoulli 7).eval x
      = x^7 - (7/2)*x^6 + (7/2)*x^5 - (7/6)*x^3 + x/6 := by
  have hB6p : _root_.bernoulli' 6 = 1 / 42 := by
    rw [_root_.bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [_root_.bernoulli'_eq_zero_of_odd
      (by decide : Odd 5) (by decide : 1 < 5)]
    have h62 : Nat.choose 6 2 = 15 := by decide
    have h64 : Nat.choose 6 4 = 15 := by decide
    rw [h62, h64]
    norm_num
  have hB6 : _root_.bernoulli 6 = 1 / 42 := by
    rw [_root_.bernoulli_eq_bernoulli'_of_ne_one
      (by decide : 6 ≠ 1), hB6p]
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_add, Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add]
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 3) (by decide : 1 < 3)]
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one
      (by decide : 4 ≠ 1), _root_.bernoulli'_four]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 5) (by decide : 1 < 5)]
  rw [hB6]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 7) (by decide : 1 < 7)]
  norm_num [Nat.choose]
  ring

/-- Real `B_3(r/k)`. -/
lemma bernoulli3_eval_natdiv (r k : ℕ) :
    ((Polynomial.bernoulli 3).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)
      = ((r:ℝ)/k)^3 - (3/2)*((r:ℝ)/k)^2 + (1/2)*((r:ℝ)/k) := by
  rw [show ((r:ℝ)/k) = (algebraMap ℚ ℝ) (((r:ℚ)/k)) by push_cast; ring]
  rw [Polynomial.eval_map_apply, bernoulli3_eval_rat]
  push_cast
  norm_num

/-- Real `B_5(r/k)`. -/
lemma bernoulli5_eval_natdiv (r k : ℕ) :
    ((Polynomial.bernoulli 5).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)
      = ((r:ℝ)/k)^5 - (5/2)*((r:ℝ)/k)^4 + (5/3)*((r:ℝ)/k)^3 - ((r:ℝ)/k)/6 := by
  rw [show ((r:ℝ)/k) = (algebraMap ℚ ℝ) (((r:ℚ)/k)) by push_cast; ring]
  rw [Polynomial.eval_map_apply, bernoulli5_eval_rat]
  push_cast
  norm_num

/-- Real `B_7(r/k)`. -/
lemma bernoulli7_eval_natdiv (r k : ℕ) :
    ((Polynomial.bernoulli 7).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)
      = ((r:ℝ)/k)^7 - (7/2)*((r:ℝ)/k)^6 + (7/2)*((r:ℝ)/k)^5
        - (7/6)*((r:ℝ)/k)^3 + ((r:ℝ)/k)/6 := by
  rw [show ((r:ℝ)/k) = (algebraMap ℚ ℝ) (((r:ℚ)/k)) by push_cast; ring]
  rw [Polynomial.eval_map_apply, bernoulli7_eval_rat]
  push_cast
  norm_num

/-! ## The sine series at `r/k` -/

/-- The value of `∑_n sin(2π r n/k)/n^(2j+1)`. -/
noncomputable def ch07SineValue (k r j : ℕ) : ℝ :=
  (-1:ℝ)^(j+1) * (2*Real.pi)^(2*j+1) / 2 / (Nat.factorial (2*j+1) : ℝ) *
    ((Polynomial.bernoulli (2*j+1)).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)

/-- `∑_n sin(2π r n/k)/n^(2j+1) = (-1)^(j+1) (2π)^(2j+1)/(2(2j+1)!) · B_{2j+1}(r/k)`. -/
lemma hasSum_sin_natdiv (r k : ℕ) (hk : k ≠ 0) (hrk : r < k) (j : ℕ) (hj : j ≠ 0) :
    HasSum (fun n : ℕ =>
      (1:ℝ)/(n:ℝ)^(2*j+1) * Real.sin (2 * Real.pi * r * n / k))
      ((-1:ℝ)^(j+1) * (2*Real.pi)^(2*j+1) / 2 / (Nat.factorial (2*j+1) : ℝ) *
        ((Polynomial.bernoulli (2*j+1)).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)) := by
  have hx : ((r:ℝ)/k) ∈ Set.Icc 0 1 := by
    constructor
    · positivity
    · rw [div_le_one (by positivity)]
      exact_mod_cast hrk.le
  have h := hasSum_one_div_nat_pow_mul_sin (k := j) hj hx
  convert h using 1
  ext n
  congr 1
  ring


/-! ## The sine sum and Fourier inversion -/

/-- `T(n) = ∑_{r<k} χ(r) sin(2π r n/k)`. -/
noncomputable def ch07SineSum (k : ℕ) (χ : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range k, χ r * Real.sin (2 * Real.pi * (r:ℝ) * (n:ℝ) / (k:ℝ))

/-- `sin(2π r n/k) = sin(2π r (n mod k)/k)`. -/
lemma sin_natdiv_mod (r n k : ℕ) (hk : k ≠ 0) :
    Real.sin (2 * Real.pi * (r:ℝ) * (n:ℝ) / (k:ℝ)) =
      Real.sin (2 * Real.pi * (r:ℝ) * ((n % k : ℕ) : ℝ) / (k:ℝ)) := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hdecomp : (n:ℝ) = (k:ℝ) * ((n/k : ℕ) : ℝ) + ((n%k : ℕ) : ℝ) := by
    have h : n = k * (n / k) + n%k := (Nat.div_add_mod n k).symm
    nth_rewrite 1 [h]
    rw [Nat.cast_add, Nat.cast_mul]
  have harg : 2 * Real.pi * (r:ℝ) * (n:ℝ) / (k:ℝ) =
      2 * Real.pi * (r:ℝ) * ((n%k : ℕ) : ℝ)/(k:ℝ)
        + ((r * (n/k) : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [hdecomp, Nat.cast_mul]
    field_simp
    ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

/-- `T` is periodic with period `k`. -/
lemma ch07SineSum_mod [NeZero k] (hk : 3 ≤ k) (n : ℕ) :
    ch07SineSum k χ n = ch07SineSum k χ (n % k) := by
  unfold ch07SineSum
  apply Finset.sum_congr rfl
  intro r hr
  exact congrArg (fun x => χ r * x) (sin_natdiv_mod r n k (by omega))

/-- Fourier inversion: `χ(n) = -i G/k · T(n)`. -/
lemma ch07_fourier_mod [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (n : ℕ) :
    (χ (n % k) : ℂ) = -Complex.I * (ch07Gauss k χ) / (k : ℂ) *
      (ch07SineSum k χ (n % k) : ℂ) := by
  have h1 := dft_inv (k := k) (χ := χ) hk hprim (n : ZMod k)
  have h2 := dft_inv_sin (k := k) (χ := χ) hk hprim hodd (n : ZMod k)
  rw [h2] at h1
  rw [ch07ToDirichlet_apply_val hk hprim.1] at h1
  simp only [ZMod.val_natCast] at h1
  -- h1 : ↑k * ↑(χ (n % k)) = G * (-I * ↑(∑ ...))
  have hT : (∑ r ∈ Finset.range k,
      χ r * Real.sin (2 * Real.pi * (r:ℝ) * ((n % k : ℕ) : ℝ) / (k:ℝ)) : ℝ)
      = ch07SineSum k χ (n % k) := rfl
  rw [hT] at h1
  -- now solve for χ (n % k)
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp [hkC] at h1 ⊢
  linear_combination h1

/-- Fourier inversion: `χ(n) = -i G/k · T(n)`. -/
lemma ch07_fourier [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (n : ℕ) :
    (χ n : ℂ) = -Complex.I * (ch07Gauss k χ) / (k : ℂ) *
      (ch07SineSum k χ n : ℂ) := by
  rw [periodic_eq_mod hprim.1.2.2.1 n, ch07SineSum_mod hk n]
  exact ch07_fourier_mod hk hprim hodd n


lemma chi_series_hasSum [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) (j : ℕ) (hj : j ≠ 0) :
    HasSum (fun n : ℕ => (χ n : ℂ) / (n:ℂ)^(2*j+1))
      ((-Complex.I * (ch07Gauss k χ) / (k : ℂ)) *
        ∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r j : ℂ)) := by
  have hk0 : k ≠ 0 := by omega
  let h : ℕ → ℂ := fun n => ∑ r ∈ Finset.range k,
    (χ r : ℂ) * ((1/(n:ℝ)^(2*j+1) * Real.sin (2 * Real.pi * (r:ℝ) * (n:ℝ) / (k:ℝ)) : ℝ) : ℂ)
  have hhs : HasSum h (∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r j : ℂ)) := by
    apply hasSum_sum
    intro r hr
    have hs := hasSum_sin_natdiv r k hk0 (Finset.mem_range.mp hr) j hj
    have hsC : HasSum
        (fun n : ℕ => ((1/(n:ℝ)^(2*j+1) * Real.sin (2 * Real.pi * (r:ℝ) * (n:ℝ) / (k:ℝ)) : ℝ) : ℂ))
        ((ch07SineValue k r j : ℂ)) :=
      hs.map Complex.ofRealHom Complex.continuous_ofReal
    simpa [h] using hsC.mul_left (χ r : ℂ)
  have hh : ∀ n, h n = ((1/(n:ℝ)^(2*j+1) * ch07SineSum k χ n : ℝ) : ℂ) := by
    intro n
    simp only [h, ch07SineSum]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  have hchi : ∀ n, (χ n : ℂ) / (n:ℂ)^(2*j+1)
      = (-Complex.I * (ch07Gauss k χ) / (k : ℂ)) * h n := by
    intro n
    rw [hh n, ch07_fourier hk hprim hodd n]
    push_cast
    ring
  have := hhs.mul_left (-Complex.I * (ch07Gauss k χ) / (k : ℂ))
  simpa [hchi] using this


lemma ch07SineValue_one (k r : ℕ) :
    ch07SineValue k r 1 = (2 * Real.pi^3 / 3) *
      ((Polynomial.bernoulli 3).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k) := by
  rw [ch07SineValue]
  norm_num [Nat.factorial]
  ring
  tauto

lemma sum_chi_bernoulli3 [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    (∑ r ∈ Finset.range k, χ r *
        ((Polynomial.bernoulli 3).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k))
      = (1/(k:ℝ)^3) * ch07PowerSum k χ 3 - (3/(2*(k:ℝ)^2)) * ch07PowerSum k χ 2
        + (1/(2*(k:ℝ))) * ch07PowerSum k χ 1 := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp_rw [bernoulli3_eval_natdiv]
  have hterm : ∀ r ∈ Finset.range k,
      χ r * (((r:ℝ)/k)^3 - (3/2)*((r:ℝ)/k)^2 + (1/2)*((r:ℝ)/k))
      = (1/(k:ℝ)^3) * (χ r * (r:ℝ)^3) - (3/(2*(k:ℝ)^2)) * (χ r * (r:ℝ)^2)
        + (1/(2*(k:ℝ))) * (χ r * (r:ℝ)) := by
    intro r hr
    field_simp
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [ch07PowerSum]

lemma sum_chi_bernoulli3_simplified [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, χ r *
        ((Polynomial.bernoulli 3).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k))
      = (1/(k:ℝ)^3) * ch07PowerSum k χ 3 - (1/(k:ℝ)) * ch07PowerSum k χ 1 := by
  rw [sum_chi_bernoulli3 hk hprim, powerSum_two hk hprim hodd]
  field_simp
  ring


lemma sum_chi_sineValue_one_real [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, χ r * ch07SineValue k r 1)
      = (2 * Real.pi^3 / 3) * ((1/(k:ℝ)^3) * ch07PowerSum k χ 3
          - (1/(k:ℝ)) * ch07PowerSum k χ 1) := by
  simp_rw [ch07SineValue_one]
  rw [show (∑ r ∈ Finset.range k, χ r * ((2 * Real.pi^3 / 3) *
        ((Polynomial.bernoulli 3).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)))
      = (2 * Real.pi^3 / 3) * (∑ r ∈ Finset.range k, χ r *
        ((Polynomial.bernoulli 3).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring]
  rw [sum_chi_bernoulli3_simplified hk hprim hodd]

lemma sum_chi_sineValue_one [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 1 : ℂ))
      = ((2 * Real.pi^3 / 3) * ((1/(k:ℝ)^3) * ch07PowerSum k χ 3
          - (1/(k:ℝ)) * ch07PowerSum k χ 1) : ℝ) := by
  rw [← sum_chi_sineValue_one_real hk hprim hodd]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro r hr
  push_cast
  ring

lemma chi_series_value_three [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (-(Complex.I * (ch07Gauss k χ)) / (k : ℂ)) *
        ∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 1 : ℂ)
      = 2 * (Real.pi : ℂ) ^ 3 * Complex.I / (3 * (k : ℂ) ^ 4) * ch07Gauss k χ
        * ((k : ℂ) ^ 2 * (ch07Moment k χ 1 : ℂ) - (ch07Moment k χ 3 : ℂ)) := by
  rw [sum_chi_sineValue_one hk hprim hodd]
  rw [powerSum_eq_moment hk hprim.1 1, powerSum_eq_moment hk hprim.1 3]
  push_cast
  field_simp
  ring


/-! ## The same at 5 -/

/-- `∑_r χ r · B₅(r/k)` in power sums. -/
lemma sum_chi_bernoulli5 [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    (∑ r ∈ Finset.range k, χ r *
        ((Polynomial.bernoulli 5).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k))
      = (1/(k:ℝ)^5) * ch07PowerSum k χ 5 - (5/(2*(k:ℝ)^4)) * ch07PowerSum k χ 4
        + (5/(3*(k:ℝ)^3)) * ch07PowerSum k χ 3 - (1/(6*(k:ℝ))) * ch07PowerSum k χ 1 := by
  simp_rw [bernoulli5_eval_natdiv]
  have hterm : ∀ r ∈ Finset.range k,
      χ r * (((r:ℝ)/k)^5 - (5/2)*((r:ℝ)/k)^4 + (5/3)*((r:ℝ)/k)^3 - ((r:ℝ)/k)/6)
      = (1/(k:ℝ)^5) * (χ r * (r:ℝ)^5) - (5/(2*(k:ℝ)^4)) * (χ r * (r:ℝ)^4)
        + (5/(3*(k:ℝ)^3)) * (χ r * (r:ℝ)^3) - (1/(6*(k:ℝ))) * (χ r * (r:ℝ)) := by
    intro r hr
    field_simp
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [ch07PowerSum]

/-- The reduced form `S₅/k^5 - 10S₃/(3k^3) + 7S₁/(3k)`. -/
lemma sum_chi_bernoulli5_simplified [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, χ r *
        ((Polynomial.bernoulli 5).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k))
      = (1/(k:ℝ)^5) * ch07PowerSum k χ 5 - (10/(3*(k:ℝ)^3)) * ch07PowerSum k χ 3
        + (7/(3*(k:ℝ))) * ch07PowerSum k χ 1 := by
  rw [sum_chi_bernoulli5 hk hprim, powerSum_four hk hprim hodd]
  field_simp
  ring

/-- `ch07SineValue k r 2 = -2π^5/15 · B₅(r/k)`. -/
lemma ch07SineValue_two (k r : ℕ) :
    ch07SineValue k r 2 = (-(2 * Real.pi^5 / 15)) *
      ((Polynomial.bernoulli 5).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k) := by
  rw [ch07SineValue]
  norm_num [Nat.factorial]
  ring

/-- `∑_r χ r · ch07SineValue k r 2`, real form. -/
lemma sum_chi_sineValue_two_real [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, χ r * ch07SineValue k r 2)
      = (-(2 * Real.pi^5 / 15)) * ((1/(k:ℝ)^5) * ch07PowerSum k χ 5
          - (10/(3*(k:ℝ)^3)) * ch07PowerSum k χ 3
          + (7/(3*(k:ℝ))) * ch07PowerSum k χ 1) := by
  simp_rw [ch07SineValue_two]
  rw [show (∑ r ∈ Finset.range k, χ r * ((-(2 * Real.pi^5 / 15)) *
        ((Polynomial.bernoulli 5).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)))
      = (-(2 * Real.pi^5 / 15)) * (∑ r ∈ Finset.range k, χ r *
        ((Polynomial.bernoulli 5).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring]
  rw [sum_chi_bernoulli5_simplified hk hprim hodd]

/-- `∑_r χ r · ch07SineValue k r 2`, complex form. -/
lemma sum_chi_sineValue_two [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 2 : ℂ))
      = ((-(2 * Real.pi^5 / 15)) * ((1/(k:ℝ)^5) * ch07PowerSum k χ 5
          - (10/(3*(k:ℝ)^3)) * ch07PowerSum k χ 3
          + (7/(3*(k:ℝ))) * ch07PowerSum k χ 1) : ℝ) := by
  rw [← sum_chi_sineValue_two_real hk hprim hodd]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro r hr
  push_cast
  ring

/-- The value of `∑_n χ(n)/n^5` as a moment formula. -/
lemma chi_series_value_five [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (-(Complex.I * (ch07Gauss k χ)) / (k : ℂ)) *
        ∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 2 : ℂ)
      = 2 * (Real.pi : ℂ) ^ 5 * Complex.I / (15 * (k : ℂ) ^ 6) * ch07Gauss k χ *
        ((7 / 3 : ℂ) * (k : ℂ) ^ 4 * (ch07Moment k χ 1 : ℂ)
          - (10 / 3 : ℂ) * (k : ℂ) ^ 2 * (ch07Moment k χ 3 : ℂ)
          + (ch07Moment k χ 5 : ℂ)) := by
  rw [sum_chi_sineValue_two hk hprim hodd]
  rw [powerSum_eq_moment hk hprim.1 1, powerSum_eq_moment hk hprim.1 3,
    powerSum_eq_moment hk hprim.1 5]
  push_cast
  field_simp
  ring


/-! ## The same at 7 -/

/-- `∑_r χ r · B₇(r/k)` in power sums. -/
lemma sum_chi_bernoulli7 [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ) :
    (∑ r ∈ Finset.range k, χ r *
        ((Polynomial.bernoulli 7).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k))
      = (1/(k:ℝ)^7) * ch07PowerSum k χ 7 - (7/(2*(k:ℝ)^6)) * ch07PowerSum k χ 6
        + (7/(2*(k:ℝ)^5)) * ch07PowerSum k χ 5 - (7/(6*(k:ℝ)^3)) * ch07PowerSum k χ 3
        + (1/(6*(k:ℝ))) * ch07PowerSum k χ 1 := by
  simp_rw [bernoulli7_eval_natdiv]
  have hterm : ∀ r ∈ Finset.range k,
      χ r * (((r:ℝ)/k)^7 - (7/2)*((r:ℝ)/k)^6 + (7/2)*((r:ℝ)/k)^5
        - (7/6)*((r:ℝ)/k)^3 + ((r:ℝ)/k)/6)
      = (1/(k:ℝ)^7) * (χ r * (r:ℝ)^7) - (7/(2*(k:ℝ)^6)) * (χ r * (r:ℝ)^6)
        + (7/(2*(k:ℝ)^5)) * (χ r * (r:ℝ)^5) - (7/(6*(k:ℝ)^3)) * (χ r * (r:ℝ)^3)
        + (1/(6*(k:ℝ))) * (χ r * (r:ℝ)) := by
    intro r hr
    field_simp
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  simp [ch07PowerSum]

/-- The reduced form `S₇/k^7 - 31S₁/(3k) + 49S₃/(3k^3) - 7S₅/k^5`. -/
lemma sum_chi_bernoulli7_simplified [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, χ r *
        ((Polynomial.bernoulli 7).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k))
      = (1/(k:ℝ)^7) * ch07PowerSum k χ 7 - (31/(3*(k:ℝ))) * ch07PowerSum k χ 1
        + (49/(3*(k:ℝ)^3)) * ch07PowerSum k χ 3 - 7/(k:ℝ)^5 * ch07PowerSum k χ 5 := by
  rw [sum_chi_bernoulli7 hk hprim, powerSum_six hk hprim hodd]
  field_simp
  ring

/-- `ch07SineValue k r 3 = 4π^7/315 · B₇(r/k)`. -/
lemma ch07SineValue_three (k r : ℕ) :
    ch07SineValue k r 3 = (4 * Real.pi^7 / 315) *
      ((Polynomial.bernoulli 7).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k) := by
  rw [ch07SineValue]
  norm_num [Nat.factorial]
  ring
  tauto

/-- `∑_r χ r · ch07SineValue k r 3`, real form. -/
lemma sum_chi_sineValue_three_real [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, χ r * ch07SineValue k r 3)
      = (4 * Real.pi^7 / 315) * ((1/(k:ℝ)^7) * ch07PowerSum k χ 7
          - (31/(3*(k:ℝ))) * ch07PowerSum k χ 1
          + (49/(3*(k:ℝ)^3)) * ch07PowerSum k χ 3
          - 7/(k:ℝ)^5 * ch07PowerSum k χ 5) := by
  simp_rw [ch07SineValue_three]
  rw [show (∑ r ∈ Finset.range k, χ r * ((4 * Real.pi^7 / 315) *
        ((Polynomial.bernoulli 7).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)))
      = (4 * Real.pi^7 / 315) * (∑ r ∈ Finset.range k, χ r *
        ((Polynomial.bernoulli 7).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    ring]
  rw [sum_chi_bernoulli7_simplified hk hprim hodd]

/-- `∑_r χ r · ch07SineValue k r 3`, complex form. -/
lemma sum_chi_sineValue_three [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 3 : ℂ))
      = ((4 * Real.pi^7 / 315) * ((1/(k:ℝ)^7) * ch07PowerSum k χ 7
          - (31/(3*(k:ℝ))) * ch07PowerSum k χ 1
          + (49/(3*(k:ℝ)^3)) * ch07PowerSum k χ 3
          - 7/(k:ℝ)^5 * ch07PowerSum k χ 5) : ℝ) := by
  rw [← sum_chi_sineValue_three_real hk hprim hodd]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro r hr
  push_cast
  ring

/-- The value of `∑_n χ(n)/n^7` as a moment formula. -/
lemma chi_series_value_seven [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (-(Complex.I * (ch07Gauss k χ)) / (k : ℂ)) *
        ∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 3 : ℂ)
      = 4 * (Real.pi : ℂ) ^ 7 * Complex.I / (315 * (k : ℂ) ^ 8) * ch07Gauss k χ *
        ((31 / 3 : ℂ) * (k : ℂ) ^ 6 * (ch07Moment k χ 1 : ℂ)
          - (49 / 3 : ℂ) * (k : ℂ) ^ 4 * (ch07Moment k χ 3 : ℂ)
          + 7 * (k : ℂ) ^ 2 * (ch07Moment k χ 5 : ℂ) - (ch07Moment k χ 7 : ℂ)) := by
  rw [sum_chi_sineValue_three hk hprim hodd]
  rw [powerSum_eq_moment hk hprim.1 1, powerSum_eq_moment hk hprim.1 3,
    powerSum_eq_moment hk hprim.1 5, powerSum_eq_moment hk hprim.1 7]
  push_cast
  field_simp
  ring


lemma sum_fin_lTerm [NeZero k] (hk : 3 ≤ k) (hchar : ch07Character k χ) (s m : ℕ) :
    (∑ c : Fin k, (χ (m*k + (c:ℕ)) : ℂ)/(((m*k + (c:ℕ) : ℕ) : ℂ)^s))
      = (ch07LTerm k χ s m : ℂ) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (χ (m*k + i) : ℂ)/(((m*k + i : ℕ) : ℂ)^s))]
  rw [ch07LTerm]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hzero : k*m + i = 0
  · have hzero' : m*k + i = 0 := by rw [Nat.mul_comm m k]; exact hzero
    have hχ0 : χ 0 = 0 :=
      (hchar.2.2.2.2.1 0).mpr (by simp only [Nat.gcd_zero_left]; omega)
    rw [if_pos hzero, hzero', hχ0]
    simp
  · rw [if_neg hzero]
    have hχ : χ (m*k+i) = χ i := by
      have h : m*k + i = i + k*m := by
        rw [Nat.mul_comm m k]
        exact Nat.add_comm _ _
      rw [h]
      exact periodic_add_mul hchar.2.2.1 i m
    rw [hχ]
    push_cast
    ring


/-! ## The sawtooth series at exponent 1 -/

/-- Imaginary part of `(r e^{2πix})^n / n`. -/
lemma im_rpow_exp (x r : ℝ) (n : ℕ) :
    (((r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I))^n / (n:ℂ)).im
      = r^n * Real.sin (2 * Real.pi * x * n) / n := by
  have h1 : ((r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I))^n
      = (r:ℂ)^n * Complex.exp (((2 * Real.pi * x * n : ℝ) : ℂ) * Complex.I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    congr 1
    push_cast; ring
  have h2 : (r:ℂ)^n = ((r^n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
  rw [h1, h2, Complex.exp_ofReal_mul_I]
  rw [show (n:ℂ) = ((n:ℝ):ℂ) by push_cast; ring, Complex.div_ofReal_im]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, add_zero]
  ring

/-- Abel sum of the sine series. -/
lemma hasSum_rpow_sin {x r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => r^n * Real.sin (2 * Real.pi * x * n) / n)
      ((-Complex.log (1 - (r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I))).im) := by
  have hnorm : ‖(r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I)‖ < 1 := by
    rw [Complex.norm_mul]
    have hr : ‖(r:ℂ)‖ = |r| := RCLike.norm_ofReal r
    have hexp : ‖Complex.exp ((2 * Real.pi * x) * Complex.I)‖ = 1 := by
      rw [show (2 * (Real.pi:ℂ) * (x:ℂ) * Complex.I) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hr, hexp, mul_one, abs_of_nonneg hr0]
    exact hr1
  have h := Complex.hasSum_taylorSeries_neg_log
    (z := (r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I)) hnorm
  have him := h.map Complex.imCLM Complex.imCLM.continuous
  refine him.congr_fun ?_
  intro n
  exact (im_rpow_exp x r n).symm

/-- `1 - exp(2πix) = 2 sin(πx) · exp((πx - π/2)i)`. -/
lemma one_sub_exp_two_pi_I (x : ℝ) :
    1 - Complex.exp ((2 * Real.pi * x) * Complex.I)
      = ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ)
          * Complex.exp (((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  have hcast : (2 * (Real.pi:ℂ) * (x:ℂ) * Complex.I) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hcast, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, add_zero]
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul,
      Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    nlinarith [Real.cos_sq_add_sin_sq (Real.pi * x)]
  · simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_mul, add_zero]
    rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.sin_two_mul,
      Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring

/-- The value of the Abel limit at `r = 1`. -/
lemma neg_log_one_sub_exp_im {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (-Complex.log (1 - Complex.exp ((2 * Real.pi * x) * Complex.I))).im
      = Real.pi * (1/2 - x) := by
  have hpx_lt : Real.pi * x < Real.pi := by
    simpa using mul_lt_mul_of_pos_left hx1 Real.pi_pos
  have hpx_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hsinpos : 0 < Real.sin (Real.pi * x) := Real.sin_pos_of_pos_of_lt_pi hpx_pos hpx_lt
  have harg := one_sub_exp_two_pi_I x
  have hlog : Complex.log (1 - Complex.exp ((2 * Real.pi * x) * Complex.I))
      = (Real.log (2 * Real.sin (Real.pi * x)) : ℂ)
        + ((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [harg, Complex.log_ofReal_mul (by positivity) (Complex.exp_ne_zero _)]
    have h1 : -Real.pi < (((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * Complex.I).im := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_mul, add_zero]
      nlinarith [Real.pi_pos, hpx_pos]
    have h2 : (((Real.pi * x - Real.pi / 2 : ℝ) : ℂ) * Complex.I).im ≤ Real.pi := by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_mul, add_zero]
      nlinarith [Real.pi_pos, hpx_lt]
    rw [Complex.log_exp h1 h2]
  rw [hlog]
  simp only [Complex.neg_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero]
  ring

/-- Limit of the Abel sum as `r → 1⁻`. -/
lemma tendsto_abel_sin {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun r : ℝ =>
        ((-Complex.log (1 - (r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I))).im))
      (nhdsWithin (1:ℝ) (Set.Iio 1)) (𝓝 (Real.pi * (1/2 - x))) := by
  have hre : 0 < (1 - Complex.exp ((2 * Real.pi * x) * Complex.I)).re := by
    rw [show (2 * (Real.pi:ℂ) * (x:ℂ) * Complex.I) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have hne : Real.cos (2 * Real.pi * x) ≠ 1 := by
      intro h
      have h' := (Real.cos_eq_one_iff_of_lt_of_lt (x := 2 * Real.pi * x)
        (by nlinarith [Real.pi_pos, hx0]) (by nlinarith [Real.pi_pos, hx1])).mp h
      nlinarith [Real.pi_pos, hx0]
    have hle : Real.cos (2 * Real.pi * x) ≤ 1 := Real.cos_le_one _
    have hlt : Real.cos (2 * Real.pi * x) < 1 := lt_of_le_of_ne hle hne
    linarith
  have hcont : ContinuousAt (fun z : ℂ => (-Complex.log z).im)
      (1 - Complex.exp ((2 * Real.pi * x) * Complex.I)) := by
    have h1 : ContinuousAt (fun z : ℂ => Complex.log z)
        (1 - Complex.exp ((2 * Real.pi * x) * Complex.I)) :=
      continuousAt_clog (Or.inl hre)
    have h2 : ContinuousAt (fun z : ℂ => -Complex.log z)
        (1 - Complex.exp ((2 * Real.pi * x) * Complex.I)) := h1.neg
    exact ContinuousAt.comp' Complex.continuous_im.continuousAt h2
  have htend : Tendsto (fun r : ℝ => 1 - (r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I))
      (nhdsWithin (1:ℝ) (Set.Iio 1)) (𝓝 (1 - Complex.exp ((2 * Real.pi * x) * Complex.I))) := by
    have h1 : Tendsto (fun r : ℝ => (r:ℂ)) (nhdsWithin (1:ℝ) (Set.Iio 1)) (𝓝 1) :=
      Complex.continuous_ofReal.tendsto 1 |>.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ => (r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I))
        (nhdsWithin (1:ℝ) (Set.Iio 1))
        (𝓝 (1 * Complex.exp ((2 * Real.pi * x) * Complex.I))) :=
      h1.mul tendsto_const_nhds
    simpa using tendsto_const_nhds.sub h2
  have hlim := hcont.tendsto.comp htend
  rw [neg_log_one_sub_exp_im hx0 hx1] at hlim
  exact hlim

/-! ## The exponent-1 L-value -/

/-- The sum of a nontrivial character over a full period is zero. -/
lemma ch07_sum_range_zero [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    ∑ r ∈ Finset.range k, χ r = 0 := by
  have hχ0 : χ 0 = 0 := (hprim.1.2.2.2.2.1 0).mpr (by simp only [Nat.gcd_zero_left]; omega)
  have hk1 : k - 1 + 1 = k := by omega
  rw [← hk1, Finset.sum_range_succ']
  have hsum : ∑ r ∈ Finset.range (k - 1), χ (r + 1) = 0 := by
    have hreflect : ∑ r ∈ Finset.range (k - 1), χ (k - 1 - r)
        = ∑ r ∈ Finset.range (k - 1), χ (r + 1) := by
      rw [← Finset.sum_range_reflect (fun s : ℕ => χ (s + 1)) (k - 1)]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ k - 2 := by
        have := Finset.mem_range.mp hj
        omega
      rw [show (k - 1 - 1 - j) + 1 = k - 1 - j by omega]
    have hneg : ∑ r ∈ Finset.range (k - 1), χ (k - 1 - r)
        = -∑ r ∈ Finset.range (k - 1), χ (r + 1) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : r + 1 < k := by
        have := Finset.mem_range.mp hr
        omega
      have h := ch07_neg hk hprim hodd (r := r + 1) hr'
      have hksub : k - (r + 1) = k - 1 - r := by omega
      rw [hksub] at h
      exact h
    linarith
  rw [hsum, hχ0]
  simp

/-- A `k`-periodic function with zero mean has partial sums equal to the sum over the
remainder class. -/
lemma ch07_sum_range_eq_mod [NeZero k] (hper : ∀ n, χ (n + k) = χ n)
    (hzero : ∑ r ∈ Finset.range k, χ r = 0) (N : ℕ) :
    ∑ n ∈ Finset.range N, χ n = ∑ n ∈ Finset.range (N % k), χ n := by
  have hshift : ∀ (q m : ℕ), ∑ n ∈ Finset.range m, χ (k * q + n) = ∑ n ∈ Finset.range m, χ n := by
    intro q m
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.add_comm]
    exact periodic_add_mul hper n q
  have hmul : ∀ q : ℕ, ∑ n ∈ Finset.range (k * q), χ n = q * ∑ r ∈ Finset.range k, χ r := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, hshift q k]
      rw [hzero]
      ring
  have hN : N = k * (N / k) + N % k := by
    rw [add_comm, Nat.mod_add_div]
  conv_lhs => rw [hN]
  rw [Finset.sum_range_add, hmul, hzero, mul_zero, zero_add, hshift (N / k) (N % k)]

/-- A `k`-periodic function with zero mean has bounded partial sums. -/
lemma ch07_partial_sum_bounded [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    ∃ B : ℝ, ∀ N : ℕ, |∑ n ∈ Finset.range N, χ n| ≤ B := by
  refine ⟨∑ r ∈ Finset.range k, |χ r|, ?_⟩
  intro N
  rw [ch07_sum_range_eq_mod hprim.1.2.2.1 (ch07_sum_range_zero hk hprim hodd) N]
  refine le_trans (Finset.abs_sum_le_sum_abs χ (Finset.range (N % k))) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (le_of_lt (Nat.mod_lt N (by omega)))) (by
      intro x _ _; exact abs_nonneg _)

/-- Dirichlet's test: the ordered series `∑ χ(n)/n` converges. -/
lemma cauchySeq_chi_div [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N, χ n / n) := by
  obtain ⟨B, hB⟩ := ch07_partial_sum_bounded hk hprim hodd
  have hχ0 : χ 0 = 0 := (hprim.1.2.2.2.2.1 0).mpr (by simp only [Nat.gcd_zero_left]; omega)
  have hmono : Antitone (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    intro a b hab
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show a + 1 ≤ b + 1 by omega))
  have htend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hzb : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, χ (i + 1)‖ ≤ B := by
    intro n
    rw [Real.norm_eq_abs]
    have h : ∑ i ∈ Finset.range n, χ (i + 1) = ∑ j ∈ Finset.range (n + 1), χ j := by
      rw [Finset.sum_range_succ']
      simp [hχ0]
    rw [h]
    exact hB (n + 1)
  have hdir := Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded
    (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
    (z := fun i : ℕ => χ (i + 1)) (b := B) hmono htend hzb
  have hfun : (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), χ n / n)
      = fun N => ∑ i ∈ Finset.range N, (1 / ((i:ℝ)+1)) * χ (i+1) := by
    funext N
    rw [Finset.sum_range_succ']
    simp only [hχ0, zero_div, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    push_cast
    ring
  have hdir' : CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), χ n / n) := by
    rw [hfun]
    simpa only [smul_eq_mul] using hdir
  exact (cauchySeq_shift 1).mp hdir'


lemma hasSum_lTerm_of_hasSum [NeZero k] (hk : 3 ≤ k) (hchar : ch07Character k χ) (s : ℕ)
    {a : ℂ} (h : HasSum (fun n : ℕ => (χ n : ℂ)/(n:ℂ)^s) a) :
    HasSum (fun m : ℕ => (ch07LTerm k χ s m : ℂ)) a := by
  have h1 : HasSum (fun p : ℕ × Fin k =>
      (χ (p.1*k + (p.2:ℕ)) : ℂ)/(((p.1*k + (p.2:ℕ) : ℕ) : ℂ)^s)) a := by
    have := (Equiv.hasSum_iff (Nat.divModEquiv k).symm).mpr h
    convert this using 1
    ext p
    rfl
  have h2 : ∀ m, HasSum (fun c : Fin k =>
      (χ (m*k + (c:ℕ)) : ℂ)/(((m*k + (c:ℕ) : ℕ) : ℂ)^s)) (ch07LTerm k χ s m : ℂ) := by
    intro m
    have hfin := hasSum_fintype (fun c : Fin k =>
      (χ (m*k + (c:ℕ)) : ℂ)/(((m*k + (c:ℕ) : ℕ) : ℂ)^s))
    rwa [sum_fin_lTerm hk hchar s m] at hfin
  have h3 := h1.prod_fiberwise h2
  simpa [sum_fin_lTerm hk hchar] using h3


/-! ## The exponent-1 sine series and L-value -/

/-- The exponent-1 sine value is `π(1/2 - r/k)`. -/
lemma ch07SineValue_zero (k r : ℕ) :
    ch07SineValue k r 0 = Real.pi * (1/2 - (r:ℝ)/k) := by
  rw [ch07SineValue]
  have hb : ((Polynomial.bernoulli 1).map (algebraMap ℚ ℝ)).eval ((r:ℝ)/k)
      = (r:ℝ)/k - 1/2 := by
    rw [Polynomial.bernoulli_one]
    simp
  rw [hb]
  norm_num [Nat.factorial]
  ring

/-- Bounded partial sums of `sin(2πxn)`. -/
lemma sin_partial_sum_bounded {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ B : ℝ, ∀ N : ℕ, |∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * x * n)| ≤ B := by
  have hpx_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hpx_lt : Real.pi * x < Real.pi := by
    simpa using mul_lt_mul_of_pos_left hx1 Real.pi_pos
  have hsinpos : 0 < Real.sin ((2 * Real.pi * x) / 2) := by
    rw [show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
    exact Real.sin_pos_of_pos_of_lt_pi hpx_pos hpx_lt
  have hne : ∀ k : ℤ, (2 * Real.pi * x : ℝ) ≠ k * (2 * Real.pi) := by
    intro k hk
    have hxk : x = (k : ℝ) := by
      have h := congrArg (fun y : ℝ => y / (2 * Real.pi)) hk
      field_simp at h
      linarith
    have hk0 : (0:ℝ) < k := by linarith [hxk, hx0]
    have hk1 : (k:ℝ) < 1 := by linarith [hxk, hx1]
    have hk0' : 0 < k := by exact_mod_cast hk0
    have hk1' : k < (1:ℤ) := by exact_mod_cast hk1
    omega
  refine ⟨1 / Real.sin ((2 * Real.pi * x) / 2), ?_⟩
  intro N
  have h := Real.sum_sin N (a := 2 * Real.pi * x) hne 0
  simp only [add_zero] at h
  rw [h]
  rw [abs_div, abs_of_pos hsinpos, abs_mul]
  rw [div_le_div_iff_of_pos_right hsinpos]
  calc |Real.sin ((N:ℝ) * (2 * Real.pi * x) / 2)| *
        |Real.sin (((N:ℝ) - 1) * (2 * Real.pi * x) / 2)|
      ≤ 1 * 1 := by gcongr <;> exact Real.abs_sin_le_one _
    _ = 1 := by ring

/-- Dirichlet's test: the sine series `∑ sin(2πxn)/n` converges. -/
lemma cauchySeq_sin_natdiv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    CauchySeq (fun N : ℕ => ∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * x * n) / n) := by
  have hpx_pos : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hpx_lt : Real.pi * x < Real.pi := by
    simpa using mul_lt_mul_of_pos_left hx1 Real.pi_pos
  have hsinpos : 0 < Real.sin ((2 * Real.pi * x) / 2) := by
    rw [show (2 * Real.pi * x) / 2 = Real.pi * x by ring]
    exact Real.sin_pos_of_pos_of_lt_pi hpx_pos hpx_lt
  obtain ⟨B, hB⟩ := sin_partial_sum_bounded hx0 hx1
  have hmono : Antitone (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) := by
    intro a b hab
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast (show a + 1 ≤ b + 1 by omega))
  have htend : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hzb : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, Real.sin (2 * Real.pi * x * (i + 1))‖ ≤ B := by
    intro n
    rw [Real.norm_eq_abs]
    have hsum_eq : (∑ i ∈ Finset.range n, Real.sin (2 * Real.pi * x * (i + 1)))
        = ∑ i ∈ Finset.range (n + 1), Real.sin (2 * Real.pi * x * i) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, mul_zero, Real.sin_zero,
        zero_add, add_zero]
    rw [hsum_eq]
    exact hB (n + 1)
  have hdir := Antitone.cauchySeq_series_mul_of_tendsto_zero_of_bounded
    (f := fun n : ℕ => (1:ℝ)/((n:ℝ)+1))
    (z := fun i : ℕ => Real.sin (2 * Real.pi * x * (i + 1))) (b := B) hmono htend hzb
  have hfun : (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), Real.sin (2 * Real.pi * x * n) / n)
      = fun N => ∑ i ∈ Finset.range N, (1/((i:ℝ)+1)) * Real.sin (2 * Real.pi * x * (i+1)) := by
    funext N
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, Real.sin_zero, div_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    push_cast
    ring
  have hdir' : CauchySeq
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), Real.sin (2 * Real.pi * x * n) / n) := by
    rw [hfun]
    simpa only [smul_eq_mul] using hdir
  exact (cauchySeq_shift 1).mp hdir'

/-- The ordered sine series `∑_n sin(2πxn)/n` tends to `π(1/2 - x)`. -/
lemma tendsto_sin_natdiv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, Real.sin (2 * Real.pi * x * n) / n)
      atTop (𝓝 (Real.pi * (1/2 - x))) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_sin_natdiv hx0 hx1)
  have habel := Real.tendsto_tsum_powerSeries_nhdsWithin_lt
    (f := fun n : ℕ => Real.sin (2 * Real.pi * x * n) / n) hl
  have hval : ∀ᶠ r : ℝ in 𝓝[<] 1,
      (∑' n : ℕ, Real.sin (2 * Real.pi * x * n) / n * r^n)
        = (-Complex.log (1 - (r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I))).im := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr one_pos))]
      with r hr1 hr0
    have hs := hasSum_rpow_sin (x := x) (r := r)
      (Set.mem_Ioi.mp hr0).le (Set.mem_Iio.mp hr1)
    rw [← hs.tsum_eq]
    exact tsum_congr fun n => by ring
  have hlim : Tendsto
      (fun r : ℝ => (-Complex.log (1 - (r:ℂ) * Complex.exp ((2 * Real.pi * x) * Complex.I))).im)
      (𝓝[<] 1) (𝓝 l) := habel.congr' hval
  have hlim2 := tendsto_abel_sin hx0 hx1
  have hl' : l = Real.pi * (1/2 - x) := tendsto_nhds_unique hlim hlim2
  rw [hl'] at hl
  exact hl

/-- The exponent-1 sine sum over the period is `-π M₁/k`. -/
lemma sum_chi_sineValue_zero_real [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, χ r * ch07SineValue k r 0)
      = -(Real.pi * ch07Moment k χ 1 / (k:ℝ)) := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  simp_rw [ch07SineValue_zero]
  have hS1 : (∑ r ∈ Finset.range k, χ r * (Real.pi * (1/2 - (r:ℝ)/k)))
      = (Real.pi / 2) * (∑ r ∈ Finset.range k, χ r)
        - (Real.pi / (k:ℝ)) * (∑ r ∈ Finset.range k, χ r * (r:ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    field_simp
  rw [hS1, ch07_sum_range_zero hk hprim hodd]
  have hS2 : (∑ r ∈ Finset.range k, χ r * (r:ℝ)) = ch07PowerSum k χ 1 := by
    simp [ch07PowerSum, pow_one]
  rw [hS2, powerSum_eq_moment hk hprim.1 1]
  ring

/-- Complex form of `sum_chi_sineValue_zero_real`. -/
lemma sum_chi_sineValue_zero [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 0 : ℂ))
      = ((-(Real.pi * ch07Moment k χ 1 / (k:ℝ)) : ℝ) : ℂ) := by
  have h : (∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 0 : ℂ))
      = ∑ r ∈ Finset.range k, ((χ r * ch07SineValue k r 0 : ℝ) : ℂ) := by
    apply Finset.sum_congr rfl
    intro r hr
    push_cast
    ring
  rw [h, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (sum_chi_sineValue_zero_real hk hprim hodd)

/-- The exponent-1 value: `-iG/k · ∑_r χ(r)·π(1/2 - r/k) = π i G M₁/k²`. -/
lemma chi_series_value_one [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    (-Complex.I * (ch07Gauss k χ) / (k : ℂ)) *
        ∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 0 : ℂ)
      = (Real.pi : ℂ) * Complex.I / (k : ℂ)^2 * ch07Gauss k χ * (ch07Moment k χ 1 : ℂ) := by
  rw [sum_chi_sineValue_zero hk hprim hodd]
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  push_cast
  field_simp [hkC]

/-! ## The exponent-1 L-value -/

/-- Reindexing `∑_{m<M} ∑_{r<k} f(km+r) = ∑_{n<kM} f(n)`. -/
lemma sum_range_mul_range (M k : ℕ) (hk : 0 < k) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.range M, ∑ r ∈ Finset.range k, f (k * m + r))
      = ∑ n ∈ Finset.range (k * M), f n := by
  rw [← Finset.sum_product (f := fun x : ℕ × ℕ => f (k * x.1 + x.2))]
  refine Finset.sum_nbij (fun x : ℕ × ℕ => k * x.1 + x.2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx ⊢
    obtain ⟨hm, hr⟩ := hx
    have h1 : k * x.1 < k * M := Nat.mul_lt_mul_of_pos_left hm hk
    have h2 : k * x.1 + x.2 < k * x.1 + k := Nat.add_lt_add_left hr _
    have h3 : k * x.1 + k = k * (x.1 + 1) := by ring
    have h4 : k * (x.1 + 1) ≤ k * M := Nat.mul_le_mul_left k (by omega)
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at ha hb
    obtain ⟨ham, har⟩ := ha
    obtain ⟨hbm, hbr⟩ := hb
    have hm : a.1 = b.1 := by
      have h := congrArg (fun n => n / k) hab
      rw [Nat.mul_add_div hk a.1 a.2, Nat.mul_add_div hk b.1 b.2,
        Nat.div_eq_of_lt har, Nat.div_eq_of_lt hbr, Nat.add_zero, Nat.add_zero] at h
      exact h
    have hr' : a.2 = b.2 := by
      have h := congrArg (fun n => n % k) hab
      change (k * a.1 + a.2) % k = (k * b.1 + b.2) % k at h
      rw [Nat.add_comm (k * a.1) a.2, Nat.add_comm (k * b.1) b.2,
        Nat.add_mul_mod_self_left _ _ _, Nat.add_mul_mod_self_left _ _ _,
        Nat.mod_eq_of_lt har, Nat.mod_eq_of_lt hbr] at h
      exact h
    ext <;> assumption
  · intro n hn
    simp only [Finset.mem_coe, Finset.mem_range] at hn
    refine ⟨(n / k, n % k), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_range.mpr (by
          have h : n / k < (k * M) / k := Nat.div_lt_div_of_lt_of_dvd ⟨M, rfl⟩ hn
          rwa [Nat.mul_div_cancel_left M hk] at h)
      · exact Finset.mem_range.mpr (Nat.mod_lt _ hk)
    · exact Nat.div_add_mod n k
  · intro x hx
    rfl

/-- The ordered series `∑_n χ(n)/n` tends to `π i G M₁/k²`. -/
lemma tendsto_chi_partial_one [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (k * M), (χ n : ℂ) / (n:ℂ))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.I / (k : ℂ)^2 * ch07Gauss k χ * (ch07Moment k χ 1 : ℂ))) := by
  have hk0 : 0 < k := by omega
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hk0)
  have hkM : Tendsto (fun M : ℕ => k * M) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun a ha => le_trans ha (Nat.le_mul_of_pos_left a hk0)⟩
  have hχ0 : χ 0 = 0 := (hprim.1.2.2.2.2.1 0).mpr (by rw [Nat.gcd_zero_left]; omega)
  let c : ℂ := -Complex.I * (ch07Gauss k χ) / (k : ℂ)
  let u : ℕ → ℕ → ℂ := fun r M =>
    ∑ n ∈ Finset.range (k * M),
      (Real.sin (2 * Real.pi * (r:ℝ) * (n:ℝ) / (k:ℝ)) : ℂ) / (n:ℂ)
  let s : ℕ → ℂ := fun r =>
    if r = 0 then 0 else ((Real.pi * (1/2 - (r:ℝ)/k) : ℝ) : ℂ)
  have hfun : ∀ M : ℕ,
      (∑ n ∈ Finset.range (k * M), (χ n : ℂ) / (n:ℂ))
        = c * ∑ r ∈ Finset.range k, (χ r : ℂ) * u r M := by
    intro M
    calc
      (∑ n ∈ Finset.range (k * M), (χ n : ℂ) / (n:ℂ))
          = ∑ n ∈ Finset.range (k * M),
              c * ((ch07SineSum k χ n : ℂ) / (n:ℂ)) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [ch07_fourier hk hprim hodd n]
            simp only [c]
            ring
      _ = c * ∑ n ∈ Finset.range (k * M),
              ((ch07SineSum k χ n : ℂ) / (n:ℂ)) := by
            rw [Finset.mul_sum]
      _ = c * ∑ n ∈ Finset.range (k * M), ∑ r ∈ Finset.range k,
              ((χ r : ℂ) *
                (Real.sin (2 * Real.pi * (r:ℝ) * (n:ℝ) / (k:ℝ)) : ℂ) / (n:ℂ)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro n hn
            rw [ch07SineSum, Complex.ofReal_sum, Finset.sum_div]
            apply Finset.sum_congr rfl
            intro r hr
            push_cast
            ring
      _ = c * ∑ r ∈ Finset.range k, ∑ n ∈ Finset.range (k * M),
              ((χ r : ℂ) *
                (Real.sin (2 * Real.pi * (r:ℝ) * (n:ℝ) / (k:ℝ)) : ℂ) / (n:ℂ)) := by
            congr 1
            rw [Finset.sum_comm]
      _ = c * ∑ r ∈ Finset.range k, (χ r : ℂ) * u r M := by
            congr 1
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro n hn
            ring
  have hlim_u : ∀ r ∈ Finset.range k, Tendsto (fun M : ℕ => u r M) atTop (𝓝 (s r)) := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      dsimp only [s]
      rw [if_pos rfl]
      have hzero : ∀ M : ℕ, u 0 M = 0 := by
        intro M
        dsimp only [u]
        apply Finset.sum_eq_zero
        intro n hn
        simp
      rw [show (fun M : ℕ => u 0 M) = fun _ => 0 by funext M; exact hzero M]
      exact tendsto_const_nhds
    · have hrk : r < k := Finset.mem_range.mp hr
      have hrR : (0:ℝ) < r := by exact_mod_cast (Nat.pos_of_ne_zero hr0)
      have hx0 : 0 < (r:ℝ)/k := div_pos hrR (by exact_mod_cast hk0)
      have hx1 : (r:ℝ)/k < 1 := by
        rw [div_lt_one (by exact_mod_cast hk0)]
        exact_mod_cast hrk
      have hbase := tendsto_sin_natdiv hx0 hx1
      have hcomp := hbase.comp hkM
      have hmap : (fun M : ℕ => u r M) =
          fun M : ℕ => ((∑ n ∈ Finset.range (k*M),
            Real.sin (2*Real.pi*((r:ℝ)/k)*n)/n : ℝ) : ℂ) := by
        funext M
        dsimp only [u]
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro n hn
        have harg : 2 * Real.pi * (r:ℝ) * (n:ℝ) / (k:ℝ)
            = 2 * Real.pi * ((r:ℝ)/k) * (n:ℝ) := by
          field_simp [hkR]
        rw [harg]
        push_cast
        rfl
      rw [hmap, show s r = ((Real.pi * (1/2 - (r:ℝ)/k) : ℝ) : ℂ) by
        dsimp only [s]; rw [if_neg hr0]]
      exact (Complex.continuous_ofReal.tendsto _).comp hcomp
  have hlim : Tendsto (fun M : ℕ => ∑ r ∈ Finset.range k, (χ r : ℂ) * u r M) atTop
      (𝓝 (∑ r ∈ Finset.range k, (χ r : ℂ) * s r)) := by
    apply tendsto_finsetSum
    intro r hr
    exact (hlim_u r hr).const_mul (χ r : ℂ)
  have hlim2 : Tendsto (fun M : ℕ => ∑ n ∈ Finset.range (k*M), (χ n : ℂ)/(n:ℂ)) atTop
      (𝓝 (c * ∑ r ∈ Finset.range k, (χ r : ℂ) * s r)) := by
    have h := hlim.const_mul c
    rwa [show (fun M : ℕ => c * ∑ r ∈ Finset.range k, (χ r:ℂ) * u r M)
        = fun M : ℕ => ∑ n ∈ Finset.range (k*M), (χ n:ℂ)/(n:ℂ) by
      funext M; exact (hfun M).symm] at h
  have hval : (∑ r ∈ Finset.range k, (χ r : ℂ) * s r)
      = ∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 0 : ℂ) := by
    apply Finset.sum_congr rfl
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0
      dsimp only [s]
      rw [if_pos rfl, hχ0]
      simp
    · dsimp only [s]
      rw [if_neg hr0, ch07SineValue_zero]
  rw [hval] at hlim2
  have hfinal := chi_series_value_one hk hprim hodd
  rw [show c * ∑ r ∈ Finset.range k, (χ r : ℂ) * (ch07SineValue k r 0 : ℂ)
      = (Real.pi : ℂ) * Complex.I / (k:ℂ)^2 * ch07Gauss k χ * (ch07Moment k χ 1 : ℂ)
      from hfinal] at hlim2
  exact hlim2

/-- The `m`-th period block of the exponent-1 series is `O(1/m²)`. -/
lemma norm_lTerm_one_bound [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) {m : ℕ} (hm : 1 ≤ m) :
    |ch07LTerm k χ 1 m| ≤ (∑ r ∈ Finset.range k, |χ r| * (r:ℝ)) / (m:ℝ)^2 := by
  have hm0 : 0 < m := by omega
  have hkm0 : 0 < k * m := by positivity
  have hsum0 : (∑ r ∈ Finset.range k, χ r) = 0 := ch07_sum_range_zero hk hprim hodd
  have hstep : (ch07LTerm k χ 1 m)
      = ∑ r ∈ Finset.range k, χ r * (1/((k*m+r:ℕ):ℝ) - 1/((k*m:ℕ):ℝ)) := by
    rw [ch07LTerm]
    have hne : ∀ r ∈ Finset.range k, k*m + r ≠ 0 := by
      intro r hr
      have h1 : 1 ≤ k*m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have hs : ∀ r ∈ Finset.range k,
        (if k*m+r = 0 then 0 else χ r / ((k*m+r:ℕ):ℝ)^1)
          = χ r / ((k*m+r:ℕ):ℝ) := by
      intro r hr
      rw [if_neg (hne r hr), pow_one]
    rw [show (∑ r ∈ Finset.range k,
        (if k*m+r = 0 then 0 else χ r / ((k*m+r:ℕ):ℝ)^1))
        = ∑ r ∈ Finset.range k, χ r / ((k*m+r:ℕ):ℝ) by
      apply Finset.sum_congr rfl
      intro r hr
      exact hs r hr]
    have hzero : (∑ r ∈ Finset.range k, χ r / ((k*m:ℕ):ℝ)) = 0 := by
      rw [← Finset.sum_div, hsum0, zero_div]
    calc (∑ r ∈ Finset.range k, χ r / ((k*m+r:ℕ):ℝ))
        = (∑ r ∈ Finset.range k, χ r / ((k*m+r:ℕ):ℝ))
            - (∑ r ∈ Finset.range k, χ r / ((k*m:ℕ):ℝ)) := by rw [hzero, sub_zero]
      _ = ∑ r ∈ Finset.range k,
            (χ r / ((k*m+r:ℕ):ℝ) - χ r / ((k*m:ℕ):ℝ)) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ r ∈ Finset.range k,
            χ r * (1/((k*m+r:ℕ):ℝ) - 1/((k*m:ℕ):ℝ)) := by
            apply Finset.sum_congr rfl
            intro r hr
            ring
  rw [hstep]
  calc |∑ r ∈ Finset.range k,
        χ r * (1/((k*m+r:ℕ):ℝ) - 1/((k*m:ℕ):ℝ))|
      ≤ ∑ r ∈ Finset.range k,
          |χ r * (1/((k*m+r:ℕ):ℝ) - 1/((k*m:ℕ):ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range k,
          |χ r| * |1/((k*m+r:ℕ):ℝ) - 1/((k*m:ℕ):ℝ)| := by
          apply Finset.sum_congr rfl
          intro r hr
          rw [abs_mul]
    _ ≤ ∑ r ∈ Finset.range k, |χ r| * ((r:ℝ)/(m:ℝ)^2) := by
          apply Finset.sum_le_sum
          intro r hr
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hfrac : |1/((k*m+r:ℕ):ℝ) - 1/((k*m:ℕ):ℝ)|
              ≤ (r:ℝ)/(m:ℝ)^2 := by
            have hkmR : ((k*m:ℕ):ℝ) ≠ 0 := by positivity
            have hkmrR : ((k*m+r:ℕ):ℝ) ≠ 0 := by positivity
            have hdiff : 1/((k*m+r:ℕ):ℝ) - 1/((k*m:ℕ):ℝ)
                = -((r:ℝ)/(((k*m+r:ℕ):ℝ) * ((k*m:ℕ):ℝ))) := by
              field_simp [hkmR, hkmrR]
              push_cast
              ring
            rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
            have hmle : (m:ℝ) ≤ ((k*m:ℕ):ℝ) := by
              exact_mod_cast (show m ≤ k*m from by
                have : 1*m ≤ k*m := Nat.mul_le_mul_right m (by omega)
                simpa using this)
            have hmrle : (m:ℝ) ≤ ((k*m+r:ℕ):ℝ) := by
              exact_mod_cast (show m ≤ k*m+r from by
                have : 1*m ≤ k*m := Nat.mul_le_mul_right m (by omega)
                omega)
            have hm2 : (m:ℝ) * (m:ℝ) ≤ ((k*m+r:ℕ):ℝ) * ((k*m:ℕ):ℝ) :=
              mul_le_mul hmrle hmle (by positivity) (by positivity)
            have hrR : (0:ℝ) ≤ r := by positivity
            rw [pow_two, div_le_div_iff₀ (by positivity) (by positivity)]
            exact mul_le_mul_of_nonneg_left hm2 hrR
          exact hfrac
    _ = (∑ r ∈ Finset.range k, |χ r| * (r:ℝ)) / (m:ℝ)^2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro r hr
          ring

/-- The period blocks of the exponent-1 series are summable. -/
lemma summable_lTerm_one [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    Summable (fun m : ℕ => ‖(ch07LTerm k χ 1 m : ℂ)‖) := by
  let D : ℝ := ∑ r ∈ Finset.range k, |χ r| * (r:ℝ)
  have hg : Summable (fun m : ℕ => D / (m:ℝ)^2) := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num : 1 < 2)
    exact (h.mul_left D).congr (fun m => by ring)
  refine Summable.of_norm_bounded_eventually_nat hg ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  exact norm_lTerm_one_bound hk hprim hodd hm

/-- The exponent-1 L-value: `HasSum (fun m => ch07LTerm k χ 1 m) (π i G M₁/k²)`. -/
lemma hasSum_lTerm_one [NeZero k] (hk : 3 ≤ k) (hprim : ch07Primitive k χ)
    (hodd : χ (k - 1) = -1) :
    HasSum (fun m : ℕ => (ch07LTerm k χ 1 m : ℂ))
      ((Real.pi : ℂ) * Complex.I / (k : ℂ)^2 * ch07Gauss k χ * (ch07Moment k χ 1 : ℂ)) := by
  have hk0 : 0 < k := by omega
  have hχ0 : χ 0 = 0 := (hprim.1.2.2.2.2.1 0).mpr (by rw [Nat.gcd_zero_left]; omega)
  have hregroup : ∀ M : ℕ,
      (∑ m ∈ Finset.range M, (ch07LTerm k χ 1 m : ℂ))
        = ∑ n ∈ Finset.range (k * M), (χ n : ℂ)/(n:ℂ) := by
    intro M
    have hL : ∀ m ∈ Finset.range M, ∀ r ∈ Finset.range k,
        (if k*m+r = 0 then 0 else ((χ r / ((k*m+r:ℕ):ℝ)) : ℂ))
          = (if k*m+r = 0 then 0 else ((χ (k*m+r) : ℂ) / ((k*m+r:ℕ):ℂ))) := by
      intro m hm r hr
      by_cases h : k*m+r = 0
      · simp [h]
      · rw [if_neg h, if_neg h]
        have hχ : χ (k*m+r) = χ r := by
          rw [Nat.add_comm]; exact periodic_add_mul hprim.1.2.2.1 r m
        rw [hχ]
        push_cast
        ring
    calc (∑ m ∈ Finset.range M, (ch07LTerm k χ 1 m : ℂ))
        = ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range k,
            (if k*m+r = 0 then 0 else ((χ r / ((k*m+r:ℕ):ℝ)) : ℂ)) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [ch07LTerm, Complex.ofReal_sum]
          apply Finset.sum_congr rfl
          intro r hr
          by_cases h : k*m+r = 0
          · simp [h]
          · rw [if_neg h, if_neg h]
            push_cast
            ring
      _ = ∑ m ∈ Finset.range M, ∑ r ∈ Finset.range k,
            (if k*m+r = 0 then 0 else ((χ (k*m+r) : ℂ) / ((k*m+r:ℕ):ℂ))) := by
          apply Finset.sum_congr rfl
          intro m hm
          apply Finset.sum_congr rfl
          intro r hr
          exact hL m hm r hr
      _ = ∑ n ∈ Finset.range (k*M),
            (if n = 0 then 0 else ((χ n : ℂ)/(n:ℂ))) := by
          exact sum_range_mul_range M k hk0
            (fun n => if n = 0 then 0 else ((χ n : ℂ)/(n:ℂ)))
      _ = ∑ n ∈ Finset.range (k*M), (χ n : ℂ)/(n:ℂ) := by
          apply Finset.sum_congr rfl
          intro n hn
          by_cases h : n = 0
          · subst h
            simp [hχ0]
          · rw [if_neg h]
  have hsub := tendsto_chi_partial_one hk hprim hodd
  have hlim : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, (ch07LTerm k χ 1 m : ℂ))
      atTop (𝓝 ((Real.pi : ℂ) * Complex.I / (k:ℂ)^2 * ch07Gauss k χ * (ch07Moment k χ 1 : ℂ))) := by
    rw [show (fun M : ℕ => ∑ m ∈ Finset.range M, (ch07LTerm k χ 1 m : ℂ))
        = fun M : ℕ => ∑ n ∈ Finset.range (k*M), (χ n : ℂ)/(n:ℂ) by
      funext M; exact hregroup M]
    exact hsub
  exact hasSum_of_subseq_of_summable (summable_lTerm_one hk hprim hodd)
    tendsto_finset_range hlim

end RNotes.P2M.PartI.Lemma731


