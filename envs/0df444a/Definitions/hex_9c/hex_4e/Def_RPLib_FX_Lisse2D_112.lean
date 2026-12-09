-- Prove2me | Definitions.hex_9c.hex_4e.Def_RPLib_FX_Lisse2D_112
-- name    : RPLib_FX_Lisse2D_112
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:49:03.346109+00:00
-- url     : https://prove2.me/theorems/9c4e01dd-996d-51ec-9ea7-af485b86aa4c
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 112
-- statement:
--   File 112 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
--   * `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
--   * `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
--   * `S4.Def_RP_JacLaw_Nu`: S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`
--   * `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
--   * `S4.Def_RP_JacLaw_Assoc`: S4-JacLaw, file O8e: associativity of the law
--   * `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
--   * `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
--   * `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
--   * `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
--   * `S4.Def_RP_JacFrob_BrPsi`: S4-JacFrob, part BrPsi (bridge 5): `Pic(X-bar) ≃ Pic(F-bar / k-bar)`
--   * `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
--   * `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
--   * `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
--   * `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_e4.hex_1e.Def_RPLib_FX_Lisse2D_111

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 112

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S3.Zeta_B`: S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`
* `S4.Def_RP_CoreA_ZInt`: S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function
* `S4.Def_RP_PicDescent_E3`: S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers
* `S4.Def_RP_JacLaw_Nu`: S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`
* `S4.Def_RP_JacLaw_Law`: S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities
* `S4.Def_RP_JacLaw_Assoc`: S4-JacLaw, file O8e: associativity of the law
* `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
* `S4.Def_RP_JacComplete_AJPiece`: The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`
* `S4.Def_RP_JacComplete_AJGen`: The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`
* `S4.Def_RP_JacFrob_BrD`: S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count
* `S4.Def_RP_JacFrob_BrPsi`: S4-JacFrob, part BrPsi (bridge 5): `Pic(X-bar) ≃ Pic(F-bar / k-bar)`
* `S4.Def_RP_JacFrob_BrSig`: S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions
* `S4.Def_RP_EtLpsi_BrH1c`: S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`
* `S4.Def_RP_GOS_B_Tow`: S4-GOS-B, part Tow: the global character `Φ` and the tower identity
* `S4.Def_RP_GOS_C_RAT`: S4-GOS-C, part RAT: the projective line `𝔽_q(x)`
-/

set_option autoImplicit false

-- ===== S3.SB_GalA =====
section

/-!
# S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound

For a function field `E` over `Fq` that is Galois over `K = RatFunc Fq` with group `G`:
* `G` acts on `Rfin Fq E` (`galActRfin`), invariantly over `Fq[X]` (`isInvariant_poly`);
* an `L`-valued point `y` with `y ∘ g = Frob^m ∘ y` has a kernel `P` on which `g f ≡ f ^ (q ^ m)`
  (`valuation_twist_lt`), so twisted Stepanov bounds the number of such points
  (`card_twisted_le`): `N(g) ≤ ℓ0 (q ^ m + (2 g_E + 1) q ^ (m/2))`;
* if `ℓ0 ∣ m`, `N(g) = 0` unless `g` fixes the constant field (`fix_const_of_twist`).
-/

set_option autoImplicit false

open WithZero IsDedekindDomain Polynomial

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

variable (L : Type*) [Field L] [Algebra Fq L] [Finite L]

/-- **Twisted point bound.** `N(g) ≤ ℓ0 (Q0 ^ 2 + (2 g + 1) Q0)` when `φ = Frob_{Q0 ^ 2}`, `Q0 = p ^ k`,
`E` has a place `P0` of degree `ℓ0 = ℓ(0)` and `(g + ℓ0) ^ 2 < ℓ0 ^ 2 Q0`. -/
theorem card_twisted_le [Fintype (Places.Rfin Fq E →ₐ[Fq] L)] [DecidableEq (Places.Rfin Fq E →ₐ[Fq] L)]
    (g : E ≃ₐ[RatFunc Fq] E) (p : ℕ) [hp : Fact p.Prime] [CharP E p] (k Q0 : ℕ) (hQ0def : Q0 = p ^ k)
    (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Q0 ^ 2))
    (P0 : Places.Place Fq E) (hP0 : P0.deg = ellF Fq E 0)
    (hQ0 : (genusF Fq E + ellF Fq E 0) ^ 2 < ellF Fq E 0 ^ 2 * Q0) :
    (Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y).card ≤
      ellF Fq E 0 * (Q0 ^ 2 + (2 * genusF Fq E + 1) * Q0) := by
  classical
  set s := Finset.univ.filter fun y : Places.Rfin Fq E →ₐ[Fq] L => twist y g = φ.comp y with hs
  set T := s.image (Places.kerPlace Fq L) with hT
  set T' : Finset (Places.Place Fq E) := T.map Function.Embedding.inl with hT'
  set ℓ0 := ellF Fq E 0 with hℓ0
  set gE := genusF Fq E with hgE
  have hQ2 : Q0 ^ 2 = p ^ (k * 2) := by rw [hQ0def, ← pow_mul]
  have hℓpos : 1 ≤ ℓ0 := by
    rcases Nat.eq_zero_or_pos ℓ0 with h0 | h0
    · rw [h0] at hQ0; simp at hQ0
    · exact h0
  have hB : ℓ0 * Q0 + 2 * gE ≤ ℓ0 * (Q0 + 2 * gE) := by rw [mul_add]; nlinarith
  have hmain := twisted_stepanovF g p k Q0 hQ0def P0 hP0 (Q0 + 2 * gE) hB hQ0 T' (by
      intro P hP _ f hf
      rw [hT', Finset.mem_map] at hP
      obtain ⟨P', hP', rfl⟩ := hP
      rw [hT, Finset.mem_image] at hP'
      obtain ⟨y, hy, rfl⟩ := hP'
      rw [hs, Finset.mem_filter] at hy
      change (Places.kerPlace Fq L y).valuation E (g f - f ^ (Q0 ^ 2)) < 1
      rw [hQ2]
      refine valuation_twist_lt g _ p (k * 2) (fun b => ?_) f hf
      rw [← hQ2]
      exact sub_mem_kerPlace L g (Q0 ^ 2) φ hφ y hy.2 b)
  have hle := card_twisted_le_sum L g φ
  rw [← hs, ← hT] at hle
  have hsumT : ∑ P ∈ T, Places.deg Fq P = ∑ P ∈ T', P.deg := by
    rw [hT', Finset.sum_map]; rfl
  have hsplit : ∑ P ∈ T', P.deg ≤ ∑ P ∈ T'.erase P0, P.deg + ℓ0 := by
    by_cases hP0T : P0 ∈ T'
    · rw [← Finset.add_sum_erase _ _ hP0T, hP0, add_comm]
    · rw [Finset.erase_eq_of_notMem hP0T]; exact Nat.le_add_right _ _
  have hQ0pos : 0 < Q0 := hQ0def ▸ pow_pos hp.out.pos k
  have hS : ∑ P ∈ T'.erase P0, P.deg ≤ ℓ0 * ((Q0 - 1) + Q0 * (Q0 + 2 * gE)) := by
    refine Nat.le_of_mul_le_mul_left ?_ hQ0pos
    calc Q0 * ∑ P ∈ T'.erase P0, P.deg ≤ ℓ0 * (Q0 * (Q0 - 1) + Q0 ^ 2 * (Q0 + 2 * gE)) := hmain
      _ = Q0 * (ℓ0 * ((Q0 - 1) + Q0 * (Q0 + 2 * gE))) := by ring
  have hX : ℓ0 * (Q0 ^ 2 + (2 * gE + 1) * Q0) = ℓ0 * ((Q0 - 1) + Q0 * (Q0 + 2 * gE)) + ℓ0 := by
    obtain ⟨Q1, rfl⟩ : ∃ Q1, Q0 = Q1 + 1 := ⟨Q0 - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [hX]
  calc s.card ≤ ∑ P ∈ T, Places.deg Fq P := hle
    _ ≤ _ := by rw [hsumT]; exact hsplit.trans (Nat.add_le_add_right hS _)

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.Zeta_B =====
section

/-!
# S3-ZetaSB, O5 part B: the index `δ`, divisor classes and the counting formula for `A_n`

* `delta Fq F`: the least positive degree of a divisor; every divisor degree is a multiple of it, so
  `A_n = 0` unless `δ ∣ n` (`numEff_eq_zero_of_not_dvd`).
* `newton_delta`: the Newton identity compressed to multiples of `δ`.
* Divisor classes `Divisor ⧸ princ`. With full constant field (`constField Fq F = ⊥`), every class of degree
  `n ≥ 2g - 1` has `(q ^ (n + 1 - g) - 1) / (q - 1)` effective members and the number of such classes does not
  depend on `n ∈ δℕ`, whence `numEff_formula` : `(q - 1) A_n = h (q ^ (n + 1 - g) - 1)` and the linear recurrence
  `numEff_rec` : `A_{n+2δ} + q^δ A_n = (1 + q^δ) A_{n+δ}` for `δ ∣ n`, `n ≥ 2g - 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.ZetaSB

open Places RR

section Delta

end Delta

section Classes

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable {Fq F}

variable [DecidableEq (Divisor Fq F ⧸ princ Fq F)]

/-- `A_n (q - 1) = h_n (q ^ (n + 1 - g) - 1)` for `n ≥ 2g - 1`. -/
theorem numEff_mul (hk : constField Fq F = ⊥) {n : ℕ} (hn : 2 * (genusF Fq F : ℤ) - 1 ≤ n) :
    numEff Fq F n * (Fintype.card Fq - 1) =
      hcl Fq F n * (Fintype.card Fq ^ (n + 1 - genusF Fq F) - 1) := by
  rw [numEff, hcl, Finset.card_eq_sum_card_fiberwise (f := cls Fq F)
      (t := (effDivs Fq F n).image (cls Fq F)) (fun E hE => Finset.mem_image_of_mem _ hE),
    Finset.sum_mul, Finset.card_eq_sum_ones ((effDivs Fq F n).image (cls Fq F)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨E0, hE0, rfl⟩ := Finset.mem_image.mp hc
  rw [one_mul, card_fiber_mul hk hE0, ellF_of_mem hk hn hE0]

end Classes

section Formula

end Formula

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_CoreA_ZInt =====
section

/-!
# S4-CoreA, parts Z1 + Z2: the inverse roots of the zeta function

For a function field `F / Fq` with full constant field, `q = #Fq`, `g = genusF Fq F`, `A_n = numEff Fq F n`, and
ANY multiset `c ⊆ ℂ` with `N_m = 1 + q^m - Σ_i c_i^m` (`m ≥ 1`):
* `prod_eq_zeta_F` (Z1): `Π_i (1 - c_i X) = (1 - X)(1 - q X) Σ_n A_n X^n` in `ℂ⟦X⟧`;
* `exists_int_poly` (Z1): `Π_i (1 - c_i X)` has integer coefficients;
* `numEff_top'` (Z2): `(q - 1) A_{2g-2} = h (q^(g-1) - 1) + q^g - q^(g-1)` (`g ≥ 1`, `h = #Pic⁰`), from Riemann-Roch:
  a class of degree `2g - 2` has `ℓ = g` if it is canonical and `ℓ = g - 1` otherwise;
* **`card_eq_two_genus`** (Z2): if moreover `#c ≤ 2g`, then `#c = 2g`, `Π_i c_i = q^g`, and `Π_i (1 - c_i X)` is the
  image of an integer polynomial.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.CoreA

open Places RR ZetaSB PicDescent

section PS

open PowerSeries

end PS

section Concrete

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- `(q - 1) A_{2g-2} = #(classes of degree 2g-2 with an effective member) (q^(g-1) - 1) + q^g - q^(g-1)`. -/
theorem numEff_top [DecidableEq (Divisor Fq F ⧸ princ Fq F)] (hk : constField Fq F = ⊥) {W : Divisor Fq F}
    (hW : IsCanonicalF Fq F W) (hg : 1 ≤ genusF Fq F) :
    ((Fintype.card Fq : ℤ) - 1) * numEff Fq F (2 * genusF Fq F - 2) =
      hcl Fq F (2 * genusF Fq F - 2) * ((Fintype.card Fq : ℤ) ^ (genusF Fq F - 1) - 1) +
        ((Fintype.card Fq : ℤ) ^ genusF Fq F - (Fintype.card Fq : ℤ) ^ (genusF Fq F - 1)) := by
  set n := 2 * genusF Fq F - 2 with hn
  set I := (effDivs Fq F n).image (cls Fq F) with hI
  have hWI : cls Fq F W ∈ I := by
    have hpos : 0 < ellF Fq F W := by rw [ellF_canonical hk hW]; omega
    obtain ⟨f, hfL, hf0⟩ := Data.exists_ne_zero_of_ell_pos hpos
    refine Finset.mem_image.mpr ⟨Places.div f + W, mem_effDivs.mpr ⟨(mem_LF hf0).mp hfL, ?_⟩, cls_div_add hf0 W⟩
    rw [Divisor.deg_add, Places.deg_div hf0, zero_add, degF_canonical hk hW, hn]
    omega
  have hterm : ∀ C ∈ I, ((((effDivs Fq F n).filter fun E => cls Fq F E = C).card : ℕ) : ℤ) *
      ((Fintype.card Fq : ℤ) - 1) = ((Fintype.card Fq : ℤ) ^ (genusF Fq F - 1) - 1) +
        if C = cls Fq F W then (Fintype.card Fq : ℤ) ^ genusF Fq F - (Fintype.card Fq : ℤ) ^ (genusF Fq F - 1)
        else 0 := by
    intro C hC
    obtain ⟨E0, hE0, rfl⟩ := Finset.mem_image.mp hC
    have h := card_fiber_mul hk hE0
    have hq0 : 1 ≤ Fintype.card Fq := Fintype.card_pos
    have hq1 : 1 ≤ Fintype.card Fq ^ ellF Fq F E0 := Nat.one_le_pow _ _ Fintype.card_pos
    zify [hq0, hq1] at h
    rw [h]
    have hdeg : Divisor.deg E0 = 2 * (genusF Fq F : ℤ) - 2 := by
      rw [(mem_effDivs.mp hE0).2, hn]
      omega
    split_ifs with hc
    · rw [ellF_of_cls_eq hk hW hc]
      ring
    · have h1 := ellF_of_cls_ne hk hW hdeg hc
      have h2 : ellF Fq F E0 = genusF Fq F - 1 := by omega
      rw [h2]
      ring
  rw [numEff, Finset.card_eq_sum_card_fiberwise (f := cls Fq F) (t := I) (fun E hE => Finset.mem_image_of_mem _ hE)]
  push_cast
  rw [mul_comm ((Fintype.card Fq : ℤ) - 1), Finset.sum_mul, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.sum_ite_eq' I (cls Fq F W), if_pos hWI, nsmul_eq_mul, hcl, ← hI]

end Concrete

end RamanujanPetersson.CoreA


end

-- ===== S4.Def_RP_PicDescent_E3 =====
section

/-!
# S4-PicDescent, part E3: `Pic(X̄)` as a direct limit, descent `Pic(X_m) = Pic(X̄)^(π^m)`, class numbers

`X̄ = F̄ ⊗ K` is modelled inside `Ω` (algebraically closed) as the union of the constant field extensions
`F_n = Fc Fq F Ω n`; the levels `lev j = (j+1)!` are cofinal for divisibility.
* `PicBar Ω hk`: the direct limit of `Pic(F_{lev j})` along the conorm maps `tr` (= `conNN`), i.e. `Pic(X̄)`;
* `piBar`: the arithmetic Frobenius `π` (`x ↦ x ^ q` on the constants) acting on `Pic(X̄)`;
* `degBar`, `PicBar0 = ker degBar` (`Pic⁰(X̄)`);
* `toBar m : Pic(F_m) →+ Pic(X̄)`, injective, with image `fixedBar m = Pic(X̄)^(π^m)`:
  **`picBarEquiv m : Pic(F_m) ≃+ Pic(X̄)^(π^m)`**, **`pic0BarEquiv m : Pic⁰(F_m) ≃+ Pic⁰(X̄)^(π^m)`**;
* the base level: `picBaseEquiv : Pic(F) ≃+ Pic(X̄)^π`, `pic0BaseEquiv : Pic⁰(F) ≃+ Pic⁰(X̄)^π`;
* `classNumber_bar`: `#Pic⁰(X̄)^(π^m) = h_m = L_m(1) = Π (1 - ω_i ^ m)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial
open IsDedekindDomain Polynomial

namespace RamanujanPetersson.PicDescent

open Places ZetaSB

section Bar

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable {Ω : Type*} [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable (hk : constField Fq F = ⊥)

variable (Ω) in
/-- **`Pic(X̄)`**, `X̄ = F̄ ⊗ K`: the direct limit of `Pic(F_n)` along the conorm maps. -/
abbrev PicBar : Type _ := AddCommGroup.DirectLimit (PicL Fq F Ω) (tr Ω hk)

variable (Ω) in
/-- The class of a level-`(j+1)!` divisor class in `Pic(X̄)`. -/
noncomputable abbrev ofBar (j : ℕ) : PicL Fq F Ω j →+ PicBar Ω hk :=
  AddCommGroup.DirectLimit.of (PicL Fq F Ω) (tr Ω hk) j

theorem ofBar_injective (j : ℕ) : Function.Injective (ofBar Ω hk j) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨k, hjk, h0⟩ := AddCommGroup.DirectLimit.of.zero_exact j x hx
  exact tr_injective hk hjk (h0.trans (map_zero _).symm)

/-! ### The arithmetic Frobenius on `Pic(X̄)` -/

variable (Ω) in
/-- **The arithmetic Frobenius `π`** (`x ↦ x ^ q` on the constants) acting on `Pic(X̄)`. -/
noncomputable def piBar : PicBar Ω hk →+ PicBar Ω hk :=
  AddCommGroup.DirectLimit.map (fun j => frobN Ω hk (lev j)) fun i j h => by
    refine AddMonoidHom.ext fun x => ?_
    have : Fact (lev i ∣ lev j) := ⟨lev_dvd h⟩
    show frobN Ω hk (lev j) (tr Ω hk i j h x) = tr Ω hk i j h (frobN Ω hk (lev i) x)
    rw [tr_apply hk h x, tr_apply hk h]
    exact frobN_conNN hk x

theorem piBar_of (j : ℕ) (y : PicL Fq F Ω j) :
    piBar Ω hk (ofBar Ω hk j y) = ofBar Ω hk j (frobN Ω hk (lev j) y) :=
  AddCommGroup.DirectLimit.map_apply_of _ _ y

theorem piBar_iterate_of (k j : ℕ) (y : PicL Fq F Ω j) :
    (piBar Ω hk)^[k] (ofBar Ω hk j y) = ofBar Ω hk j ((frobN Ω hk (lev j))^[k] y) :=
  (Function.Semiconj.iterate_right (f := ofBar Ω hk j) (ga := frobN Ω hk (lev j)) (gb := piBar Ω hk)
    (fun y => (piBar_of hk j y).symm) k y).symm

variable (Ω) in
/-- `Pic(X̄)^(π^m)`. -/
noncomputable def fixedBar (m : ℕ) : AddSubgroup (PicBar Ω hk) where
  carrier := {x | (piBar Ω hk)^[m] x = x}
  add_mem' := fun {a b} (ha : (piBar Ω hk)^[m] a = a) (hb : (piBar Ω hk)^[m] b = b) => by
    show (piBar Ω hk)^[m] (a + b) = a + b
    rw [iterate_map_add, ha, hb]
  zero_mem' := by
    show (piBar Ω hk)^[m] 0 = 0
    exact iterate_map_zero _ _
  neg_mem' := fun {a} (ha : (piBar Ω hk)^[m] a = a) => by
    show (piBar Ω hk)^[m] (-a) = -a
    rw [iterate_map_neg, ha]

theorem mem_fixedBar (m : ℕ) (x : PicBar Ω hk) : x ∈ fixedBar Ω hk m ↔ (piBar Ω hk)^[m] x = x := Iff.rfl

/-! ### Degree and `Pic⁰(X̄)` -/

variable (Ω) in
/-- The degree on `Pic(X̄)`. -/
noncomputable def degBar : PicBar Ω hk →+ ℤ :=
  AddCommGroup.DirectLimit.lift (PicL Fq F Ω) (tr Ω hk) ℤ
    (fun j => degPic (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) fun i j h x => by
      have : Fact (lev i ∣ lev j) := ⟨lev_dvd h⟩
      rw [tr_apply hk h x]
      exact degPic_conNN hk x

theorem degBar_of (j : ℕ) (y : PicL Fq F Ω j) :
    degBar Ω hk (ofBar Ω hk j y) = degPic (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)) y :=
  AddCommGroup.DirectLimit.lift_of _ _ _ j y

variable (Ω) in
/-- **`Pic⁰(X̄)`**. -/
noncomputable def PicBar0 : AddSubgroup (PicBar Ω hk) := (degBar Ω hk).ker

theorem mem_PicBar0 (z : PicBar Ω hk) : z ∈ PicBar0 Ω hk ↔ degBar Ω hk z = 0 := AddMonoidHom.mem_ker

/-! ### `Pic(F_m) → Pic(X̄)` and descent -/

variable (Ω) in
/-- `Pic(F_m) →+ Pic(X̄)`: conorm to level `(m+1)!`, then into the limit. -/
noncomputable def toBar (m : ℕ) [NeZero m] : Pic (Lc Fq Ω m) (Fc Fq F Ω m) →+ PicBar Ω hk :=
  haveI : Fact (m ∣ lev m) := ⟨dvd_lev (NeZero.pos m) le_rfl⟩
  (ofBar Ω hk m).comp (conNN Ω hk m (lev m))

theorem toBar_apply (m : ℕ) [NeZero m] (x : Pic (Lc Fq Ω m) (Fc Fq F Ω m)) [Fact (m ∣ lev m)] :
    toBar Ω hk m x = ofBar Ω hk m (conNN Ω hk m (lev m) x) := rfl

/-- `toBar` computed at any level `j ≥ m`. -/
theorem toBar_eq (m : ℕ) [NeZero m] {j : ℕ} (hj : m ≤ j) (x : Pic (Lc Fq Ω m) (Fc Fq F Ω m))
    [Fact (m ∣ lev j)] : toBar Ω hk m x = ofBar Ω hk j (conNN Ω hk m (lev j) x) := by
  have : Fact (m ∣ lev m) := ⟨dvd_lev (NeZero.pos m) le_rfl⟩
  have : Fact (lev m ∣ lev j) := ⟨lev_dvd hj⟩
  rw [toBar_apply hk m x, ← conNN_trans (N := lev m) (M := lev j) hk x, ← tr_apply hk hj]
  exact (AddCommGroup.DirectLimit.of_f hj _).symm

theorem toBar_injective (m : ℕ) [NeZero m] : Function.Injective (toBar Ω hk m) := by
  have : Fact (m ∣ lev m) := ⟨dvd_lev (NeZero.pos m) le_rfl⟩
  intro x y hxy
  rw [toBar_apply hk m x, toBar_apply hk m y] at hxy
  exact conNN_injective hk (ofBar_injective hk m hxy)

theorem degBar_toBar (m : ℕ) [NeZero m] (x : Pic (Lc Fq Ω m) (Fc Fq F Ω m)) :
    degBar Ω hk (toBar Ω hk m x) = degPic (Lc Fq Ω m) (Fc Fq F Ω m) x := by
  have : Fact (m ∣ lev m) := ⟨dvd_lev (NeZero.pos m) le_rfl⟩
  rw [toBar_apply hk m x, degBar_of, degPic_conNN hk x]

theorem toBar_mem_PicBar0 (m : ℕ) [NeZero m] (x : Pic (Lc Fq Ω m) (Fc Fq F Ω m)) :
    toBar Ω hk m x ∈ PicBar0 Ω hk ↔ x ∈ Pic0 (Lc Fq Ω m) (Fc Fq F Ω m) := by
  rw [mem_PicBar0, degBar_toBar]
  exact AddMonoidHom.mem_ker.symm

section Descent

variable [IsAlgClosed Ω]

theorem toBar_mem (m : ℕ) [NeZero m] (x : Pic (Lc Fq Ω m) (Fc Fq F Ω m)) :
    toBar Ω hk m x ∈ fixedBar Ω hk m := by
  have : Fact (m ∣ lev m) := ⟨dvd_lev (NeZero.pos m) le_rfl⟩
  rw [mem_fixedBar, toBar_apply hk m x, piBar_iterate_of, frobN_iterate_conNN hk x]

/-- **Descent**: a class of `Pic(X̄)` fixed by `π ^ m` comes from `Pic(F_m)`. -/
theorem exists_toBar_eq (m : ℕ) [NeZero m] (z : PicBar Ω hk) (hz : z ∈ fixedBar Ω hk m) :
    ∃ x : Pic (Lc Fq Ω m) (Fc Fq F Ω m), toBar Ω hk m x = z := by
  revert hz
  refine AddCommGroup.DirectLimit.induction_on z fun j y => ?_
  intro hz
  change ofBar Ω hk j y ∈ fixedBar Ω hk m at hz
  change ∃ x : Pic (Lc Fq Ω m) (Fc Fq F Ω m), toBar Ω hk m x = ofBar Ω hk j y
  have hjj : j ≤ max j m := le_max_left j m
  have hmj : m ≤ max j m := le_max_right j m
  have e : ofBar Ω hk j y = ofBar Ω hk (max j m) (tr Ω hk j (max j m) hjj y) :=
    (AddCommGroup.DirectLimit.of_f hjj y).symm
  rw [e] at hz ⊢
  generalize tr Ω hk j (max j m) hjj y = y' at hz ⊢
  rw [mem_fixedBar, piBar_iterate_of] at hz
  have hz' := ofBar_injective hk _ hz
  have : Fact (m ∣ lev (max j m)) := ⟨dvd_lev (NeZero.pos m) hmj⟩
  obtain ⟨x, hx⟩ := exists_conNN_eq hk y' hz'
  exact ⟨x, by rw [toBar_eq hk m hmj x, hx]⟩

variable (Ω) in
/-- **Galois descent for `Pic⁰` over `X̄`**: `Pic⁰(F_m) ≃+ Pic⁰(X̄)^(π^m)`. -/
noncomputable def pic0BarEquiv (m : ℕ) [NeZero m] :
    Pic0 (Lc Fq Ω m) (Fc Fq F Ω m) ≃+ (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)) :=
  AddEquiv.ofBijective
    ({ toFun := fun x => ⟨toBar Ω hk m x.1,
          AddSubgroup.mem_inf.2 ⟨toBar_mem hk m x.1, (toBar_mem_PicBar0 hk m x.1).2 x.2⟩⟩
       map_zero' := Subtype.ext (map_zero (toBar Ω hk m))
       map_add' := fun x y => Subtype.ext (map_add (toBar Ω hk m) x.1 y.1) } :
      Pic0 (Lc Fq Ω m) (Fc Fq F Ω m) →+ (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)))
    ⟨fun x y hxy => Subtype.ext (toBar_injective hk m (congrArg Subtype.val hxy)), fun z => by
      obtain ⟨h1, h2⟩ := AddSubgroup.mem_inf.1 z.2
      obtain ⟨x, hx⟩ := exists_toBar_eq hk m z.1 h1
      have hx0 : x ∈ Pic0 (Lc Fq Ω m) (Fc Fq F Ω m) := by
        rw [← toBar_mem_PicBar0 hk m x, hx]
        exact h2
      exact ⟨⟨x, hx0⟩, Subtype.ext hx⟩⟩

theorem pic0BarEquiv_apply (m : ℕ) [NeZero m] (x : Pic0 (Lc Fq Ω m) (Fc Fq F Ω m)) :
    (pic0BarEquiv Ω hk m x : PicBar Ω hk) = toBar Ω hk m x := rfl

/-! ### The base level `m = 1` and class numbers -/

theorem card_fixedBar0 (m : ℕ) [NeZero m] :
    Nat.card (fixedBar Ω hk m ⊓ PicBar0 Ω hk : AddSubgroup (PicBar Ω hk)) =
      Nat.card (Pic0 (Lc Fq Ω m) (Fc Fq F Ω m)) :=
  (Nat.card_congr (pic0BarEquiv Ω hk m).toEquiv).symm

end Descent

end Bar

end RamanujanPetersson.PicDescent


end

-- ===== S4.Def_RP_JacLaw_Nu =====
section

/-!
# S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`

For choice data `D : NuData K F d` (`N = d + g`), `D.Rg = Sym^d(B)[1/good]` is the coordinate ring of the basic
open `D(good)`. At a point `x` of it with image `y = yOf x` in `Sym^d`, `A = liftTuple y` are `d` distinct
points, `s = sec y` spans `L(N P∞ - A)` and has `N` simple zeros `zeroFin s ⊇ A`; `ν(A) = Z(s) - A` is the
finset `nuSet x` of `g` points. The norms `N(w)(ν(A)) = ∏_{P ∈ ν(A)} w(P)` are the regular functions
`nrm w = (-1)^g coeff_0 ((Δ_1⁻¹ Δ_{X-w}) /ₘ ∏_{i}(X - w(a_i)))` on `D(good)` (`apply_nrm`), so the morphism
criterion (`liftPts`) gives `nuMap : Sym^g(B) →ₐ D.Rg` with points `nuPt x = ν(A)` (`comp_nuMap`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Nu

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

variable {d : ℕ} (D : NuData K F d)

theorem apply_nrm (x : D.Rg →ₐ[K] K) (w : Places.Rfin K F) : x (D.nrm w) = ∏ φ ∈ D.nuSet x, φ w := by
  classical
  have hy := D.yOf_good x
  have h := apply_divByMonic_coeff x (D.isUnit_pres w).unit _ _ ((monic_monPoly w).map _) _ _ (injective_lift hy)
    (lift_mem_zeroFin hy) (fun φ => φ w) (D.map_det_Rg x w) (D.map_monPoly_Rg x w)
  have e : zeroFin (k := K) (D.sec (D.yOf x)) \ Finset.univ.image (liftTuple (D.yOf x)) = D.nuSet x := rfl
  rw [e, card_nuSet] at h
  rw [nrm]
  exact h

theorem exists_nrm (w : Places.Rfin K F) : ∃ r : D.Rg, ∀ x, x r = D.nuPt x (normS K w) :=
  ⟨D.nrm w, fun x => by rw [apply_nrm, nuPt_normS]⟩

/-- **The negation map** `ν : D(good) → Sym^g`, `A ↦ Z(s_A) - A`. -/
noncomputable def nuMap : SymRing K (Places.Rfin K F) (genusFK K F) →ₐ[K] D.Rg :=
  liftPts D.nuPt D.exists_nrm

theorem comp_nuMap (x : D.Rg →ₐ[K] K) : x.comp D.nuMap = D.nuPt x :=
  comp_liftPts _ _ x

end NuData

end Nu

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Law =====
section

/-!
# S4-JacLaw, file O8c: the law maps `m`, `r` and the inverse identities

* `eq_of_ptSet_eq`: reduced points of `Sym^n` with the same support are equal.
* `back_mr`, `back_rm` (supports, two swap steps each): `r(a, m(a,b)) = b` and `m(a, r(a,c)) = c`.
* Generic source `T` (reduced, f.g.): `mOut D3 D2 c0 c1 φa φb : Sym^g → T[1/u3][1/u2]` with points
  `ν2(ν3(a + b + c0) + c1)`, and `rOut D3 D2 c0 c1 φa φc` with points `ν3(a + ν2(c + c1) + c0)` (the inverse
  `l(c,b)` of the other translation is `rOut` with `φa := φb` and its own data); point lemmas `pts_mOut`, `pts_rOut`.
* Composite identities at points: `r_mOut`, `l_mOut`, `m_rOut`, `m_lOut`.
* `LawData K F`: padding tuples and six choice data (roles m, r, l at levels 3 and 2, same `Hn` per level).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

open Classical in
/-- `r(a, m(a,b)) = b` on supports: `y3 = A ⊔ B ⊔ C0`, `y2 = ν3(y3) ∪ C1`, `y2' = ν2(y2) ∪ C1`,
`y3' = A ∪ ν2'(y2') ∪ C0` ⇒ `ν3'(y3') = B`. -/
theorem back_mr {d3 d2 r3 r2 : ℕ} (hd3 : d3 = genusFK K F + genusFK K F + r3) (hd2 : d2 = genusFK K F + r2)
    {D3 D3' : NuData K F d3} {D2 D2' : NuData K F d2} (h3 : D3'.Hn = D3.Hn) (h2 : D2'.Hn = D2.Hn)
    {y3 y3' : SymRing K (Places.Rfin K F) d3 →ₐ[K] K} {y2 y2' : SymRing K (Places.Rfin K F) d2 →ₐ[K] K}
    (hy3 : y3 D3.good ≠ 0) (hy2 : y2 D2.good ≠ 0) (hy2' : y2' D2'.good ≠ 0) (hy3' : y3' D3'.good ≠ 0)
    {A Bs C0 C1 : Finset (Places.Rfin K F →ₐ[K] K)} (hA : A.card ≤ genusFK K F) (hB : Bs.card ≤ genusFK K F)
    (hC0 : C0.card ≤ r3) (hC1 : C1.card ≤ r2) (e3 : ptSet y3 = A ∪ Bs ∪ C0) (e2 : ptSet y2 = D3.nuF y3 ∪ C1)
    (e2' : ptSet y2' = D2.nuF y2 ∪ C1) (e3' : ptSet y3' = A ∪ D2'.nuF y2' ∪ C0) : D3'.nuF y3' = Bs := by
  have hE := card_nuF hy3
  obtain ⟨hdE, -, -⟩ := disjoint_of_card_union hE.le hC1 (by rw [← e2, card_ptSet hy2, hd2])
  have s1 : D2'.nuF y2' = D3.nuF y3 :=
    swap_step (P := C1) (Q := D3.nuF y3) (by omega) h2 hy2 hy2' (by rw [e2, Finset.union_comm]) hdE.symm
      (by rw [e2', Finset.union_comm])
  have hAB : (A ∪ Bs).card ≤ genusFK K F + genusFK K F := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨hABC, hABc, -⟩ := disjoint_of_card_union hAB hC0 (by rw [← e3, card_ptSet hy3, hd3])
  obtain ⟨hAB', -, -⟩ := disjoint_of_card_union hA hB hABc
  exact swap_step (P := A ∪ C0) (Q := Bs) (by omega) h3 hy3 hy3' (by rw [e3, Finset.union_right_comm])
    (Finset.disjoint_union_left.2 ⟨hAB', (Finset.disjoint_union_left.1 hABC).2.symm⟩)
    (by rw [e3', s1, Finset.union_right_comm])

open Classical in
/-- `m(a, r(a,c)) = c` on supports: `y2 = C ⊔ C1`, `y3 = A ∪ ν2(y2) ∪ C0`, `y3' = A ∪ ν3(y3) ∪ C0`,
`y2' = ν3'(y3') ∪ C1` ⇒ `ν2'(y2') = C`. -/
theorem back_rm {d3 d2 r3 r2 : ℕ} (hd3 : d3 = genusFK K F + genusFK K F + r3) (hd2 : d2 = genusFK K F + r2)
    {D3 D3' : NuData K F d3} {D2 D2' : NuData K F d2} (h3 : D3'.Hn = D3.Hn) (h2 : D2'.Hn = D2.Hn)
    {y3 y3' : SymRing K (Places.Rfin K F) d3 →ₐ[K] K} {y2 y2' : SymRing K (Places.Rfin K F) d2 →ₐ[K] K}
    (hy2 : y2 D2.good ≠ 0) (hy3 : y3 D3.good ≠ 0) (hy3' : y3' D3'.good ≠ 0) (hy2' : y2' D2'.good ≠ 0)
    {A Cs C0 C1 : Finset (Places.Rfin K F →ₐ[K] K)} (hA : A.card ≤ genusFK K F) (hC : Cs.card ≤ genusFK K F)
    (hC0 : C0.card ≤ r3) (hC1 : C1.card ≤ r2) (e2 : ptSet y2 = Cs ∪ C1) (e3 : ptSet y3 = A ∪ D2.nuF y2 ∪ C0)
    (e3' : ptSet y3' = A ∪ D3.nuF y3 ∪ C0) (e2' : ptSet y2' = D3'.nuF y3' ∪ C1) : D2'.nuF y2' = Cs := by
  have hE := card_nuF hy2
  have hAE : (A ∪ D2.nuF y2).card ≤ genusFK K F + genusFK K F := (Finset.card_union_le _ _).trans (by omega)
  obtain ⟨hAEC, hAEc, -⟩ := disjoint_of_card_union hAE hC0 (by rw [← e3, card_ptSet hy3, hd3])
  obtain ⟨hAE', -, -⟩ := disjoint_of_card_union hA hE.le hAEc
  have s1 : D3'.nuF y3' = D2.nuF y2 :=
    swap_step (P := A ∪ C0) (Q := D2.nuF y2) (by omega) h3 hy3 hy3' (by rw [e3, Finset.union_right_comm])
      (Finset.disjoint_union_left.2 ⟨hAE', (Finset.disjoint_union_left.1 hAEC).2.symm⟩)
      (by rw [e3', Finset.union_right_comm])
  obtain ⟨hdC, -, -⟩ := disjoint_of_card_union hC hC1 (by rw [← e2, card_ptSet hy2, hd2])
  exact swap_step (P := C1) (Q := Cs) (by omega) h2 hy2 hy2' (by rw [e2, Finset.union_comm]) hdC.symm
    (by rw [e2', s1, Finset.union_comm])

end NuData

section Maps

end Maps

section Comp

end Comp

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Assoc =====
section

/-!
# S4-JacLaw, file O8e: associativity of the law

* `const_of_mem` (`ℓ(ν(y)) = 1`): at a good `y`, every `f ∈ L(Zdiv (nuF y))` is constant
  (`f · sec y ∈ L(Hn) ∩ B` vanishes on the points of `y`, so it is a multiple of `sec y`).
* `eq_nuF_of_div`: `div u = Zdiv S - Zdiv (nuF y)` with `u ≠ 0` forces `S = nuF y`.
* `div_sec3`, `div_sec2`: the divisor of a good section split along a decomposition of the support.
* **`assoc_sets`**: four `m`-instances with the same data, `m(m(a,b),c)` and `m(a,m(b,c))` have the same support
  (`u = t3 t1 s4 s2 / (s3 s1 t4 t2)` has `div u = Zdiv f - Zdiv f'`).
* **`assoc_mOut`**: associativity at points of the targets of `mOut`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Assoc

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

variable {d : ℕ} {D : NuData K F d} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

/-- A function with divisor `Zdiv S - Zdiv (nuF y)` is constant, so `S = nuF y`. -/
theorem eq_nuF_of_div (hd : genusFK K F ≤ d + 1) (hy : y D.good ≠ 0) {u : F} (hu : u ≠ 0)
    {S : Finset (Places.Rfin K F →ₐ[K] K)}
    (h : (PlacesK.div u : Places.Divisor K F) = Zdiv S - Zdiv (D.nuF y)) : S = D.nuF y := by
  have hmem : u ∈ LFK K F (Zdiv (D.nuF y)) := by
    rw [mem_LFK hu, h, sub_add_cancel]; exact Zdiv_nonneg S
  obtain ⟨c, rfl⟩ := const_of_mem hd hy hmem
  have h0 : (PlacesK.div (algebraMap K F c) : Places.Divisor K F) = 0 :=
    (PlacesK.div_eq_zero_iff (K := K) (F := F) hu).2 ((Places.constField K F).algebraMap_mem c)
  rw [h0, eq_comm, sub_eq_zero] at h
  exact Zdiv_injective h

/-- **Associativity on supports.** `M1 = m(a,b)`, `M2 = m(b,c)`, `f = m(M1,c)`, `f' = m(a,M2)` (same data). -/
theorem assoc_sets {r3 r2 : ℕ} {D3 : NuData K F (genusFK K F + genusFK K F + r3)}
    {D2 : NuData K F (genusFK K F + r2)}
    {y31 y32 y33 y34 : SymRing K (Places.Rfin K F) (genusFK K F + genusFK K F + r3) →ₐ[K] K}
    {y21 y22 y23 y24 : SymRing K (Places.Rfin K F) (genusFK K F + r2) →ₐ[K] K}
    (h31 : y31 D3.good ≠ 0) (h32 : y32 D3.good ≠ 0) (h33 : y33 D3.good ≠ 0) (h34 : y34 D3.good ≠ 0)
    (h21 : y21 D2.good ≠ 0) (h22 : y22 D2.good ≠ 0) (h23 : y23 D2.good ≠ 0) (h24 : y24 D2.good ≠ 0)
    {A Bs C C0 C1 : Finset (Places.Rfin K F →ₐ[K] K)} (hA : A.card ≤ genusFK K F) (hB : Bs.card ≤ genusFK K F)
    (hC : C.card ≤ genusFK K F) (hC0 : C0.card ≤ r3) (hC1 : C1.card ≤ r2)
    (e31 : ptSet y31 = A ∪ Bs ∪ C0) (e21 : ptSet y21 = D3.nuF y31 ∪ C1)
    (e32 : ptSet y32 = Bs ∪ C ∪ C0) (e22 : ptSet y22 = D3.nuF y32 ∪ C1)
    (e33 : ptSet y33 = D2.nuF y21 ∪ C ∪ C0) (e23 : ptSet y23 = D3.nuF y33 ∪ C1)
    (e34 : ptSet y34 = A ∪ D2.nuF y22 ∪ C0) (e24 : ptSet y24 = D3.nuF y34 ∪ C1) :
    D2.nuF y23 = D2.nuF y24 := by
  have d31 := div_sec3 h31 hA hB hC0 e31
  have d32 := div_sec3 h32 hB hC hC0 e32
  have d33 := div_sec3 h33 (card_nuF h21).le hC hC0 e33
  have d34 := div_sec3 h34 hA (card_nuF h22).le hC0 e34
  have d21 := div_sec2 h21 (card_nuF h31).le hC1 e21
  have d22 := div_sec2 h22 (card_nuF h32).le hC1 e22
  have d23 := div_sec2 h23 (card_nuF h33).le hC1 e23
  have d24 := div_sec2 h24 (card_nuF h34).le hC1 e24
  have n31 := incB_sec_ne_zero h31
  have n32 := incB_sec_ne_zero h32
  have n33 := incB_sec_ne_zero h33
  have n34 := incB_sec_ne_zero h34
  have n21 := incB_sec_ne_zero h21
  have n22 := incB_sec_ne_zero h22
  have n23 := incB_sec_ne_zero h23
  have n24 := incB_sec_ne_zero h24
  have hnum := mul_ne_zero (mul_ne_zero (mul_ne_zero n23 n21) n34) n32
  have hden := mul_ne_zero (mul_ne_zero (mul_ne_zero n33 n31) n24) n22
  refine eq_nuF_of_div (by omega) h24 (div_ne_zero hnum hden) ?_
  rw [PlacesK.div_div hnum hden, div_mul4 n23 n21 n34 n32, div_mul4 n33 n31 n24 n22, d23, d21, d34, d32, d33,
    d31, d24, d22]
  abel

end NuData

section Pt

end Pt

end Assoc

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacComplete_AJLoc =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point

* `exists_secE`: through a closed point `φ0` and any finite `E` avoiding the roots of some `b ≠ 0` (in `x`),
  a section `s` with exact poles, only simple zeros, and zero set `Z ⊇ E ∪ {φ0}` of any size.
* `exists_nuE`: `ν`-data `D` with `ν(Z \ E) = E` (`exists_role`), `Z \ E = {φ0} ∪ c`.
* `pieceF D c` (`good` at `Q + c`), `PieceR D c = B[1/pieceF]`, **`pieceMap D c : Sym^g B → B[1/pieceF]`**
  (points `Q ↦ ν(Q + c)`, `ptSet_pieceMap`); `clsK_nuF`: `[ν(A)] = [Hn] - [A]`.
* **`exists_piece`**: the package for a closed point.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AJLoc

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {r : ℕ} (D : NuData K F (1 + r)) (c : Fin r → (Rfin K F →ₐ[K] K))

/-- **The `ν`-piece** `Q ↦ ν(Q + c)` on `D(f)`. -/
noncomputable def pieceMap : SymRing K (Rfin K F) (genusFK K F) →ₐ[K] PieceR D c :=
  (pieceLift D c).comp D.nuMap

theorem ptSet_pieceMap (x : PieceR D c →ₐ[K] K) :
    ptSet (x.comp (pieceMap D c)) = D.nuF (padPt phi1 c rfl (x.comp (pieceι D c))) := by
  rw [pieceMap, ← AlgHom.comp_assoc, NuData.comp_nuMap, NuData.ptSet_nuPt, NuData.nuSet_eq_nuF,
    yOf_pieceLift]

/-- **Value of the piece**: `[ν(Q + c)] = [Hn] - [Q] - [c]`. -/
theorem clsK_pieceMap (x : PieceR D c →ₐ[K] K) :
    clsK K F (Zdiv (ptSet (x.comp (pieceMap D c)))) = clsK K F D.Hn -
      clsK K F (Finsupp.single (Sum.inl (ptP (x.comp (pieceι D c)))) 1) - clsK K F (Zdiv (Finset.univ.image c)) := by
  have hy := good_padPt D c x
  have hcard := NuData.card_ptSet hy
  rw [ptSet_padPt1] at hcard
  have hQc : x.comp (pieceι D c) ∉ Finset.univ.image c := by
    intro hmem
    rw [Finset.insert_eq_of_mem hmem] at hcard
    have := Finset.card_image_le (s := Finset.univ) (f := c)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [ptSet_pieceMap, clsK_nuF hy, ptSet_padPt1, Zdiv_insert hQc, clsK_add]
  abel

end AJLoc

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJPiece =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJPiece`: a local piece of the chart `{c0}` into `X0`

In `F' = SynF K F c0` (coordinate `x' = 1/(x - c0)`), the `ν`-piece `pieceMap D c : Sym^g(B') → B'[1/f]` of
`AJLoc` is localized at `N(x')` (`ConvR`), converted to `F`-coordinates by `convSym` (`convS`), and localized at
the image of `u0` (`LocR`). This gives **`lawMapP : LawRing K F → LocR`**, i.e. `Spec LocR → X0`, on the open
`Spec LocR ⊆ Spec B'` (`pieceIn`), with the class formula **`psiJ_lawMapP`**: `ψ(piece(Q)) = κ - [Θ] - [Q]`.
`exists_pieceIn`: a point `Q` of `B'` lies on the piece when `f`, `N(x')` and `u0` do not vanish there.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AwayPt

end AwayPt

section AJPiece

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K) {r : ℕ} (D : NuData K (SynF K F c0) (1 + r))
  (c : Fin r → (Rfin K (SynF K F c0) →ₐ[K] K))

/-- `N(x')` on the piece. -/
noncomputable def pieceN : PieceR D c := pieceMap D c (normS K (xS K F c0))

/-- `B'[1/f][1/N(x')]`. -/
abbrev ConvR : Type u := Localization.Away (pieceN c0 D c)

/-- The piece over `ConvR`. -/
noncomputable def convφ : SymRing K (Rfin K (SynF K F c0)) (genusFK K (SynF K F c0)) →ₐ[K] ConvR c0 D c :=
  (awayι (K := K) (pieceN c0 D c)).comp (pieceMap D c)

theorem isUnit_convφ : IsUnit (convφ c0 D c (normS K (xS K F c0))) :=
  IsLocalization.Away.algebraMap_isUnit (pieceN c0 D c)

/-- **The piece in `F`-coordinates**: `Sym^g(Rfin F) → ConvR`. -/
noncomputable def convS : SymRing K (Rfin K F) (genusFK K F) →ₐ[K] ConvR c0 D c :=
  convSym c0 (convφ c0 D c) (isUnit_convφ c0 D c) (genusFK_eq (synEquiv K F c0)).symm

theorem comp_convS (y : ConvR c0 D c →ₐ[K] K) :
    y.comp (convS c0 D c) =
      symPt (convPt c0 (convφ c0 D c) (isUnit_convφ c0 D c) (genusFK_eq (synEquiv K F c0)).symm y) :=
  comp_convSym c0 _ _ _ y

/-- `N(x')` does not vanish where `ν(Q + c)` avoids `x = ∞`. -/
theorem pieceN_ne_zero (z : PieceR D c →ₐ[K] K)
    (h : ∀ e ∈ ptSet (z.comp (pieceMap D c)), e (xS K F c0) ≠ 0) : z (pieceN c0 D c) ≠ 0 := by
  have e := symPt_normS (liftTuple (z.comp (pieceMap D c))) (xS K F c0)
  rw [symPt_liftTuple, AlgHom.comp_apply] at e
  rw [pieceN, e]
  exact Finset.prod_ne_zero_iff.2 fun l _ => h _ ((mem_ptSet _ _).2 ⟨l, rfl⟩)

end AJPiece

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacComplete_AJGen =====
section

/-!
# The Jacobian (unit S4-JacComplete), part `AJGen`: the pieces cover the chart `{c0}`

* `exists_pool`: arbitrarily large finite sets of points off the roots of `b(x)`.
* `PtY K F c0` (points of `B' = Rfin F'` off `x = ∞`), `tpY` (their `F`-points, injective).
* `goodY_ext`: nonspecial `b`-generic sets of such points extend off any finite set.
* `symPt_convPt_eq`: the converted point depends only on the support.
* **`exists_piece_through`**: every closed point `Q0` of `B'` lies on some piece `Spec LocR c0 D c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.JacComplete

open RamanujanPetersson.Places (Place Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR

universe u

section AJGen

open Classical

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable (c0 : K)

theorem ptSet_convφ {r : ℕ} (D : NuData K (SynF K F c0) (1 + r)) (c : Fin r → (Rfin K (SynF K F c0) →ₐ[K] K))
    (y : ConvR c0 D c →ₐ[K] K) : ptSet (y.comp (convφ c0 D c)) =
      D.nuF (padPt phi1 c rfl ((y.comp (awayι (K := K) (pieceN c0 D c))).comp (pieceι D c))) := by
  rw [convφ, ← AlgHom.comp_assoc, ptSet_pieceMap]

end AJGen

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacFrob_BrD =====
section

/-!
# S4-JacFrob, part BrD (bridge 4): degree-1 places, separation, fibre count

* generic: `deg_eq_one_of_const` (a place all of whose residues are constants has degree `1`),
  `exists_const_of_isAlgClosed` (over an algebraically closed field every residue is a constant);
* generic (constant field extensions): `exists_sum_fin/inf` (`A' = Σ L · A`), `const_of_base_fin/inf`;
* `degOne`: every place of `F-bar` contracts to a degree-1 place at all large levels;
* `sepB`, `contB_ne_mono`: places of `F-bar` are separated by their contractions;
* `uniqB`, `fibreB`, `exists_fibreB_singleton`: over a degree-1 level place there is exactly one place of `F-bar`;
* **`card_fibreB`**: `#{P | contB j P = Q} = deg Q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section GenDeg

end GenDeg

section Gen

end Gen

section DegOne

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

/-- **Uniqueness** over a degree-1 contraction. -/
theorem uniqB {M : ℕ} {P P' : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)} (hdeg : (contB Fq F Ω hk M P).deg = 1)
    (he : contB Fq F Ω hk M P' = contB Fq F Ω hk M P) : P' = P := by
  classical
  by_contra hne
  obtain ⟨j1, hj1⟩ := sepB Fq F Ω hk hne
  have hne' := contB_ne_mono Fq F Ω hk (le_max_right M j1) hj1
  haveI : Fact (lev M ∣ lev (max M j1)) := ⟨lev_dvd_lev (le_max_left M j1)⟩
  have hs := sum_deg_fibre (isConstExt_pair Fq F Ω hk (n := lev M) (N := lev (max M j1))) (contB Fq F Ω hk M P)
  have h1 : contB Fq F Ω hk (max M j1) P' ∈
      fibre (isConstExt_pair Fq F Ω hk (n := lev M) (N := lev (max M j1))) (contB Fq F Ω hk M P) := by
    rw [mem_fibre]
    exact (contractNN_contB Fq F Ω hk (i := M) (j := max M j1) P').trans he
  have h2 : contB Fq F Ω hk (max M j1) P ∈
      fibre (isConstExt_pair Fq F Ω hk (n := lev M) (N := lev (max M j1))) (contB Fq F Ω hk M P) := by
    rw [mem_fibre]
    exact contractNN_contB Fq F Ω hk (i := M) (j := max M j1) P
  have hsub : ({contB Fq F Ω hk (max M j1) P', contB Fq F Ω hk (max M j1) P} : Finset _) ⊆
      fibre (isConstExt_pair Fq F Ω hk (n := lev M) (N := lev (max M j1))) (contB Fq F Ω hk M P) := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [h1, h2]
  have hle := Finset.sum_le_sum_of_subset (f := fun Q => Places.Place.deg Q) hsub
  rw [Finset.sum_pair hne', hs, hdeg] at hle
  have d1 := Place.deg_pos (contB Fq F Ω hk (max M j1) P')
  have d2 := Place.deg_pos (contB Fq F Ω hk (max M j1) P)
  omega

include hk in
/-- At all large levels, `P` is the only place of `F-bar` over its contraction. -/
theorem exists_fibreB_singleton (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) :
    ∃ M0, ∀ M, M0 ≤ M → fibreB Fq F Ω hk M (contB Fq F Ω hk M P) = {P} := by
  obtain ⟨M0, h⟩ := degOne Fq F Ω hk P
  exact ⟨M0, fun M hM => Finset.eq_singleton_iff_unique_mem.2
    ⟨(mem_fibreB Fq F Ω hk _ _ _).2 rfl, fun P' hP' => uniqB Fq F Ω hk (h M hM) ((mem_fibreB Fq F Ω hk _ _ _).1 hP')⟩⟩

include hk in
/-- **Fibre count**: there are exactly `deg Q` places of `F-bar` over a level place `Q`. -/
theorem card_fibreB (j : ℕ) (Q : Places.Place (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    (fibreB Fq F Ω hk j Q).card = Q.deg := by
  classical
  choose! M0 hM0 using fun P (_ : P ∈ fibreB Fq F Ω hk j Q) => degOne Fq F Ω hk P
  let M := max j ((fibreB Fq F Ω hk j Q).sup M0)
  haveI : Fact (lev j ∣ lev M) := ⟨lev_dvd_lev (le_max_left _ _)⟩
  have hdeg : ∀ P ∈ fibreB Fq F Ω hk j Q, (contB Fq F Ω hk M P).deg = 1 := fun P hP =>
    hM0 P hP M (le_trans (Finset.le_sup hP) (le_max_right _ _))
  have hdown : ∀ P, contB Fq F Ω hk M P ∈ fibre (isConstExt_pair Fq F Ω hk (n := lev j) (N := lev M)) Q ↔
      P ∈ fibreB Fq F Ω hk j Q := fun P => by
    rw [mem_fibre, mem_fibreB]
    exact Iff.of_eq (congrArg (· = Q) (contractNN_contB Fq F Ω hk (i := j) (j := M) P))
  have hbij : (fibreB Fq F Ω hk j Q).card =
      (fibre (isConstExt_pair Fq F Ω hk (n := lev j) (N := lev M)) Q).card := by
    refine Finset.card_bij (fun P _ => contB Fq F Ω hk M P) (fun P hP => (hdown P).2 hP)
      (fun P1 _ P2 hP2 he => uniqB Fq F Ω hk (hdeg P2 hP2) he) (fun Q' hQ' => ?_)
    obtain ⟨P, hP⟩ := exists_contB_eq Fq F Ω hk M Q'
    exact ⟨P, (hdown P).1 (by rw [hP]; exact hQ'), hP⟩
  have hall : ∀ Q' ∈ fibre (isConstExt_pair Fq F Ω hk (n := lev j) (N := lev M)) Q, Q'.deg = 1 := by
    intro Q' hQ'
    obtain ⟨P, rfl⟩ := exists_contB_eq Fq F Ω hk M Q'
    exact hdeg P ((hdown P).1 hQ')
  have hsum := sum_deg_fibre (isConstExt_pair Fq F Ω hk (n := lev j) (N := lev M)) Q
  rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  rw [hbij, hsum]

end DegOne

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrPsi =====
section

/-!
# S4-JacFrob, part BrPsi (bridge 5): `Pic(X-bar) ≃ Pic(F-bar / k-bar)`

* `psiD j`: pull a level divisor back to `F-bar` (`psiD j D P = D (contB j P)`); injective, compatible with conorm,
  `psiD j (div f) = div f`, degree preserving (`card_fibreB`);
* `psiPic j`: the induced map on classes; `Psi0 : PicBar →+ PicK` (direct-limit lift);
* **`Psi : PicBar ≃+ PicK (kbar) (Fbar)`**, `degPicK_Psi`, **`Psi0Equiv : PicBar0 ≃+ Pic0K`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places ZetaSB RamanujanPetersson.JacComplete

section Psi

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

include hk in
/-- **Degree** is preserved. -/
theorem deg_psiD (j : ℕ) (D : Places.Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    Places.Divisor.deg (psiD Fq F Ω hk j D) = Places.Divisor.deg D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero]; simp [Places.Divisor.deg]
  | add D E hD hE => rw [map_add, PlacesK.Divisor.deg_add, Places.Divisor.deg_add, hD, hE]
  | single Q n =>
    rw [psiD_single, Places.Divisor.deg_single]
    have hs := map_sum (degHomK (kbar Fq Ω) (Fbar Fq F Ω)) (fun P => Finsupp.single P n) (fibreB Fq F Ω hk j Q)
    simp only [degHomK_apply, deg_single'] at hs
    rw [hs, Finset.sum_const, card_fibreB Fq F Ω hk j Q, nsmul_eq_mul, mul_comm]

/-- The induced map on divisor classes at level `lev j`. -/
noncomputable def psiPic (j : ℕ) : PicL Fq F Ω j →+ PicK (kbar Fq Ω) (Fbar Fq F Ω) :=
  QuotientAddGroup.map _ _ (psiD Fq F Ω hk j) (by
    rintro _ ⟨f, hf, rfl⟩
    rw [AddSubgroup.mem_comap, psiD_div]
    exact div_mem_PrincK _ _ ((map_ne_zero (incF Fq F Ω j)).2 hf))

theorem psiPic_mk (j : ℕ) (D : Places.Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    psiPic Fq F Ω hk j (QuotientAddGroup.mk D) = clsK _ _ (psiD Fq F Ω hk j D) := rfl

theorem psiPic_tr {i j : ℕ} (h : i ≤ j) (x : PicL Fq F Ω i) :
    psiPic Fq F Ω hk j (tr Ω hk i j h x) = psiPic Fq F Ω hk i x := by
  have : Fact (lev i ∣ lev j) := ⟨lev_dvd_lev h⟩
  induction x using QuotientAddGroup.induction_on with
  | H D => rw [tr_apply hk h, conNN_mk, psiPic_mk, psiPic_mk, psiD_conormNN]

end Psi

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrSig =====
section

/-!
# S4-JacFrob, part BrSig (bridge 6): the bridge intertwines the two Frobenius actions

* `sig_incF`: on a level, `σ` is the level Frobenius `frobF`;
* `plE_contB`: `frob⁻¹ (contB j P) = contB j (σ⁻¹ P)`;
* `psiD_actD`, **`Psi_piBar`**: `Ψ ∘ π = σ_* ∘ Ψ` on `Pic(X-bar)`; `Psi_symm_sigPic`, `Psi0Equiv_piBar`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places ZetaSB RamanujanPetersson.JacComplete

section BrSig

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

theorem psiD_actD (j : ℕ) (D : Places.Divisor (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    psiD Fq F Ω hk j (actD (isConstExt_Fc Fq F Ω hk (lev j)) (frobL Fq (Lc Fq Ω (lev j))) D) =
      sigD Fq F Ω hk (psiD Fq F Ω hk j D) := by
  ext P
  rw [psiD_apply, actD_apply, plE_contB, sigD_apply, psiD_apply]

end BrSig

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_EtLpsi_BrH1c =====
section

/-!
# S4-EtLpsi, part 14: `fibRep (L_ψ(f)) ≅ lpsi f` and `H¹_c(U, L_ψ(f)) ≃ₗ H1c(lpsi f)` on `CurveHn.P1.cptOf j`

* **`mapH1cEquiv`**: an equivariant linear equivalence `M ≃ₗ N` gives `H1c ρ Γ I ≃ₗ H1c ρ' Γ I`
  (`mapH1c` both ways).
* **`bridgeEquiv`** `: L_ψ(f)_η̄ ≃ₗ[Λ] Λ` (from `bridgeStalk`) intertwines the fibre representation with
  S4-ArtinSchreier's `lpsi f` (**`fibRep_eq_of_aut`**, **`isEquivariant_of_aut`**, generic in the sheaf and the
  stalk isomorphism; **`isEquivariant_bridge`**).
* **`h1cLpsiEquiv`**: for an open `j : U = Spec A ⟶ P¹_k` (`A` noetherian, integrally closed, an `F_q`-algebra,
  `K = Frac A`), `H¹_c(U, L_ψ(f)) ≃ₗ[Λ] H1c(lpsi f, ⊤, inertia at the boundary)` through S4-EtLin's `h1cEquivL`
  on `CurveHn.P1.cptOf j`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtLpsi

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0
  RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section MapEquiv

end MapEquiv

section Bridge

end Bridge

section H1c

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (Fq : Type) [Field Fq] [Fintype Fq] [Algebra Fq A] [Algebra Fq K] [IsScalarTower Fq A K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ)

/-- **`H¹_c(U, L_ψ(f)) ≃ₗ[Λ] H1c(lpsi f)`** for an open `j : U = Spec A ⟶ P¹_k`, through S4-EtLin's `h1cEquivL`
on the fibre compactification `CurveHn.P1.cptOf j` and the bridge. -/
def h1cLpsiEquiv (f : A) (S : Finset (P1 k)) (hS : ∀ y, y ∈ S ↔ y ∉ Set.range j)
    (hη : P1.genPt k ∈ Set.range j) :
    (CurveHn.P1.cptOf j).Hc Λ Set.univ (Lpsi Fq Λ ψ (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) 1 ≃ₗ[Λ]
      CurveCoh.H1c (lpsi Fq A K ψ f) ⊤ (fun b : RelDat.Bd j => Inert.inertP1 K j b.1) :=
  (RelDat.h1cEquivL j K (isLisse_Lpsi Fq Λ ψ _ _ _) S hS hη).trans
    (mapH1cEquiv _ _ (isEquivariant_bridge Fq A K Λ ψ f (isLisse_Lpsi Fq Λ ψ _ _ _)))

end H1c

end RamanujanPetersson.EtLpsi

end

end

-- ===== S4.Def_RP_GOS_B_Tow =====
section

/-!
# S4-GOS-B, part Tow: the global character `Φ` and the tower identity

For `IsGaloisGroup G K L` (function fields over `Fq`, all finite places of `L` unramified over `K`):
`χ_c(F) = 2 ℓ_F(0) - 2 g_F - Σ_{R | ∞} deg R` (`chiC`), the global character
`Φ(1) = χ_c(L)`, `Φ(σ) = Σ_{Q | ∞, σ ∈ I_Q} deg Q (i_Q(σ) - 1)` (`Phi`), and the identity
**`Σ_{σ ∈ G} Φ(σ) = |G| χ_c(K)`** (`sum_Phi_eq`), from Riemann-Hurwitz and Hilbert's different formula.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain Classical

namespace RamanujanPetersson.GOS

open RamanujanPetersson.Places (Place Divisor Rfin Rinf Oinf)
open RamanujanPetersson.RR

section Chi

end Chi

section Tow

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (K : Type*) [Field K] [Algebra Fq K] [Algebra Fq[X] K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq[X] (RatFunc Fq) K] [IsScalarTower Fq Fq[X] K] [FunctionField Fq K]
  [Algebra.IsSeparable (RatFunc Fq) K]
variable (L : Type*) [Field L] [Algebra Fq L] [Algebra Fq[X] L] [Algebra (RatFunc Fq) L]
  [IsScalarTower Fq[X] (RatFunc Fq) L] [IsScalarTower Fq Fq[X] L] [FunctionField Fq L]
  [Algebra.IsSeparable (RatFunc Fq) L]
variable [Algebra K L] [IsScalarTower Fq K L] [IsScalarTower Fq[X] K L] [IsScalarTower (RatFunc Fq) K L]
variable (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L] [IsGaloisGroup G K L]

/-- **The tower identity** `Σ_{σ ∈ G} Φ(σ) = |G| χ_c(K)` (finite places unramified). -/
theorem sum_Phi_eq (hfin : letI := actRfin Fq K L G;
      ∀ Q : HeightOneSpectrum (Rfin Fq L), Q.asIdeal.inertia G = ⊥) :
    ∑ σ : G, Phi Fq K L G σ = (Nat.card G : ℤ) * chiC Fq K := by
  letI := actRinf Fq K L G
  have hRH := riemannHurwitz Fq K L
  rw [deg_diffDiv Fq K L G hfin, ← IsGaloisGroup.card_eq_finrank G K L] at hRH
  have hB := sum_card_inertia_deg_all Fq K L G
  have hrest : ∑ σ ∈ Finset.univ.erase (1 : G), Phi Fq K L G σ =
      ∑ Q : HeightOneSpectrum (Rinf Fq L),
        (ordI Q (differentIdeal (Rinf Fq K) (Rinf Fq L)) : ℤ) * Places.deg Fq Q -
      ∑ Q : HeightOneSpectrum (Rinf Fq L), (Nat.card (Q.asIdeal.inertia G) : ℤ) * (Places.deg Fq Q : ℤ) +
      ∑ Q : HeightOneSpectrum (Rinf Fq L), (Places.deg Fq Q : ℤ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun σ hσ => Phi_of_ne_one Fq K L G (Finset.ne_of_mem_erase hσ), Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [← Finset.sum_filter, ordI_differentIdeal_rinf Fq K L G Q, Nat.cast_sum]
    have hc := card_filter_erase_inertia Fq K L G Q
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hc]
    ring
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G)), Phi_one, hrest]
  unfold chiC
  linear_combination (-1 : ℤ) * hRH - hB

end Tow

end RamanujanPetersson.GOS

end

end

-- ===== S4.Def_RP_GOS_C_RAT =====
section

/-!
# S4-GOS-C, part RAT: the projective line `𝔽_q(x)`

For `F = 𝔽_q(x)`: `Σ_{P | ∞} ord_P(1/x) deg P = 1` (`degS_rat`), so there is exactly one place over `∞`
(`Subsingleton`), of degree one (`deg_PinfR`); `ℓ(0) = 1` (`ellF_zero_rat`); polynomials of degree `≤ k` lie in
`L(k P_∞)` (`le_ellF_DkR`), so Riemann-Roch gives **`genus_rat : g = 0`** and **`chiC_rat : χ_c(𝔸¹) = 1`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.GOS

noncomputable section

open Places ZetaSB RR CP4a.Hyp2

section RAT

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]

/-- **`χ_c(𝔸¹) = 1`.** -/
theorem chiC_rat : chiC Fq (RatFunc Fq) = 1 := by
  rw [chiC, ellF_zero_rat, genus_rat, sum_deg_rat]
  norm_num

end RAT

end

end RamanujanPetersson.GOS


end


