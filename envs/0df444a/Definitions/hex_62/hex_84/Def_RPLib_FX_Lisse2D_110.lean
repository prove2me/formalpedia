-- Prove2me | Definitions.hex_62.hex_84.Def_RPLib_FX_Lisse2D_110
-- name    : RPLib_FX_Lisse2D_110
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:34:57.086647+00:00
-- url     : https://prove2.me/theorems/62842b32-76d2-5f6b-87c1-a59b28aa7157
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 110
-- statement:
--   File 110 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
--   * `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
--   * `S4.Def_RP_JacLaw_Nu`: S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`
--   * `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
--   * `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
--   * `S4.Def_RP_JacLaw_Div`: S4-JacLaw, file O8d: divisors of good sections
--   * `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
--   * `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
--   * `S4.Def_RP_JacFrob_BrO`: S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_72.hex_cf.Def_RPLib_FX_Lisse2D_108

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 110

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.SB_Core`: Stepanov-Bombieri, abstract core (twisted form)
* `S4.Def_RP_JacLaw_Good`: S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`
* `S4.Def_RP_JacLaw_Nu`: S4-JacLaw, file O6d-2: the negation map `ν : D(good) → Sym^g`
* `S4.Def_RP_JacLaw_Uniq`: S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps
* `S4.Def_RP_JacLaw_Step`: S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`
* `S4.Def_RP_JacLaw_Div`: S4-JacLaw, file O8d: divisors of good sections
* `S4.Def_RP_JacComplete_AJLoc`: The Jacobian (unit S4-JacComplete), part `AJLoc`: the local `ν`-piece through a closed point
* `S4.Def_RP_JacFrob_BrC`: S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`
* `S4.Def_RP_JacFrob_BrO`: S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified
-/

set_option autoImplicit false

-- ===== S3.SB_Core =====
section

/-!
# Stepanov-Bombieri, abstract core (twisted form)

For abstract Riemann-Roch data `d : Data Fq F ι` (RR_A/RR_B), a ring endomorphism `τ` of `F`
moving the valuations along a permutation `π` of the places, a place `P0` with `deg P0 = ℓ(0)`
(rational over the constant field) and `Q0 = p ^ k` (`p` the characteristic of `F`): every
finite set `T` of places such that `τ f ≡ f ^ (Q0 ^ 2)` at `P` for every `P`-integral `f` satisfies
`Q0 * Σ_{P ∈ T, P ≠ P0} deg P ≤ ℓ(0) * (Q0 (Q0 - 1) + Q0 ^ 2 B)`
as soon as `ℓ(0) B ≥ ℓ(0) Q0 + 2g` and `(g + ℓ(0)) ^ 2 < ℓ(0) ^ 2 Q0`.

Proof (Bombieri): `f_a` (`a ∈ S`) elements of `L((Q0-1) P0)` with pairwise distinct pole orders
`a < Q0` at `P0`; the additive map `g ↦ Σ f_a ^ Q0 τ(g_a)` from `L(B P0) ^ S` to
`L(Q0 (Q0-1) P0 + B π(P0))` has a nonzero kernel element (counting); then
`H = Σ f_a ^ Q0 g_a ^ (Q0 ^ 2) = (Σ f_a g_a ^ Q0) ^ Q0` is nonzero (distinct valuations at `P0`),
has its poles at `P0` only and vanishes to order `≥ Q0` on `T`; `deg div H = 0` gives the bound.
No linearity of `τ` over `Fq` is used.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.ZetaSB

open RR

/-! ### Arithmetic in `ℤᵐ⁰` and `ℤ` -/

/-! ### Divisor helpers -/

section Core

variable {Fq F ι : Type*} [Field Fq] [Fintype Fq] [Field F] [Algebra Fq F]

/-! ### Elements with distinct pole orders at `P0` -/

/-! ### The twisted Stepanov-Bombieri bound -/

/-- **Twisted Stepanov-Bombieri bound (abstract).** -/
theorem twisted_stepanov [DecidableEq ι] {d : Data Fq F ι} (hd : d.Axioms) (p : ℕ) [Fact p.Prime] [CharP F p]
    (k Q0 : ℕ) (hQ0def : Q0 = p ^ k)
    (τ : F →+* F) (π : ι ≃ ι) (hτ : ∀ i f, d.v (π i) (τ f) = d.v i f)
    (hπ : ∀ i, d.deg (π i) = d.deg i)
    (P0 : ι) (hP0 : d.deg P0 = d.ell 0) (B : ℕ)
    (hB : d.ell 0 * Q0 + 2 * d.genus ≤ d.ell 0 * B)
    (hQ0 : (d.genus + d.ell 0) ^ 2 < d.ell 0 ^ 2 * Q0)
    (T : Finset ι)
    (hT : ∀ P ∈ T, P ≠ P0 → ∀ f : F, d.v P f ≤ 1 → d.v P (τ f - f ^ (Q0 ^ 2)) < 1) :
    Q0 * ∑ P ∈ T.erase P0, d.deg P ≤ d.ell 0 * (Q0 * (Q0 - 1) + Q0 ^ 2 * B) := by
  classical
  have hQ0pos : 0 < Q0 := hQ0def ▸ pow_pos (Fact.out : p.Prime).pos k
  have hQ1 : (1 : ℤ) ≤ Q0 := by exact_mod_cast hQ0pos
  have hrpos : 0 < d.ell 0 := hP0 ▸ hd.deg_pos P0
  -- elements with distinct pole orders
  obtain ⟨S, f, hSA, hfS, hSell⟩ : ∃ (S : Finset ℕ) (f : ℕ → F), (∀ a ∈ S, a < Q0) ∧
      (∀ a ∈ S, f a ∈ d.LD (Finsupp.single P0 (a : ℤ)) ∧ d.v P0 (f a) = exp (a : ℤ)) ∧
      d.ell (Finsupp.single P0 ((Q0 : ℤ) - 1)) ≤ d.deg P0 * S.card :=
    ⟨ordSet d P0 Q0, ordFun d P0, fun a ha => (mem_ordSet.1 ha).1,
      fun a ha => ordFun_spec (mem_ordSet.1 ha).2, ell_single_le hd P0 Q0⟩
  have hf0 : ∀ a ∈ S, f a ≠ 0 := fun a ha h => by
    have := (hfS a ha).2
    rw [h, map_zero] at this
    exact exp_ne_zero this.symm
  -- the target divisor of the twisted map
  obtain ⟨C, hC⟩ : ∃ C : ι →₀ ℤ, C = Finsupp.single P0 ((Q0 : ℤ) * ((Q0 : ℤ) - 1)) +
      Finsupp.single (π P0) (B : ℤ) := ⟨_, rfl⟩
  have hmem : ∀ g : S → d.LD (Finsupp.single P0 (B : ℤ)),
      ∑ a : S, f a ^ Q0 * τ (g a) ∈ d.LD C := by
    intro g
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [Data.mem_LD]
    intro i
    rw [map_mul, map_pow]
    have h1 : d.v i (f a) ^ Q0 ≤ exp (Finsupp.single P0 ((Q0 : ℤ) * ((Q0 : ℤ) - 1)) i) := by
      have h0 := (d.mem_LD.1 (hfS a a.2).1) i
      refine (pow_le_exp_mul h0 Q0).trans (exp_le_exp.2 ?_)
      simp only [Finsupp.single_apply]
      split_ifs
      · have := hSA a a.2
        have h5 : ((a : ℕ) : ℤ) ≤ (Q0 : ℤ) - 1 := by omega
        exact mul_le_mul_of_nonneg_left h5 (by positivity)
      · simp
    have h2 : d.v i (τ (g a)) ≤ exp (Finsupp.single (π P0) (B : ℤ) i) := by
      obtain ⟨j, rfl⟩ := π.surjective i
      rw [hτ, Finsupp.single_apply_left π.injective]
      exact (d.mem_LD.1 (g a).2) j
    calc d.v i (f a) ^ Q0 * d.v i (τ (g a))
        ≤ exp (Finsupp.single P0 ((Q0 : ℤ) * ((Q0 : ℤ) - 1)) i) *
          exp (Finsupp.single (π P0) (B : ℤ) i) := mul_le_mul' h1 h2
      _ = exp (C i) := by rw [← exp_add, hC, Finsupp.add_apply]
  -- the dimension count
  have hcount : d.ell C < S.card * d.ell (Finsupp.single P0 (B : ℤ)) := by
    have hr0 : (0 : ℤ) < d.ell 0 := by exact_mod_cast hrpos
    have hRA := Data.riemann_inequality hd (Finsupp.single P0 ((Q0 : ℤ) - 1))
    have hRB := Data.riemann_inequality hd (Finsupp.single P0 (B : ℤ))
    rw [d.degD_single, hP0] at hRA hRB
    have hdegC : d.degD C = (Q0 : ℤ) * ((Q0 : ℤ) - 1) * d.ell 0 + B * d.ell 0 := by
      rw [hC, d.degD_add, d.degD_single, d.degD_single, hπ, hP0]
    have hB' : (d.ell 0 : ℤ) * Q0 + 2 * d.genus ≤ d.ell 0 * B := by exact_mod_cast hB
    have hQ0' : ((d.genus : ℤ) + d.ell 0) ^ 2 < (d.ell 0 : ℤ) ^ 2 * Q0 := by exact_mod_cast hQ0
    have hG0 : (0 : ℤ) ≤ d.genus := by positivity
    have hlarge : 2 * (d.genus : ℤ) - 2 * d.ell 0 < d.degD C := by
      rw [hdegC]
      have : (0 : ℤ) ≤ (Q0 : ℤ) * ((Q0 : ℤ) - 1) * d.ell 0 :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) hr0.le
      nlinarith
    have hEC := Data.ell_eq_of_large_degD hd hlarge
    rw [hdegC] at hEC
    have hSell' : (d.ell (Finsupp.single P0 ((Q0 : ℤ) - 1)) : ℤ) ≤ d.ell 0 * S.card := by
      rw [← hP0]; exact_mod_cast hSell
    have hbb0 : (0 : ℤ) ≤ d.ell (Finsupp.single P0 (B : ℤ)) := by positivity
    -- `G + r < r Q0`
    have h1 : (d.genus : ℤ) + d.ell 0 < d.ell 0 * Q0 := by
      by_contra hc
      push Not at hc
      have h5 : ((d.ell 0 : ℤ) * Q0) ^ 2 ≤ ((d.genus : ℤ) + d.ell 0) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hc 2
      have h6 : (0 : ℤ) ≤ (d.ell 0 : ℤ) ^ 2 * Q0 * (Q0 - 1) :=
        mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith)
      nlinarith
    have hkey : ((d.ell 0 : ℤ) * Q0 - d.genus) * (d.ell 0 * B + d.ell 0 - d.genus) -
        d.ell 0 * d.ell C = (d.ell 0 : ℤ) ^ 2 * Q0 - ((d.genus : ℤ) + d.ell 0) ^ 2 +
        ((d.ell 0 : ℤ) * B - d.ell 0 * Q0 - 2 * d.genus) * (d.ell 0 * Q0 - d.genus - d.ell 0) := by
      rw [hEC]; ring
    have h7 : (0 : ℤ) ≤ ((d.ell 0 : ℤ) * B - d.ell 0 * Q0 - 2 * d.genus) *
        (d.ell 0 * Q0 - d.genus - d.ell 0) := mul_nonneg (by linarith) (by linarith)
    have h3 : ((d.ell 0 : ℤ) * Q0 - d.genus) * (d.ell 0 * B + d.ell 0 - d.genus) ≤
        ((d.ell 0 : ℤ) * Q0 - d.genus) * d.ell (Finsupp.single P0 (B : ℤ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 : ((d.ell 0 : ℤ) * Q0 - d.genus) * d.ell (Finsupp.single P0 (B : ℤ)) ≤
        (d.ell (Finsupp.single P0 ((Q0 : ℤ) - 1)) : ℤ) * d.ell (Finsupp.single P0 (B : ℤ)) :=
      mul_le_mul_of_nonneg_right (by linarith) hbb0
    have h5 : (d.ell (Finsupp.single P0 ((Q0 : ℤ) - 1)) : ℤ) * d.ell (Finsupp.single P0 (B : ℤ)) ≤
        (d.ell 0 * S.card : ℤ) * d.ell (Finsupp.single P0 (B : ℤ)) :=
      mul_le_mul_of_nonneg_right hSell' hbb0
    have h8 : (d.ell 0 : ℤ) * d.ell C < d.ell 0 * (S.card * d.ell (Finsupp.single P0 (B : ℤ))) := by
      nlinarith
    exact_mod_cast lt_of_mul_lt_mul_left h8 hr0.le
  -- a nonzero kernel element, by counting
  haveI : Finite (d.LD C) := Data.finite_LD hd.toAxioms0 C
  let Φ : (S → d.LD (Finsupp.single P0 (B : ℤ))) → d.LD C := fun g => ⟨_, hmem g⟩
  have hnotinj : ¬ Function.Injective Φ := by
    intro hinj
    have h1 := Nat.card_le_card_of_injective Φ hinj
    rw [Nat.card_fun, Data.card_LD hd.toAxioms0, Data.card_LD hd.toAxioms0, ← pow_mul,
      Nat.card_eq_finsetCard] at h1
    have h3 := Nat.pow_lt_pow_right (Data.one_lt_q (Fq := Fq))
      (show d.ell C < d.ell (Finsupp.single P0 (B : ℤ)) * S.card by rw [mul_comm]; exact hcount)
    exact absurd h1 (not_le.2 h3)
  obtain ⟨x, y, hxy, hΦ⟩ : ∃ x y, x ≠ y ∧ Φ x = Φ y := by
    by_contra h
    push Not at h
    exact hnotinj fun x y he => by_contra fun hne => h x y hne he
  obtain ⟨g, hg⟩ : ∃ g : S → F, g = fun a => ((x a : F) - (y a : F)) := ⟨_, rfl⟩
  have hgmem : ∀ a, g a ∈ d.LD (Finsupp.single P0 (B : ℤ)) := fun a => by
    rw [hg]; exact sub_mem (x a).2 (y a).2
  have hgne : ∃ a, g a ≠ 0 := by
    by_contra h
    push Not at h
    apply hxy
    funext a
    apply Subtype.ext
    have := h a
    rw [hg] at this
    exact sub_eq_zero.1 this
  have hker : ∑ a : S, f a ^ Q0 * τ (g a) = 0 := by
    have h1 : (Φ x : F) = Φ y := congrArg Subtype.val hΦ
    have h2 : ∑ a : S, f a ^ Q0 * τ (g a) = (Φ x : F) - Φ y := by
      simp only [Φ, hg, map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [h2, h1, sub_self]
  -- the function `H`
  obtain ⟨H, hH⟩ : ∃ H : F, H = ∑ a : S, f a ^ Q0 * g a ^ (Q0 ^ 2) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : F, U = ∑ a : S, f a * g a ^ Q0 := ⟨_, rfl⟩
  have hHU : H = U ^ Q0 := by
    rw [hH, hU, hQ0def, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_pow, ← pow_mul (g a), sq]
  -- `H ≠ 0`: the terms have distinct valuations at `P0`
  have hHne : H ≠ 0 := by
    obtain ⟨a0, ha0⟩ := hgne
    have hN : (Finset.univ.filter fun a : S => g a ≠ 0).Nonempty := ⟨a0, by simp [ha0]⟩
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _
      (fun a : S => d.v P0 (f a ^ Q0 * g a ^ (Q0 ^ 2))) hN
    have hj' : g j ≠ 0 := (Finset.mem_filter.1 hj).2
    have htj : d.v P0 (f j ^ Q0 * g j ^ (Q0 ^ 2)) ≠ 0 :=
      (map_ne_zero _).2 (mul_ne_zero (pow_ne_zero _ (hf0 j j.2)) (pow_ne_zero _ hj'))
    have hval : ∀ a : S, g a ≠ 0 → ∃ s : ℤ,
        d.v P0 (f a ^ Q0 * g a ^ (Q0 ^ 2)) = exp ((Q0 : ℤ) * (a : ℕ) + (Q0 : ℤ) ^ 2 * s) := by
      intro a ha
      obtain ⟨s, hs⟩ : ∃ s : ℤ, d.v P0 (g a) = exp s :=
        ⟨_, (exp_log ((map_ne_zero _).2 ha)).symm⟩
      refine ⟨s, ?_⟩
      rw [map_mul, map_pow, map_pow, (hfS a a.2).2, hs, ← exp_nsmul, ← exp_nsmul, ← exp_add]
      congr 1
    have hlt : ∀ a ∈ (Finset.univ : Finset S) \ {j},
        d.v P0 (f a ^ Q0 * g a ^ (Q0 ^ 2)) < d.v P0 (f j ^ Q0 * g j ^ (Q0 ^ 2)) := by
      intro a ha
      have haj : a ≠ j := by simpa using ha
      by_cases hga : g a = 0
      · have h0 : f a ^ Q0 * g a ^ (Q0 ^ 2) = 0 := by
          rw [hga, zero_pow (pow_ne_zero 2 hQ0pos.ne'), mul_zero]
        rw [h0, map_zero]
        exact zero_lt_iff.2 htj
      · refine lt_of_le_of_ne (hjmax a (by simp [hga])) fun heq => haj ?_
        obtain ⟨s1, hs1⟩ := hval a hga
        obtain ⟨s2, hs2⟩ := hval j hj'
        rw [hs1, hs2] at heq
        have := le_antisymm (exp_le_exp.1 heq.le) (exp_le_exp.1 heq.ge)
        exact Subtype.ext (eq_of_mul_add_sq_eq hQ0pos (hSA a a.2) (hSA j j.2) this)
    have hv := Valuation.map_sum_eq_of_lt (d.v P0) (Finset.mem_univ j) hlt
    intro h0
    rw [← hH, h0, map_zero] at hv
    exact htj hv.symm
  -- `v_P H ≤ exp (-Q0)` on `T \ {P0}`
  have hHP : ∀ P ∈ T.erase P0, d.v P H ≤ exp (-(Q0 : ℤ)) := by
    intro P hP
    obtain ⟨hPne, hPT⟩ := Finset.mem_erase.1 hP
    have hH' : H = ∑ a : S, f a ^ Q0 * (g a ^ (Q0 ^ 2) - τ (g a)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hker, sub_zero, hH]
    have hlt1 : d.v P H < 1 := by
      rw [hH']
      refine Valuation.map_sum_lt _ one_ne_zero fun a _ => ?_
      rw [map_mul, map_pow]
      have h1 : d.v P (f a) ≤ 1 := v_le_one_of_mem_single hPne (hfS a a.2).1
      have h2 : d.v P (g a) ≤ 1 := v_le_one_of_mem_single hPne (hgmem a)
      have h3 : d.v P (g a ^ (Q0 ^ 2) - τ (g a)) < 1 := by
        rw [Valuation.map_sub_swap]; exact hT P hPT hPne (g a) h2
      calc d.v P (f a) ^ Q0 * d.v P (g a ^ (Q0 ^ 2) - τ (g a))
          ≤ 1 * d.v P (g a ^ (Q0 ^ 2) - τ (g a)) := mul_le_mul' (pow_le_one' h1 Q0) le_rfl
        _ < 1 := by rw [one_mul]; exact h3
    have hU1 : d.v P U < 1 := by
      rw [hHU, map_pow] at hlt1
      exact lt_one_of_pow_lt_one hlt1
    have hU2 : d.v P U ≤ exp (-1) := by
      have := lt_exp_iff_le_exp_sub_one.1 (show d.v P U < exp 0 by rwa [exp_zero])
      simpa using this
    rw [hHU, map_pow]
    have := pow_le_exp_mul hU2 Q0
    simpa using this
  -- `H ∈ L(D')`
  obtain ⟨D', hD'⟩ : ∃ D' : ι →₀ ℤ, D' = Finsupp.single P0 ((Q0 : ℤ) * ((Q0 : ℤ) - 1) +
      (Q0 : ℤ) ^ 2 * B) - ∑ P ∈ T.erase P0, Finsupp.single P (Q0 : ℤ) := ⟨_, rfl⟩
  have hHmem : H ∈ d.LD D' := by
    rw [Data.mem_LD]
    intro i
    rw [hD', Finsupp.sub_apply, sum_single_apply]
    by_cases hi0 : i = P0
    · rw [hi0, Finsupp.single_eq_same, if_neg (Finset.notMem_erase P0 T), sub_zero, hH]
      refine Valuation.map_sum_le _ fun a _ => ?_
      rw [map_mul, map_pow, map_pow, exp_add]
      have h1 := pow_le_exp_mul (v_le_exp_of_mem_single (hfS a a.2).1) Q0
      have h2 := pow_le_exp_mul (v_le_exp_of_mem_single (hgmem a)) (Q0 ^ 2)
      refine mul_le_mul' (h1.trans (exp_le_exp.2 ?_)) (h2.trans (le_of_eq (by push_cast; ring_nf)))
      have := hSA a a.2
      have h5 : ((a : ℕ) : ℤ) ≤ (Q0 : ℤ) - 1 := by omega
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
    · have hs0 : Finsupp.single P0 ((Q0 : ℤ) * ((Q0 : ℤ) - 1) + (Q0 : ℤ) ^ 2 * B) i = 0 := by
        rw [Finsupp.single_apply, if_neg (Ne.symm hi0)]
      rw [hs0, zero_sub]
      by_cases hiT : i ∈ T.erase P0
      · rw [if_pos hiT]
        exact hHP i hiT
      · rw [if_neg hiT, neg_zero, exp_zero, hH]
        refine Valuation.map_sum_le _ fun a _ => ?_
        rw [map_mul, map_pow, map_pow]
        have h1 : d.v i (f a) ≤ 1 := v_le_one_of_mem_single hi0 (hfS a a.2).1
        have h2 : d.v i (g a) ≤ 1 := v_le_one_of_mem_single hi0 (hgmem a)
        calc d.v i (f a) ^ Q0 * d.v i (g a) ^ (Q0 ^ 2) ≤ 1 * 1 :=
              mul_le_mul' (pow_le_one' h1 Q0) (pow_le_one' h2 _)
          _ = 1 := one_mul 1
  -- `deg D' ≥ 0`
  have hdeg : 0 ≤ d.degD D' := by
    by_contra hneg
    push Not at hneg
    have := Data.LD_eq_bot_of_degD_neg hd hneg
    rw [this, Submodule.mem_bot] at hHmem
    exact hHne hHmem
  rw [hD', d.degD_sub, d.degD_single, degD_sum_single, hP0] at hdeg
  have key : (Q0 : ℤ) * ∑ P ∈ T.erase P0, (d.deg P : ℤ) ≤
      (d.ell 0 : ℤ) * ((Q0 : ℤ) * ((Q0 : ℤ) - 1) + (Q0 : ℤ) ^ 2 * B) := by
    linarith
  zify [(show 1 ≤ Q0 from hQ0pos)]
  push_cast
  linarith

end Core

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_JacLaw_Good =====
section

/-!
# S4-JacLaw, file O6d-1: choice data for `ν` and the good open `D(good)` of `Sym^d`

`NuData K F d` fixes, for `N = d + g`: an effective divisor `Hn` at infinity of degree `N`, a basis `h` of
`V_N = L(Hn) ∩ B`, test elements `χ`, an index `l0`, functionals `lam P'` killing `L(Hn - P')`, a divisor `H` at infinity
with elements `e_1..e_N ∈ L(H)`, and `w0 ∈ B`. The element `good ∈ Sym^d(B)` is the product of the
kernel coordinate `l0`, the `lam` values, `Δ_1` and the resultant of `Δ_{X - w0}` with its derivative.
At a point `y` of `Sym^d` with `y good ≠ 0`, the section `s = sec y` (the kernel line of `L(Hn - A)`)
has exact pole divisor `Hn` and `N` simple zeros, among them the `d` distinct points of `A`
(`zero_spec`, `map_det`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Abs

/-! Abstract wrappers: over an abstract `B` the `Module.Free` instances on subspaces and quotients are found at once
(over `Places.Rfin K F` instance search fails or times out), so finiteness enters as an explicit argument. -/

end Abs

section Good

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable [IsAlgClosed K]

namespace NuData

variable {d : ℕ} (D : NuData K F d)

variable {D} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

theorem sec_ne_zero (hy : y D.good ≠ 0) : D.sec y ≠ 0 := by
  rw [sec_eq]; exact sPt_ne_zero D.h_li (kerVec_ne hy)

theorem exactPole (hy : y D.good ≠ 0) : ExactPoleH (D.sec y) D.Hn :=
  exactPoleH_of_not_mem (sec_ne_zero hy) (D.sec_mem y) (sec_not_mem hy)

theorem finrank_quot (hy : y D.good ≠ 0) :
    finrank K (Places.Rfin K F ⧸ Ideal.span {D.sec y}) = d + genusFK K F := by
  have h := finrank_quot_of_exactPoleH (sec_ne_zero hy) D.Hn_inf (exactPole hy)
  rw [D.Hn_deg] at h
  exact_mod_cast h

theorem finite_quot (hy : y D.good ≠ 0) : Module.Finite K (Places.Rfin K F ⧸ Ideal.span {D.sec y}) :=
  PlacesK.FDQ.finite _ (sec_ne_zero hy)

theorem hP (hy : y D.good ≠ 0) (w : Places.Rfin K F) :
    ∀ z ∈ D.Lw w, z ∈ Ideal.span {D.sec y} → ∃ y' ∈ D.Lp w, z = D.sec y * y' := by
  intro z hz hzs
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hzs
  refine ⟨t, mem_Linf_sub_of_mulH (sec_ne_zero hy) (exactPole hy) D.Hn_inf (D.isInf_Hw w) ?_, mul_comm _ _⟩
  rwa [mul_comm] at hz

theorem linIndep (hy : y D.good ≠ 0) :
    LinearIndependent K (fun i => Ideal.Quotient.mkₐ K (Ideal.span {D.sec y}) (D.e i)) := by
  have h3 := (good_factors hy).2.2.1
  rw [pres, map_famPres] at h3
  exact linIndep_mk_of_presDet (D.sec y) (secAt_mul_mem _ _ (D.hhL D.w0) y) (D.α D.w0) (D.β D.w0) (D.he D.w0)
    (hP hy D.w0) h3

theorem pres_ne_zero (hy : y D.good ≠ 0) (w : Places.Rfin K F) : y (D.pres w) ≠ 0 := by
  rw [pres, map_famPres]
  exact presDet_ne_zero_of_linIndep (D.sec y) _ (D.α w) (D.β w) (D.he w) (sec_ne_zero hy) (linIndep hy)

/-- **The zero set at a good point**: `N` simple zeros of `s`, and `Δ_{X - w} = Δ_1 · ∏_{P ∈ Z(s)} (X - w(P))`. -/
theorem zero_spec (hy : y D.good ≠ 0) :
    (∀ φ : Places.Rfin K F →ₐ[K] K, φ ∈ zeroFin (D.sec y) ↔ φ (D.sec y) = 0) ∧
      (zeroFin (k := K) (D.sec y)).card = d + genusFK K F ∧
      ∀ w, (D.det w).map y.toRingHom = C (y (D.pres w)) * ∏ φ ∈ zeroFin (k := K) (D.sec y), (X - C (φ w)) := by
  obtain ⟨Z, hZ, hcard, hdet⟩ := exists_zeroSet_of_res (D.sec y) (finite_quot hy) (finrank_quot hy)
    (fun w => (D.det w).map y.toRingHom) (fun w => y (D.pres w))
    (fun w => map_famDet_eq_li (kerVec K D.χ D.h) D.h (D.hhL w) (D.α w) (D.β w) (D.he w) w (D.hw w) y
      (finite_quot hy) (pres_ne_zero hy w) (linIndep hy) (finrank_quot hy)) D.w0 (res_ne hy)
  rw [zeroFin_eq hZ]
  exact ⟨hZ, hcard, hdet⟩

theorem map_det (hy : y D.good ≠ 0) (w : Places.Rfin K F) :
    (D.det w).map y.toRingHom = C (y (D.pres w)) * ∏ φ ∈ zeroFin (k := K) (D.sec y), (X - C (φ w)) :=
  (zero_spec hy).2.2 w

theorem lift_mem_zeroFin (hy : y D.good ≠ 0) (i : Fin d) : liftTuple y i ∈ zeroFin (D.sec y) :=
  ((zero_spec hy).1 _).2 (D.apply_sec y i)

end NuData

end Good

end RamanujanPetersson.JacLaw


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

/-- The coordinate ring of the good open `D(good) ⊂ Sym^d`. -/
abbrev Rg : Type _ := Localization.Away D.good

instance (priority := high) finiteType_Rg : Algebra.FiniteType K D.Rg := finiteType_away D.good

/-- The point of `Sym^d` below a point of `D(good)`. -/
noncomputable def yOf (x : D.Rg →ₐ[K] K) : SymRing K (Places.Rfin K F) d →ₐ[K] K :=
  x.comp (IsScalarTower.toAlgHom K _ D.Rg)

theorem yOf_apply (x : D.Rg →ₐ[K] K) (s : SymRing K (Places.Rfin K F) d) :
    D.yOf x s = x (algebraMap _ D.Rg s) := rfl

theorem yOf_good (x : D.Rg →ₐ[K] K) : D.yOf x D.good ≠ 0 := by
  rw [yOf_apply]
  exact ((IsLocalization.Away.algebraMap_isUnit (S := D.Rg) D.good).map x).ne_zero

open Classical in
/-- `ν(A) = Z(s) - A` at the point `x` of `D(good)`. -/
noncomputable def nuSet (x : D.Rg →ₐ[K] K) : Finset (Places.Rfin K F →ₐ[K] K) :=
  zeroFin (k := K) (D.sec (D.yOf x)) \ Finset.univ.image (liftTuple (D.yOf x))

theorem comp_algebraMap (x : D.Rg →ₐ[K] K) :
    x.toRingHom.comp (algebraMap (SymRing K (Places.Rfin K F) d) D.Rg) = (D.yOf x).toRingHom :=
  RingHom.ext fun _ => rfl

theorem map_monPoly_Rg (x : D.Rg →ₐ[K] K) (w : Places.Rfin K F) :
    ((monPoly (k := K) (g := d) w).map (algebraMap _ D.Rg)).map x.toRingHom =
      ∏ i, (X - C (liftTuple (D.yOf x) i w)) := by
  have h1 := map_symPt_monPoly (k := K) (liftTuple (D.yOf x)) w
  rw [symPt_liftTuple] at h1
  rw [Polynomial.map_map, comp_algebraMap, h1]

end NuData

end Nu

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Uniq =====
section

/-!
# S4-JacLaw, file O8a: uniqueness of `ν`, supports of points, padding and sum maps

* `ptSet y`: the support of a `k`-point `y` of `Sym^n` (a finset); `symPt_eq_of_image_eq` (reduced points with the same
  support are equal).
* `padMap φ c hd : Sym^d → R` with points `x ↦ φ(x) + c` and `sumMap φ ψ : Sym^(n+m) → R` with points
  `x ↦ φ(x) + ψ(x)`, both by the morphism criterion `liftPts`.
* `span_h`: the basis `h` of a `NuData` spans `L(Hn) ∩ B`; `nu_unique`: the zero set of the kernel section does not
  depend on the choice data, only on `Hn` and on any `d` of its zeros; `nuSet_eq_of_sub`: `ν(A') = Z \ A'` whenever
  `A' ⊆ Z = Z(s)` for a good section `s` with the same pole divisor.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Pts

open Classical

end Pts

section Morph

end Morph

section Uniq

variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

variable {d : ℕ}

variable {D : NuData K F d}

open Classical in
theorem nuSet_eq (D : NuData K F d) (x : D.Rg →ₐ[K] K) :
    D.nuSet x = zeroFin (k := K) (D.sec (D.yOf x)) \ ptSet (D.yOf x) := rfl

end NuData

end Uniq

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Step =====
section

/-!
# S4-JacLaw, file O8b: the set-level negation `nuF` and the step map `nuStep`

* `nuF D y = Z(sec y) \ A` for a point `y = A` of `Sym^d` (the negation `ν` as a finset); `card_nuF`,
  `zeroFin_eq_union`, `disjoint_nuF`.
* `swap_step`: if `A = P ⊔ Q` and `A' = P ∪ ν(A)` then `ν'(A') = Q` (any choice data with the same `Hn`): every law
  identity `r(a, m(a,b)) = b`, `m(a, r(a,c)) = c`, ... is two applications of it.
* `nuStep D ψ : Sym^g → T[1/ψ(good)]` for any `ψ : Sym^d → T` (`T` reduced f.g.): the composite of `ψ` and `ν`;
  `ptSet_nuStep` (its points are `nuF D (ψ x)`), `baseAway`, `exists_baseAway`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Away

end Away

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

namespace NuData

variable {d : ℕ}

variable {D : NuData K F d} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

theorem nuSet_eq_nuF (D : NuData K F d) (x : D.Rg →ₐ[K] K) : D.nuSet x = D.nuF (D.yOf x) := rfl

open Classical in
theorem ptSet_sub_zeroFin (hy : y D.good ≠ 0) : ptSet y ⊆ zeroFin (k := K) (D.sec y) := fun φ hφ => by
  obtain ⟨i, rfl⟩ := (mem_ptSet _ _).1 hφ
  exact lift_mem_zeroFin hy i

open Classical in
theorem zeroFin_eq_union (hy : y D.good ≠ 0) : zeroFin (k := K) (D.sec y) = ptSet y ∪ D.nuF y :=
  (Finset.union_sdiff_of_subset (ptSet_sub_zeroFin hy)).symm

end NuData

section Step

variable {T : Type*} [CommRing T] [Algebra K T] [IsReduced T] [Algebra.FiniteType K T]

namespace NuData

variable {d : ℕ}

theorem yOf_awayMap (D : NuData K F d) (ψ : SymRing K (Places.Rfin K F) d →ₐ[K] T)
    (x : Localization.Away (ψ D.good) →ₐ[K] K) :
    D.yOf (x.comp (Localization.awayMapₐ ψ D.good)) = (baseAway (ψ D.good) x).comp ψ := by
  ext s
  rw [yOf_apply, AlgHom.comp_apply, AlgHom.comp_apply, baseAway_apply]
  congr 1
  simp only [Localization.awayMapₐ, IsLocalization.Away.mapₐ_apply, IsLocalization.Away.map,
    IsLocalization.map_eq]
  rfl

end NuData

end Step

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacLaw_Div =====
section

/-!
# S4-JacLaw, file O8d: divisors of good sections

* `not_isField_Rfin`; `ptP φ`: the prime divisor `ker φ` of a point `φ` of the chart `B = Rfin K F`
  (`ptP_injective`, `exists_ptP`, `mem_ptP`).
* `Zdiv S = Σ_{φ ∈ S} [ptP φ]`: `Zdiv_inl_ptP`, `Zdiv_inr`, `Zdiv_union`, `Zdiv_nonneg`, `Zdiv_injective`.
* `cnt_ne_zero_iff`: `cnt P b ≠ 0 ↔ b ∈ P`; `apply_eq_zero_of_ord`.
* **`div_sec`**: at a good point the `N` zeros of `s = sec y` are simple, `div s = Zdiv Z(s) - Hn`;
  `div_sec'`: `div s = Zdiv (ptSet y) + Zdiv (nuF y) - Hn`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR

section Div

open Classical

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

variable {d : ℕ} {D : NuData K F d} {y : SymRing K (Places.Rfin K F) d →ₐ[K] K}

/-- **Divisor of a good section**: `div (sec y) = Zdiv Z(sec y) - Hn` (the `N` zeros are simple). -/
theorem div_sec (hy : y D.good ≠ 0) :
    PlacesK.div (incB K F (D.sec y)) = Zdiv (zeroFin (k := K) (D.sec y)) - D.Hn := by
  have hs0 := NuData.sec_ne_zero hy
  obtain ⟨hZ, hcard, -⟩ := NuData.zero_spec hy
  have hnot : ∀ φ, φ ∉ zeroFin (k := K) (D.sec y) → Places.cnt (ptP φ) (D.sec y) = 0 := fun φ hφ => by
    by_contra h
    exact hφ ((hZ φ).2 (mem_ptP.1 ((cnt_ne_zero_iff _ hs0).1 h)))
  have hpos : ∀ φ ∈ zeroFin (k := K) (D.sec y), Places.cnt (ptP φ) (D.sec y) ≠ 0 := fun φ hφ =>
    (cnt_ne_zero_iff _ hs0).2 (mem_ptP.2 ((hZ φ).1 hφ))
  have hT : (PlacesK.finite_cnt hs0).toFinset = (zeroFin (k := K) (D.sec y)).image ptP := by
    ext P
    obtain ⟨φ, rfl⟩ := exists_ptP P
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image]
    constructor
    · intro h
      exact ⟨φ, by_contra fun hφ => h (hnot φ hφ), rfl⟩
    · rintro ⟨ψ, hψ, e⟩
      rw [← e]
      exact hpos ψ hψ
  have hsum : ∑ φ ∈ zeroFin (k := K) (D.sec y), Places.cnt (ptP φ) (D.sec y) =
      (zeroFin (k := K) (D.sec y)).card := by
    have h1 := PlacesK.finrank_quot_span (K := K) hs0
    rw [NuData.finrank_quot hy, hT, Finset.sum_image (fun a _ b _ e => ptP_injective e)] at h1
    simp only [deg_eq_one, mul_one] at h1
    rw [hcard]
    exact h1.symm
  have hone : ∀ φ ∈ zeroFin (k := K) (D.sec y), Places.cnt (ptP φ) (D.sec y) = 1 := by
    intro φ hφ
    by_contra hne
    have hlt : 1 < Places.cnt (ptP φ) (D.sec y) := by have := hpos φ hφ; omega
    have := Finset.sum_lt_sum (f := fun _ => 1) (g := fun ψ => Places.cnt (ptP ψ) (D.sec y))
      (s := zeroFin (k := K) (D.sec y)) (fun ψ hψ => Nat.one_le_iff_ne_zero.2 (hpos ψ hψ)) ⟨φ, hφ, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, hsum] at this
    exact lt_irrefl _ this
  ext (P | P)
  · obtain ⟨φ, rfl⟩ := exists_ptP P
    have e1 : PlacesK.div (incB K F (D.sec y)) (Sum.inl (ptP φ)) = Places.ord (ptP φ) (incB K F (D.sec y)) :=
      PlacesK.div_apply _ _
    rw [e1, incB_apply, PlacesK.ord_algebraMap _ hs0, Finsupp.coe_sub, Pi.sub_apply, Zdiv_inl_ptP, D.Hn_inf (ptP φ)]
    split_ifs with h
    · rw [hone φ h]; simp
    · rw [hnot φ h]; simp
  · have e1 : PlacesK.div (incB K F (D.sec y)) (Sum.inr P) = Places.ord P (incB K F (D.sec y)) :=
      PlacesK.div_apply _ _
    rw [e1, Finsupp.coe_sub, Pi.sub_apply, Zdiv_inr, NuData.exactPole hy P]
    simp

theorem div_sec' (hy : y D.good ≠ 0) :
    PlacesK.div (incB K F (D.sec y)) = Zdiv (ptSet y) + Zdiv (D.nuF y) - D.Hn := by
  rw [div_sec hy, NuData.zeroFin_eq_union hy, Zdiv_union (NuData.disjoint_nuF D y)]

theorem incB_sec_ne_zero (hy : y D.good ≠ 0) : incB K F (D.sec y) ≠ 0 := fun h =>
  NuData.sec_ne_zero hy (incB_injective (h.trans (map_zero _).symm))

end Div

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

/-- **The class of `ν(A)`**: `[ν(A)] = [Hn] - [A]`. -/
theorem clsK_nuF {d : ℕ} {D : NuData K F d} {y : SymRing K (Rfin K F) d →ₐ[K] K} (hy : y D.good ≠ 0) :
    clsK K F (Zdiv (D.nuF y)) = clsK K F D.Hn - clsK K F (Zdiv (ptSet y)) := by
  have h0 : clsK K F (PlacesK.div (incB K F (D.sec y))) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (div_mem_PrincK K F (incB_sec_ne_zero hy))
  rw [div_sec' hy, clsK_sub, clsK_add] at h0
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h0]
  abel

end AJLoc

end RamanujanPetersson.JacComplete


end

-- ===== S4.Def_RP_JacFrob_BrC =====
section

/-!
# S4-JacFrob, part BrC (bridge 2): contraction of places of `F-bar` to the levels `F_{lev j}`

* generic (a constant field extension `h`): `isIntegral_algFin/Inf h` (the ring pairs are integral),
  `coe_algFin/Inf h` (the pair maps are the field inclusion);
* `coe_incF`; `finR_pair`, `infR_pair` (`finR m ∘ (pair map) = finR i` for `lev i ∣ lev m`);
* **`isIntegral_finR j`, `isIntegral_infR j`**: `Rfin(F-bar)` (`Rinf(F-bar)`) is integral over the level ring;
* generic `asIdeal_contFin/Inf h` (the level contraction is `comap` of the pair map);
* `contFinB j`, `contInfB j` (`w ↦ w ∩ Rfin_j` via `HeightOneSpectrum.under`), `asIdeal_contFinB/InfB` (`= comap (finR j)`),
  `mem_contFinB`, `mem_contInfB`; `contB_inl/inr`, `contractNN_inl/inr`;
* **`contB j : Place (F-bar) → Place (F_{lev j})`**; `isLeft_contB`; **`contractNN_contB`** (compatible with the
  contractions between levels); **`exists_contB_eq`** (lying over); **`finite_contB`** (finite fibres).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section PairInt

end PairInt

section Cont

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

variable (hk : constField Fq F = ⊥)

/-- **Contraction** of places of `F-bar` to the level `F_{lev j}`. -/
noncomputable def contB (j : ℕ) :
    Places.Place (kbar Fq Ω) (Fbar Fq F Ω) → Places.Place (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j)) :=
  Sum.map (contFinB Fq F Ω hk j) (contInfB Fq F Ω hk j)

theorem contB_inl (j : ℕ) (w : HeightOneSpectrum (Rfin (kbar Fq Ω) (Fbar Fq F Ω))) :
    contB Fq F Ω hk j (Sum.inl w) = Sum.inl (contFinB Fq F Ω hk j w) := rfl

theorem contB_inr (j : ℕ) (w : HeightOneSpectrum (Rinf (kbar Fq Ω) (Fbar Fq F Ω))) :
    contB Fq F Ω hk j (Sum.inr w) = Sum.inr (contInfB Fq F Ω hk j w) := rfl

theorem isLeft_contB (j : ℕ) (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) :
    (contB Fq F Ω hk j P).isLeft = P.isLeft := by
  rcases P with w | w
  · rw [contB_inl, Sum.isLeft_inl, Sum.isLeft_inl]
  · rw [contB_inr, Sum.isLeft_inr, Sum.isLeft_inr]

/-- **Compatibility** with the contractions between levels. -/
theorem contractNN_contB {i j : ℕ} [Fact (lev i ∣ lev j)] (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) :
    contractNN Ω hk (lev i) (lev j) (contB Fq F Ω hk j P) = contB Fq F Ω hk i P := by
  rcases P with w | w
  · rw [contB_inl, contB_inl, contractNN_inl]
    congr 1
    apply HeightOneSpectrum.ext
    rw [asIdeal_contFin, asIdeal_contFinB, asIdeal_contFinB, Ideal.comap_comap]
    congr 1
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply]
    exact finR_pair Fq F Ω hk a
  · rw [contB_inr, contB_inr, contractNN_inr]
    congr 1
    apply HeightOneSpectrum.ext
    rw [asIdeal_contInf, asIdeal_contInfB, asIdeal_contInfB, Ideal.comap_comap]
    congr 1
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply]
    exact infR_pair Fq F Ω hk a

/-- **Lying over**: every place of a level is a contraction of a place of `F-bar`. -/
theorem exists_contB_eq (j : ℕ) (Q : Places.Place (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    ∃ P, contB Fq F Ω hk j P = Q := by
  rcases Q with v | v
  · letI := (finR Fq F Ω j).toAlgebra
    letI : Module (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) := Algebra.toModule
    haveI := isIntegral_finR Fq F Ω hk j
    haveI : Module.IsTorsionFree (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) :=
      Module.isTorsionFree_iff_algebraMap_injective.2 (by
        rw [RingHom.algebraMap_toAlgebra]; exact finR_injective Fq F Ω j)
    obtain ⟨w, hw⟩ := RamanujanPetersson.PicDescent.exists_under_eq (B := Rfin (kbar Fq Ω) (Fbar Fq F Ω)) v
    exact ⟨Sum.inl w, by rw [contB_inl]; exact congrArg Sum.inl hw⟩
  · letI := (infR Fq F Ω j).toAlgebra
    letI : Module (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) := Algebra.toModule
    haveI := isIntegral_infR Fq F Ω hk j
    haveI : Module.IsTorsionFree (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) :=
      Module.isTorsionFree_iff_algebraMap_injective.2 (by
        rw [RingHom.algebraMap_toAlgebra]; exact infR_injective Fq F Ω j)
    obtain ⟨w, hw⟩ := RamanujanPetersson.PicDescent.exists_under_eq (B := Rinf (kbar Fq Ω) (Fbar Fq F Ω)) v
    exact ⟨Sum.inr w, by rw [contB_inr]; exact congrArg Sum.inr hw⟩

/-- **Finite fibres** of the contraction. -/
theorem finite_contB (j : ℕ) (Q : Places.Place (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) :
    {P | contB Fq F Ω hk j P = Q}.Finite := by
  rcases Q with v | v
  · letI := (finR Fq F Ω j).toAlgebra
    letI : Module (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) := Algebra.toModule
    haveI := isIntegral_finR Fq F Ω hk j
    haveI : Module.IsTorsionFree (Rfin (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rfin (kbar Fq Ω) (Fbar Fq F Ω)) :=
      Module.isTorsionFree_iff_algebraMap_injective.2 (by
        rw [RingHom.algebraMap_toAlgebra]; exact finR_injective Fq F Ω j)
    refine ((RamanujanPetersson.PicDescent.finite_under (B := Rfin (kbar Fq Ω) (Fbar Fq F Ω)) v).image
      Sum.inl).subset ?_
    rintro (w | w) hw
    · rw [Set.mem_setOf_eq, contB_inl] at hw
      exact ⟨w, Sum.inl.inj hw, rfl⟩
    · rw [Set.mem_setOf_eq, contB_inr] at hw
      exact absurd hw Sum.inr_ne_inl
  · letI := (infR Fq F Ω j).toAlgebra
    letI : Module (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) := Algebra.toModule
    haveI := isIntegral_infR Fq F Ω hk j
    haveI : Module.IsTorsionFree (Rinf (Lc Fq Ω (lev j)) (Fc Fq F Ω (lev j))) (Rinf (kbar Fq Ω) (Fbar Fq F Ω)) :=
      Module.isTorsionFree_iff_algebraMap_injective.2 (by
        rw [RingHom.algebraMap_toAlgebra]; exact infR_injective Fq F Ω j)
    refine ((RamanujanPetersson.PicDescent.finite_under (B := Rinf (kbar Fq Ω) (Fbar Fq F Ω)) v).image
      Sum.inr).subset ?_
    rintro (w | w) hw
    · rw [Set.mem_setOf_eq, contB_inl] at hw
      exact absurd hw Sum.inl_ne_inr
    · rw [Set.mem_setOf_eq, contB_inr] at hw
      exact ⟨w, Sum.inr.inj hw, rfl⟩

end Cont

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_JacFrob_BrO =====
section

/-!
# S4-JacFrob, part BrO (bridge 3): `F-bar / F_{lev j}` is unramified

* generic: `ord_liesOver_mul` (`ord_w (x) = e(w | v) · ord_v x` for `w` over `v`, from Mathlib `valuation_liesOver`);
* `ord_contFinB_mul`, `ord_contInfB_mul` (the same for the contraction to a level);
* `placeOrd_inl_bar/inr_bar` (`Place.ord` on `F-bar`, which has no `Fintype` constants);
* **`ord_contFinB`, `ord_contInfB`, `ord_contB`**: `ord_{contB j P} f = ord_P f` for `f ∈ F_{lev j}` (a uniformizer of
  `P` lies in some level `M`, forcing `e = 1` there, and the levels are unramified over each other).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Polynomial

namespace RamanujanPetersson.JacFrob

open Polynomial IsDedekindDomain RamanujanPetersson.PicDescent Places

section GenOrd

end GenOrd

section Unram

variable (Fq : Type*) [Field Fq] [Fintype Fq]
variable (F : Type*) [Field F] [Algebra Fq F]
variable (Ω : Type*) [Field Ω] [Algebra Fq Ω] [Algebra F Ω] [IsScalarTower Fq F Ω]
variable [DecidableEq (RatFunc Fq)] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]
variable [IsAlgClosed Ω]
variable (hk : constField Fq F = ⊥)

include hk in
/-- **Unramified**: orders at the contraction agree with orders upstairs. -/
theorem ord_contFinB (j : ℕ) (w : HeightOneSpectrum (Rfin (kbar Fq Ω) (Fbar Fq F Ω))) (f : Fc Fq F Ω (lev j)) :
    Places.ord (contFinB Fq F Ω hk j w) f = Places.ord w (incF Fq F Ω j f) := by
  obtain ⟨t, ht⟩ := HeightOneSpectrum.valuation_exists_uniformizer (K := Fbar Fq F Ω) (v := w)
  obtain ⟨M0, hM0⟩ := exists_lev_of_mem_Fbar (t : Fbar Fq F Ω).2
  obtain ⟨M, hjM, hM0M⟩ : ∃ M, j ≤ M ∧ M0 ≤ M := ⟨max j M0, le_max_left _ _, le_max_right _ _⟩
  haveI : Fact (lev j ∣ lev M) := ⟨lev_dvd_lev hjM⟩
  let tM : Fc Fq F Ω (lev M) := ⟨(t : Ω), Fc_le (lev_dvd_lev hM0M) hM0⟩
  have htM : incF Fq F Ω M tM = t := Subtype.ext (coe_incF Fq F Ω M tM)
  have ht1 : Places.ord w t = 1 := by
    simp only [Places.ord, ht, WithZero.log_exp, neg_neg]
  have h1 := ord_contFinB_mul Fq F Ω hk M w tM
  rw [htM, ht1] at h1
  have he := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) h1.symm
  have hf : incF Fq F Ω j f = incF Fq F Ω M (algebraMap (Fc Fq F Ω (lev j)) (Fc Fq F Ω (lev M)) f) :=
    Subtype.ext (by rw [coe_incF, coe_incF, coe_algebraMap_FF])
  rw [hf, ord_contFinB_mul Fq F Ω hk M w, he, one_mul]
  have h2 := ord_contractNN hk (n := lev j) (N := lev M) (contB Fq F Ω hk M (Sum.inl w)) f
  rw [contractNN_contB, contB_inl, contB_inl, Place.ord_inl, Place.ord_inl] at h2
  exact h2

include hk in
/-- **Unramified**: orders at the contraction agree with orders upstairs. -/
theorem ord_contInfB (j : ℕ) (w : HeightOneSpectrum (Rinf (kbar Fq Ω) (Fbar Fq F Ω))) (f : Fc Fq F Ω (lev j)) :
    Places.ord (contInfB Fq F Ω hk j w) f = Places.ord w (incF Fq F Ω j f) := by
  obtain ⟨t, ht⟩ := HeightOneSpectrum.valuation_exists_uniformizer (K := Fbar Fq F Ω) (v := w)
  obtain ⟨M0, hM0⟩ := exists_lev_of_mem_Fbar (t : Fbar Fq F Ω).2
  obtain ⟨M, hjM, hM0M⟩ : ∃ M, j ≤ M ∧ M0 ≤ M := ⟨max j M0, le_max_left _ _, le_max_right _ _⟩
  haveI : Fact (lev j ∣ lev M) := ⟨lev_dvd_lev hjM⟩
  let tM : Fc Fq F Ω (lev M) := ⟨(t : Ω), Fc_le (lev_dvd_lev hM0M) hM0⟩
  have htM : incF Fq F Ω M tM = t := Subtype.ext (coe_incF Fq F Ω M tM)
  have ht1 : Places.ord w t = 1 := by
    simp only [Places.ord, ht, WithZero.log_exp, neg_neg]
  have h1 := ord_contInfB_mul Fq F Ω hk M w tM
  rw [htM, ht1] at h1
  have he := Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg _) h1.symm
  have hf : incF Fq F Ω j f = incF Fq F Ω M (algebraMap (Fc Fq F Ω (lev j)) (Fc Fq F Ω (lev M)) f) :=
    Subtype.ext (by rw [coe_incF, coe_incF, coe_algebraMap_FF])
  rw [hf, ord_contInfB_mul Fq F Ω hk M w, he, one_mul]
  have h2 := ord_contractNN hk (n := lev j) (N := lev M) (contB Fq F Ω hk M (Sum.inr w)) f
  rw [contractNN_contB, contB_inr, contB_inr, Place.ord_inr, Place.ord_inr] at h2
  exact h2

/-- **Unramified** (places): `ord_{contB j P} f = ord_P f` for `f ∈ F_{lev j}`. -/
theorem ord_contB (j : ℕ) (P : Places.Place (kbar Fq Ω) (Fbar Fq F Ω)) (f : Fc Fq F Ω (lev j)) :
    (contB Fq F Ω hk j P).ord f = P.ord (incF Fq F Ω j f) := by
  rcases P with w | w
  · rw [contB_inl, Place.ord_inl, placeOrd_inl_bar, ord_contFinB]
  · rw [contB_inr, Place.ord_inr, placeOrd_inr_bar, ord_contInfB]

end Unram

end RamanujanPetersson.JacFrob


end


