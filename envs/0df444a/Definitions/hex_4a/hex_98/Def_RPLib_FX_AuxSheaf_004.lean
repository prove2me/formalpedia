-- Prove2me | Definitions.hex_4a.hex_98.Def_RPLib_FX_AuxSheaf_004
-- name    : RPLib_FX_AuxSheaf_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T11:23:41.677284+00:00
-- url     : https://prove2.me/theorems/4a987065-f1d0-59d5-b05b-f83c59c7734d
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 004
-- statement:
--   File 004 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AuxSheaf_Fib`: S4-AuxSheaf, part 1: the fibres of `pr_1^* F ⊗ L_ψ(Fn)` and the stalks of `R^q pr_!` (general `F`)
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--   * `S4.Def_RP_AuxSheaf_Unit`: S4-AuxSheaf L2h-a: the unit hypotheses on the Artin-Schreier character
--   * `S4.Def_RP_AuxSheaf_TwKx`: S4-AuxSheaf L2j-a: `H¹_c(π₁(A¹_k), ρ ⊗ L_ψ(f₀))` is free of rank `r(N-1)` for an arithmetic model `ρ`
--   * `S4.Def_RP_EtH2W_TwS`: S4-EtH2-W, phase 3 (TwS): towers of K-model local data (perfect residue fields)
--   * `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
--   * `S4.Def_RP_EtH2W_ASR`: S4-EtH2-W (f), phase 2, `ASR`: Artin-Schreier roots and the absolute wild inertia
--   * `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
--   * `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
--   * `S4.Def_RP_EtH2W_Lps`: S4-EtH2-W (f1), `Lps`: `L_ψ(f)` is totally wild at `∞`
--   * `S4.Def_RP_EtH2W_Tns`: S4-EtH2-W (f2), `Tns`: `F ⊗ L_ψ(f)` is totally wild at `∞` for `F` tame at `∞`
--   * `S4.Def_RP_AuxSheaf_K6c`: S4-AuxSheaf, part 2: K6 for general `F`, from the fibrewise count (K4C)
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_40.hex_0a.Def_RPLib_FX_Lisse2D_100

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 004

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AuxSheaf_Fib`: S4-AuxSheaf, part 1: the fibres of `pr_1^* F ⊗ L_ψ(Fn)` and the stalks of `R^q pr_!` (general `F`)
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
* `S4.Def_RP_AuxSheaf_Unit`: S4-AuxSheaf L2h-a: the unit hypotheses on the Artin-Schreier character
* `S4.Def_RP_AuxSheaf_TwKx`: S4-AuxSheaf L2j-a: `H¹_c(π₁(A¹_k), ρ ⊗ L_ψ(f₀))` is free of rank `r(N-1)` for an arithmetic model `ρ`
* `S4.Def_RP_EtH2W_TwS`: S4-EtH2-W, phase 3 (TwS): towers of K-model local data (perfect residue fields)
* `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
* `S4.Def_RP_EtH2W_ASR`: S4-EtH2-W (f), phase 2, `ASR`: Artin-Schreier roots and the absolute wild inertia
* `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
* `S4.Def_RP_EtH2W_ASV`: S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart
* `S4.Def_RP_EtH2W_Lps`: S4-EtH2-W (f1), `Lps`: `L_ψ(f)` is totally wild at `∞`
* `S4.Def_RP_EtH2W_Tns`: S4-EtH2-W (f2), `Tns`: `F ⊗ L_ψ(f)` is totally wild at `∞` for `F` tame at `∞`
* `S4.Def_RP_AuxSheaf_K6c`: S4-AuxSheaf, part 2: K6 for general `F`, from the fibrewise count (K4C)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AuxSheaf_Fib =====
section

/-!
# S4-AuxSheaf, part 1: the fibres of `pr_1^* F ⊗ L_ψ(Fn)` and the stalks of `R^q pr_!` (general `F`)

* `fibPullIso`: `fibSec^* pr_T^* M ≅ M`;
* **`fibFamIsoF`**: `fibSec^* (L_ψ(Fn) ⊗ pr_T^* M) ≅ M ⊗ L_ψ(f)` when `fibSec^* Fn = f`;
* **`auxStalkL`**: at a `K`-rational geometric point `s`, `(R^q pr_! (L_ψ(Fn) ⊗ pr_T^* M))_s ≃ₗ[Λ] H^q_c(A^1_K, M ⊗ L_ψ(f))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.AuxSheaf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.Lisse2D

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (s : GeomPt S) [IsIso (s.pt ≫ gS)]

/-- `fibSec^* pr_T^* M ≅ M`. -/
def fibPullIso (M : EtSh Λ (A1 K)) :
    (pull (fibSec K gS s) Λ).obj ((pull (pullback.fst (A1.toSpecK K) gS) Λ).obj M) ≅ M :=
  ((pullCompIso Λ (fibSec K gS s) (pullback.fst (A1.toSpecK K) gS)).app M).symm ≪≫
    (pullCongr Λ (fibSec_fst K gS s)).app M ≪≫ (EtLeray.pullIdIso Λ (A1 K)).app M

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_EtH2W_WInf =====
section

/-!
# S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`

* `tInf k`, `jInf k`, `sInf k`: the point `∞` on the `∞`-chart `k[X]` (`X = 1/T`) and the overlap
  `U∞ = Spec k[X] ×_{P¹} A¹` with its two open immersions;
* **`WInf k G`** `:= WildBase (tInf k) (jInf k) ((res (sInf k) Λ).obj G)` (absolute wild inertia at `∞`);
* `WGen k G` (generic-stalk form, along `θ∞ = thetaP1 (chartA1 k) ∞`) and **`wInf_of_wGen`**;
* `WTame k F`: `Pw` acts trivially on the generic stalk of `F`;
* **`hc2_eq_zero_of_wInf`**: `H²_c(A¹, G) = 0` for `G` lisse with `WInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k]

/-- `jI : U∞ ⟶ Spec k[X]` (the `∞`-chart side of the overlap). -/
abbrev jInf : pullback (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) ⟶ A1 k :=
  pullback.fst (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)

/-- `sI : U∞ ⟶ A¹` (the `A¹` side of the overlap). -/
abbrev sInf : pullback (PushBC.p1Chart k (P1.infPt k)) (chartA1 k) ⟶ A1 k :=
  pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)

/-- `θ∞ : Gal(η̄, ∞-chart) ≃* Gal(η̄, A¹)`. -/
abbrev thInf : Gal (GenBr.genPt k[X]) ≃* Gal (GenBr.genPt k[X]) :=
  GenTr.thetaP1 (chartA1 k) (P1.infPt k)

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AuxSheaf_Unit =====
section

/-!
# S4-AuxSheaf L2h-a: the unit hypotheses on the Artin-Schreier character

Over a local ring `Λ` killed by `l^n` (`l ∤ q`), every value `c ≠ 1` of an additive character `ψ` of a finite field has
`c - 1` a unit (**`isUnit_addChar_sub_one`**, from `c^p = 1`, `p` a unit, and the geometric sum); for the AS character
`asChi h ψ` this gives the hypotheses `hχ`/`hχu` of `basis_h1c_twist` (**`asChi_unit`**, **`exists_asChi_ne_one`**).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AuxSheaf

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a EtOrth

section Ring

/-- In a local ring, `c ≠ 1` with `c ^ p = 1` and `p` a unit has `c - 1` a unit. -/
theorem isUnit_sub_one_of_pow {Λ : Type} [CommRing Λ] [IsLocalRing Λ] {c : Λ} {p : ℕ} (hc : c ^ p = 1)
    (hp : IsUnit (p : Λ)) (hc1 : c ≠ 1) : IsUnit (c - 1) := by
  by_contra h
  have hm : c - 1 ∈ IsLocalRing.maximalIdeal Λ := (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)
  have hs : IsUnit (∑ i ∈ Finset.range p, c ^ i) := by
    by_contra hs
    have hsm : (∑ i ∈ Finset.range p, c ^ i) ∈ IsLocalRing.maximalIdeal Λ :=
      (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hs)
    have hd : ∀ i ∈ Finset.range p, c ^ i - 1 ∈ IsLocalRing.maximalIdeal Λ := fun i _ => by
      obtain ⟨t, ht⟩ := sub_dvd_pow_sub_pow c 1 i
      rw [one_pow] at ht
      rw [ht]
      exact Ideal.mul_mem_right _ _ hm
    have hsum : (∑ i ∈ Finset.range p, (c ^ i - 1)) ∈ IsLocalRing.maximalIdeal Λ := Ideal.sum_mem _ hd
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one] at hsum
    have hpm : (p : Λ) ∈ IsLocalRing.maximalIdeal Λ := by
      have h2 := Ideal.sub_mem _ hsm hsum
      rwa [sub_sub_cancel] at h2
    exact (IsLocalRing.mem_maximalIdeal _).1 hpm hp
  have h0 : (∑ i ∈ Finset.range p, c ^ i) * (c - 1) = 0 := by
    rw [geom_sum_mul, hc, sub_self]
  exact hc1 (sub_eq_zero.1 ((IsUnit.mul_right_eq_zero hs).1 h0))

/-- `m` is a unit in a ring where `k = 0`, for `m` coprime to `k`. -/
theorem isUnit_natCast_of_coprime {R : Type} [CommRing R] {m k : ℕ} (hk : (k : R) = 0) (hc : Nat.Coprime m k) :
    IsUnit (m : R) := by
  have h := Nat.gcd_eq_gcd_ab m k
  rw [hc.gcd_eq_one, Nat.cast_one] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [hk, zero_mul, add_zero] at h'
  exact ⟨⟨(m : R), _, h'.symm, (mul_comm _ _).trans h'.symm⟩, rfl⟩

/-- Every value `≠ 1` of an additive character of a finite field `F` with values in a local ring killed by `l^n`,
`l ∤ |F|`, is `≡ 1` only up to a unit: `ψ a - 1` is a unit. -/
theorem isUnit_addChar_sub_one {F : Type} [Field F] [Fintype F] {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
    (ψ : AddChar F Λ) (l : ℕ) [Fact l.Prime] (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0) (hlq : ¬ l ∣ Fintype.card F)
    (a : F) (ha : ψ a ≠ 1) : IsUnit (ψ a - 1) := by
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨k, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hpl : ringChar F ≠ l := by
    rintro hpl
    apply hlq
    rw [hcard, ← hpl]
    exact dvd_pow_self _ k.ne_zero
  have hcop : Nat.Coprime (ringChar F) (l ^ n) :=
    Nat.Coprime.pow_right n ((Nat.coprime_primes hp Fact.out).2 hpl)
  refine isUnit_sub_one_of_pow ?_ (isUnit_natCast_of_coprime hΛ hcop) ha
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]

end Ring

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] (f : Rfin Fq (RatFunc Fq))

/-- `hχu` for the AS character. -/
theorem asChi_unit {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
    (ψ : AddChar Fq Λ) (l : ℕ) [Fact l.Prime] (n : ℕ) (hΛ : ((l ^ n : ℕ) : Λ) = 0) (hlq : ¬ l ∣ Fintype.card Fq)
    (σ : asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f) (hσ : asChi Fq f h ψ σ ≠ 1) : IsUnit (asChi Fq f h ψ σ - 1) :=
  isUnit_addChar_sub_one ψ l n hΛ hlq (h.val σ) hσ

/-- `hχ` for the AS character. -/
theorem exists_asChi_ne_one {N : ℕ} (h : (covM Fq (asMf_mem Fq f)).IsASGen Fq (asMf Fq f) (asY Fq f)
      (algebraMap (Rfin Fq (RatFunc Fq)) (RatFunc Fq) f) N) {Λ : Type} [CommRing Λ] [Nontrivial Λ]
    (ψ : AddChar Fq Λ) (hψ : ∃ a, IsUnit (ψ a - 1)) : ∃ σ, asChi Fq f h ψ σ ≠ 1 := by
  obtain ⟨a, ha⟩ := hψ
  obtain ⟨σ, hσ⟩ : ∃ σ : asMf Fq f ≃ₐ[RatFunc Fq] asMf Fq f, h.val σ = a :=
    (h.val_bijective (Classical.choice (nonempty_infPlace Fq (asMf Fq f)))).2 a
  refine ⟨σ, fun h1 => not_isUnit_zero (M₀ := Λ) ?_⟩
  have h2 : ψ (h.val σ) - 1 = 0 := sub_eq_zero.2 h1
  rw [hσ] at h2
  rwa [h2] at ha

end AS

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_AuxSheaf_TwKx =====
section

/-!
# S4-AuxSheaf L2j-a: `H¹_c(π₁(A¹_k), ρ ⊗ L_ψ(f₀))` is free of rank `r(N-1)` for an arithmetic model `ρ`

For a finite field `𝔽_q`, `f₀ ∈ 𝔽_q[X]` of degree `N ≥ 1` with `p ∤ N`, and a representation `ρ_W` of `π₁(k[X])` on a
free `Λ`-module `W` of rank `r` that comes from a finite Galois cover `M₁` of `𝔽_q(T)` unramified over `R_fin`
(`ρ_W = ρ ∘ resPt ∘ φ`) whose `∞`-upper-numbering group from `N` on acts trivially: **`basis_h1c_twist_kX`**,
`H¹_c(π₁(k[X]), ρ_W ⊗ L_ψ(f₀))` is free of rank `r(N-1)` (`basis_h1c_twist` through `h1cA1`, with the AS cover of
`f₀` as `M₂` and `asChi` as `χ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsDedekindDomain

namespace RamanujanPetersson.AuxSheaf

open Places GalCover GOS ArtinSchreier EtPi1Geo Lefschetz CurveCoh CP4a EtOrth
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert

section Kx

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

end Kx

section Model

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (p : ℕ) [Fact p.Prime] (k' K FK : Type) [Field k'] [Fintype k'] [CharP k' p] [DecidableEq (RatFunc k')]
  [Field K] [IsAlgClosed K] [Algebra k' K] [Algebra.IsAlgebraic k' K] [Field FK] [Algebra K[X] FK]
  [IsFractionRing K[X] FK]

/-- **Arithmetic model over the finite field `k'`** of a representation `ρ_W` of `π₁(K[X])`: `ρ_W = ρ ∘ resPt ∘ φ`
for a finite Galois `M₁/k'(T)` unramified over `R_fin` whose `∞`-upper-numbering groups from `N` on act trivially
(the `∞`-breaks of `ρ_W` are `< N`). -/
def ModelRep {Λ W : Type} [CommRing Λ] [AddCommGroup W] [Module Λ W] (ρW : Representation Λ (Pi1 K[X] FK) W)
    (N : ℕ) : Prop :=
  ∃ (M1 : IntermediateField (RatFunc k') (AlgebraicClosure (RatFunc k'))) (_ : FiniteDimensional (RatFunc k') M1)
    (_ : IsGalois (RatFunc k') M1) (hM1 : M1 ∈ unramSet (Rfin k' (RatFunc k')) (RatFunc k'))
    (h1 : M1 ≤ maxUnram (Rfin k' (RatFunc k')) (RatFunc k')) (ρ : Representation Λ (M1 ≃ₐ[RatFunc k'] M1) W),
    (∀ P : HeightOneSpectrum (infChart k' M1), ∀ σ ∈ ((covM k' hM1).infRamFn k' M1 P).upper N, ρ σ.1 = 1) ∧
      ∀ σ, ρW σ = ρ (resPt (Rfin k' (RatFunc k')) (RatFunc k') h1 (phiG p k' K FK σ))

end Model

section KLevel

end KLevel

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_EtH2W_TwS =====
section

/-!
# S4-EtH2-W, phase 3 (TwS): towers of K-model local data (perfect residue fields)

Copies of `Swan.exists_adicAdd_fixed_eq` / `Swan.inertiaLocData_val` / `Swan.inertiaTower` for the K-model, where
residue fields are images of an algebraically closed `k` (so perfect, not finite):

* `perfectField_under_of_res`: every residue field under such a prime is perfect;
* `exists_adicAdd_fixed_eq'`: for `H ≤ inertia Q`, `v_Q(x) ∈ |H| ℤ` for nonzero `H`-fixed `x`;
* `resLocData_val`: the `val` condition for `AbsWild.resLocData`;
* `resTower`: `AbsWild.resLocData` at `Q ⊆ S` and `Q' ⊆ S'` (with `Q' ∩ S = Q`) form a `Swan.LocData.Tower` along
  `L → L'` and any `rI : I(Q') →* I(Q)` lifting `r`, given that `rI` is onto. Herbrand (`Tower.map_upper`) follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W.Tw

section Val

end Val

section Tow

variable {R S S' : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S] [CommRing S'] [IsDedekindDomain S'] [Algebra R S] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S'] [FaithfulSMul R S] [FaithfulSMul S S'] [Module.Finite R S] [Module.Finite R S'] [Module.Finite S S'] [Module.IsTorsionFree R S] [Module.IsTorsionFree R S'] [Module.IsTorsionFree S S'] {G G' : Type*} [Group G] [Group G'] [Finite G] [Finite G'] [MulSemiringAction G S] [MulSemiringAction G' S'] [IsGaloisGroup G R S] [IsGaloisGroup G' R S'] {r : G' →* G} {L L' : Type*} [Field L] [Field L'] [Algebra S L] [IsFractionRing S L] [Algebra S' L'] [IsFractionRing S' L'] [Algebra L L'] [Algebra S L'] [IsScalarTower S L L'] [IsScalarTower S S' L'] [MulSemiringAction G L] [MulSemiringAction G' L'] (Q : HeightOneSpectrum S) (Q' : HeightOneSpectrum S') (k : Type) [Field k] [IsAlgClosed k] (rI : Q'.asIdeal.inertia G' →* Q.asIdeal.inertia G) (hrI : ∀ σ, (rI σ : G) = r σ)

include hrI in
/-- The kernel of `rI` is the inertia group of `Q'` in `ker r`. -/
def kerEquiv : Q'.asIdeal.inertia r.ker ≃ rI.ker where
  toFun τ := ⟨⟨τ.1.1, fun x => τ.2 x⟩, by
    rw [MonoidHom.mem_ker]
    exact Subtype.ext ((hrI _).trans (MonoidHom.mem_ker.1 τ.1.2))⟩
  invFun σ := ⟨⟨σ.1.1, MonoidHom.mem_ker.2
    ((hrI σ.1).symm.trans (congrArg Subtype.val (MonoidHom.mem_ker.1 σ.2)))⟩, fun x => σ.1.2 x⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Tow

end RamanujanPetersson.EtH2W.Tw

end

end

-- ===== S4.Def_RP_EtH2W_TwL =====
section

/-!
# S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`

For `L1 ≤ L2` finite Galois levels of `Ω / K` and a prime `Q` of `integralClosure A Ω` over a point with residue
field `k = k̄`:

* `res12 h12 : Gal(L2/K) →* Gal(L1/K)` (restriction), `res12_coe`, `res12_rst` (`res12 (rst L2 σ) = rst L1 σ`);
* `resI h12 Q : I(Q_L2) →* I(Q_L1)` on inertia groups;
* `tower12`: `AbsWild.locData L1`, `AbsWild.locData L2` form a `Swan.LocData.Tower` along `L1 ⊆ L2` and `resI`
  (`Tw.resTower`; onto by `AbsWild.exists_rst_inertia`);
* **`map_upper12`** (Herbrand): `resI (I(Q_L2)^v) = I(Q_L1)^v` for every `v : ℚ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W.Tw

section Lev

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

/-- Restriction `Gal(L2/K) → Gal(L1/K)` for `L1 ≤ L2`. -/
def res12 : (L2 ≃ₐ[K] L2) →* (L1 ≃ₐ[K] L1) :=
  letI : Algebra L1 L2 := (IntermediateField.inclusion h12).toRingHom.toAlgebra
  haveI : IsScalarTower K L1 L2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  AlgEquiv.restrictNormalHom L1

theorem res12_coe (g : L2 ≃ₐ[K] L2) (x : L1) :
    ((res12 h12 g x : L1) : Ω) = ((g (IntermediateField.inclusion h12 x) : L2) : Ω) := by
  letI : Algebra L1 L2 := (IntermediateField.inclusion h12).toRingHom.toAlgebra
  haveI : IsScalarTower K L1 L2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact congrArg (fun y : L2 => (y : Ω)) (AlgEquiv.restrictNormal_commutes g L1 x)

end Lev

end RamanujanPetersson.EtH2W.Tw

end

end

-- ===== S4.Def_RP_EtH2W_ASR =====
section

/-!
# S4-EtH2-W (f), phase 2, `ASR`: Artin-Schreier roots and the absolute wild inertia

For `y ∈ Ω` with `y^q - y = g ∈ K` and `v_P(g) = -N` (`1 ≤ N`, `gcd(N, q) = 1`):

* `asFld`: `K⟮y⟯` is a finite Galois subextension of `Ω` (every `σ` moves `y` by a constant of `F_q`);
* `as_card_inertia`: above `P` it is totally ramified of degree `q` (`K`-model copy of `Swan.as_inertia_val`);
* **`exists_pw0_shift`** / **`exists_pw_shift`**: for every `c ∈ F_q` some `σ` in the absolute wild inertia
  (`AbsWild.Pw0` / `AbsWild.Pw`) maps `y` to `y + c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W

section Shift

variable {K L : Type} [Field K] [Field L] [Algebra K L] (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

/-- Every `K`-automorphism moves an Artin-Schreier root by a constant of `F_q`. -/
theorem as_exists_shift {y : L} {g : K} (hy : y ^ Fintype.card Fq - y = algebraMap K L g) (σ : L ≃ₐ[K] L) :
    ∃ c : Fq, σ y = y + algebraMap K L (ιq c) := by
  let _ : Algebra Fq L := ((algebraMap K L).comp ιq).toAlgebra
  have h1 : σ y ^ Fintype.card Fq - σ y = y ^ Fintype.card Fq - y := by
    rw [← map_pow, ← map_sub, hy, AlgEquiv.commutes]
  have hF : ∀ x : L, FiniteField.frobeniusAlgHom Fq L x = x ^ Fintype.card Fq := fun _ => rfl
  have hz : (σ y - y) ^ Fintype.card Fq = σ y - y := by
    rw [← hF, map_sub, hF, hF]
    linear_combination h1
  obtain ⟨c, hc⟩ := ArtinSchreier.exists_algebraMap_eq_of_pow_card Fq hz
  have hc' : algebraMap K L (ιq c) = σ y - y := hc
  exact ⟨c, by rw [hc']; ring⟩

/-- `σ ↦ c(σ)` is injective when `y` generates. -/
theorem as_shift_injective {y : L}
    (hgen : ∀ σ : L ≃ₐ[K] L, σ y = y → σ = 1) (d : (L ≃ₐ[K] L) → Fq)
    (hd : ∀ σ, σ y = y + algebraMap K L (ιq (d σ))) : Function.Injective d := by
  intro σ τ h
  have h1 : σ y = τ y := by rw [hd σ, hd τ, h]
  have h2 : (τ⁻¹ * σ) y = y := by
    rw [AlgEquiv.mul_apply, h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  exact (inv_mul_eq_one.1 (hgen _ h2)).symm

end Shift

section Gen

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

include ιq in
theorem as_normal {y : Ω} {g : K} (hy : y ^ Fintype.card Fq - y = algebraMap K Ω g) :
    Normal K (IntermediateField.adjoin K {y}) := by
  rw [IntermediateField.normal_iff_forall_map_le']
  intro σ
  rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
  obtain ⟨c, hc⟩ := as_exists_shift Fq ιq hy σ
  show σ y ∈ _
  rw [hc]
  exact add_mem (IntermediateField.mem_adjoin_simple_self K y) (IntermediateField.algebraMap_mem _ _)

include ιq in
/-- **`K⟮y⟯` as a finite Galois subextension** of `Ω`. -/
def asFld {y : Ω} {g : K} (hy : y ^ Fintype.card Fq - y = algebraMap K Ω g) :
    FiniteGaloisIntermediateField K Ω where
  toIntermediateField := IntermediateField.adjoin K {y}
  finiteDimensional := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  isGalois := by
    have := as_normal Fq ιq hy
    exact isGalois_iff.2 ⟨Algebra.isSeparable_tower_bot_of_isSeparable K _ Ω, this⟩

theorem mem_asFld {y : Ω} {g : K} (hy : y ^ Fintype.card Fq - y = algebraMap K Ω g) :
    y ∈ (asFld Fq ιq hy).toIntermediateField :=
  IntermediateField.mem_adjoin_simple_self K y

/-- `y` generates `asFld`. -/
theorem asFld_gen {y : Ω} {g : K} (hy : y ^ Fintype.card Fq - y = algebraMap K Ω g)
    (σ : asFld Fq ιq hy ≃ₐ[K] asFld Fq ιq hy) (hσ : σ ⟨y, mem_asFld Fq ιq hy⟩ = ⟨y, mem_asFld Fq ιq hy⟩) :
    σ = 1 := by
  have h := IntermediateField.algHom_ext_of_eq_adjoin K (S := (asFld Fq ιq hy).toIntermediateField)
    (s := {y}) rfl (φ₁ := ((asFld Fq ιq hy).toIntermediateField.val).comp σ.toAlgHom)
    (φ₂ := (asFld Fq ιq hy).toIntermediateField.val) (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact congrArg Subtype.val hσ)
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  rw [AlgEquiv.one_apply]
  exact DFunLike.congr_fun h x

end Gen

section Count

end Count

section Cnj

open EtCompact.GenFrac

end Cnj

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_ASU =====
section

/-!
# S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)

For `L ⊆ Ω` generated over `K` by a root `y` of `y^q - y = g` with `v_P(g) = -N`, `1 ≤ N`, `(N, q) = 1`
(K-model copy of `Swan.infRamFn_constI_as`):

* `as_card_inertia_val`: `|I(Q_L)| = |Gal(L/K)| = q` and `v_{Q_L}(y) = -N`;
* `adicAdd_const`: nonzero constants `ιq c` have valuation `0`;
* **`as_constI`**: every `σ ≠ 1` in `I(Q_L)` has `i(σ) = N + 1` (`Swan.ramFn_i_of_as` with the uniformizer
  `t^m y^b`, `q m = 1 + N b`);
* `as_upper_top`, `as_upper_bot`: `I(Q_L)^v = ⊤` for `v ≤ N` and `= ⊥` for `v > N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.EtH2W

/-- Bezout for `(N, q) = 1` with natural coefficients (copy of `Swan.exists_bezout`). -/
theorem exists_bezout' {N q : ℕ} (hcop : Nat.Coprime N q) (hq : 1 < q) :
    ∃ b m : ℕ, q * m = 1 + N * b := by
  obtain ⟨t, ht⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hq
  have hd := Nat.div_add_mod (N * t) q
  rw [ht.2] at hd
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  generalize N * t / (r + 1) = k at hd
  refine ⟨r * t, r * k + 1, ?_⟩
  have h2 : N * (r * t) = r * (N * t) := by ring
  rw [h2, ← hd]; ring

section ASU

end ASU

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_ASV =====
section

/-!
# S4-EtH2-W (f), `ASV`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart

`A = k[X]` is both the `A¹` ring (`T`) and the `∞`-chart ring (`X = 1/T`); `Φ∞ = phiP1 (chartA1 k) ∞`.

* `yInf f := Φ∞⁻¹ (yGen f)`; **`conj_yInf`**: `conj π` moves it by `-asVal (θ∞ π) f ∈ F_q`;
* `gInf f := rev f / X^N` and **`yInf_root`**: `y^q - y = g∞` (`g∞` is `f(1/X)`);
* `PInf k` (`t∞` as a height-one prime, `= (X)`) and **`adicAdd_gInf`**: `v_∞(g∞) = -deg f`;
* **`exists_pwT_asVal`**: for every `c ∈ F_q` some `π` in the absolute wild inertia `PwT Q` has
  `asVal (θ∞ π) f = c` (`p ∤ deg f`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial IsDedekindDomain

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenFrac
  RamanujanPetersson.ArtinSchreier RamanujanPetersson.EtLpsi

section Chart

variable (k : Type) [Field k] [IsAlgClosed k]

/-- `Φ∞ : Ω(∞-chart) ≃+* Ω(η̄ of A¹)`. -/
abbrev phiInf : (GenPt.genS k[X]).Ω ≃+* SeparableClosure (GenBr.genField k[X]) :=
  GenFld.phiP1 (chartA1 k) (P1.infPt k)

/-- `ι∞ : k[X] (∞-chart) → κ(η_{A¹})`, `X ↦ 1/T`. -/
abbrev iotaInf : k[X] →+* GenBr.genField k[X] := GenFld.iotaP1 (chartA1 k) (P1.infPt k)

theorem iotaInf_X_mul : iotaInf k X * Plumb.toGen k[X] X = 1 := EtPi1Geo.iotaP1_inf_X k

theorem iotaInf_C (c : k) : iotaInf k (C c) = Plumb.toGen k[X] (C c) := EtPi1Geo.iotaP1_inf_C k c

theorem iotaInf_ne_zero : iotaInf k X ≠ 0 := fun h => by
  have := iotaInf_X_mul k
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- **`ι∞(rev f) = f(T) · ι∞(X)^N`** (`T = 1/ι∞(X)`). -/
theorem iotaInf_reverse (f : k[X]) :
    iotaInf k f.reverse = Plumb.toGen k[X] f * iotaInf k X ^ f.natDegree := by
  have hu : iotaInf k X * Plumb.toGen k[X] X = 1 := iotaInf_X_mul k
  letI : Invertible (Plumb.toGen k[X] X) := ⟨iotaInf k X, hu, by rw [mul_comm]; exact hu⟩
  have hC : (iotaInf k).comp C = (Plumb.toGen k[X]).comp C := RingHom.ext (iotaInf_C k)
  have h1 : iotaInf k f.reverse = f.reverse.eval₂ ((Plumb.toGen k[X]).comp C) (iotaInf k X) := by
    conv_lhs => rw [← Polynomial.eval₂_C_X (p := f.reverse)]
    rw [Polynomial.hom_eval₂, hC]
  have h2 : Plumb.toGen k[X] f = f.eval₂ ((Plumb.toGen k[X]).comp C) (Plumb.toGen k[X] X) := by
    conv_lhs => rw [← Polynomial.eval₂_C_X (p := f)]
    rw [Polynomial.hom_eval₂]
  have h3 := Polynomial.eval₂_reverse_mul_pow ((Plumb.toGen k[X]).comp C) (Plumb.toGen k[X] X) f
  rw [h1, h2, ← h3, show (⅟(Plumb.toGen k[X] X) : GenBr.genField k[X]) = iotaInf k X from rfl, mul_assoc,
    ← mul_pow, mul_comm (Plumb.toGen k[X] X), hu, one_pow, mul_one]

theorem phiInf_alg (a : k[X]) :
    phiInf k (algebraMap k[X] (GenPt.genS k[X]).Ω a) =
      algebraMap (GenBr.genField k[X]) (SeparableClosure (GenBr.genField k[X])) (iotaInf k a) :=
  (GenFld.iotaP1_spec (chartA1 k) (P1.infPt k) a).symm

/-- `g∞ := rev f / X^N ∈ κ0` (`∞`-chart): the function `f(T)`, `T = 1/X`. -/
def gInf (f : k[X]) : κ0 k[X] :=
  algebraMap k[X] (κ0 k[X]) f.reverse / algebraMap k[X] (κ0 k[X]) X ^ f.natDegree

end Chart

section AS

variable (Fq : Type) [Field Fq] [Fintype Fq] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]

/-- `ι_q : F_q → κ0` (`∞`-chart). -/
abbrev ιInf : Fq →+* κ0 k[X] := (algebraMap k[X] (κ0 k[X])).comp (algebraMap Fq k[X])

/-- `y∞ := Φ∞⁻¹ (yGen f)`: the Artin-Schreier root of `L_ψ(f)` on the `∞`-chart. -/
def yInf (f : k[X]) : (GenPt.genS k[X]).Ω :=
  (phiInf k).symm (GenBr.genEmb k[X] (FractionRing k[X]) (-asRootU Fq k[X] (FractionRing k[X]) f))

theorem gal_yGen (f : k[X]) (σ : Gal (GenBr.genPt k[X])) :
    σ (GenBr.genEmb k[X] (FractionRing k[X]) (-asRootU Fq k[X] (FractionRing k[X]) f)) =
      GenBr.genEmb k[X] (FractionRing k[X]) (-asRootU Fq k[X] (FractionRing k[X]) f) - GenBr.genEmb k[X] (FractionRing k[X]) (cU Fq k[X] (FractionRing k[X])
        (asVal Fq k[X] (FractionRing k[X]) f (GenBr.genToPi1 k[X] (FractionRing k[X]) σ))) := by
  rw [← GenBr.genEmb_genToPi1, map_neg (GenBr.genToPi1 k[X] (FractionRing k[X]) σ), smul_asRootU]
  simp only [neg_add, map_add, map_neg, sub_eq_add_neg]

theorem coprime_card (N : ℕ) (hpN : ¬ ringChar Fq ∣ N) : Nat.Coprime N (Fintype.card Fq) := by
  obtain ⟨n, hp, hq⟩ := FiniteField.card Fq (ringChar Fq)
  rw [hq]
  exact Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN).symm

end AS

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Lps =====
section

/-!
# S4-EtH2-W (f1), `Lps`: `L_ψ(f)` is totally wild at `∞`

* `galRep_of_aut`: element form of a stalk-automorphism equivariance `a ≫ e = e ≫ (r •)` (generic);
* `NoFix G x S`: no nonzero vector of `G_x̄` is fixed by all of `S ⊆ Gal(x)`;
* `noFix_Lpsi_gen`: `NoFix L_ψ(f) η̄ S` if `lpsiChar f (genToPi1 σ) - 1` is a unit for some `σ ∈ S`;
* **`wInf_Lpsi`**: `WInf k (L_ψ(f))` for `1 ≤ deg f`, `p ∤ deg f` and `ψ(a) - 1` a unit for some `a`;
* **`hc2_eq_zero_Lpsi`**: `H²_c(A¹_k, L_ψ(f)) = 0` under the same hypotheses.

Kernel note: the steps are arranged so that `etaA A` vs `geomPtAt (genPt A)`, `Lpsi` vs `pull ..`, and `A1 k` vs
`Spec k[X]` are only compared at regular heads (`NoFix`, `Lpsi`) or once (`bridgeStalk`'s type); comparing them under
`Functor.obj` / `NatTrans.app` makes the kernel time out.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.ArtinSchreier
  RamanujanPetersson.EtLpsi

/-- No nonzero vector of `F_x̄` is fixed by every element of `S ⊆ Gal(x)`. -/
def NoFix {Λ : Type} [CommRing Λ] {X : Scheme.{0}} (F : EtSh Λ X) (x : X) (S : Set (Gal x)) : Prop :=
  ∀ v : stalk Λ F x, (∀ σ ∈ S, galRep Λ F x σ v = v) → v = 0

variable (Fq : Type) [Field Fq] [Fintype Fq] {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)

section Gen

variable (A : Type) [CommRing A] [IsDomain A] [Algebra Fq A]
  (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra Fq K] [IsScalarTower Fq A K]

omit [IsDomain A] in
theorem lpsi_eq_pull_gen (f : A) :
    Lpsi Fq Λ ψ (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f) =
      (pull (cls Fq (Spec (CommRingCat.of A)) (ιA Fq A) (γA A f)) Λ).obj (Lu Fq Λ ψ) := rfl

end Gen

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Tns =====
section

/-!
# S4-EtH2-W (f2), `Tns`: `F ⊗ L_ψ(f)` is totally wild at `∞` for `F` tame at `∞`

* `noFix_tens` (generic): if `σ ∈ S` acts on `L_x̄ ≅ Λ` by a scalar `χ σ` with `χ σ - 1` a unit and trivially on
  `F_x̄`, then no nonzero vector of `(F ⊗ L)_x̄` is fixed by `S` (through `EtLpsi.tensStalk`);
* `bridgeA1`, `bridgeA1_aut`: the bridge `L_ψ(f)_η̄ ≅ Λ` stated on `A¹_k` itself (from the generic `stalkL`, so no
  `A1 k` / `Spec k[X]` conversion happens under a functor);
* **`wInf_tens_Lpsi_of_tame`**: `WInf k (F ⊗ L_ψ(f))` for `WTame k F`, `1 ≤ deg f`, `p ∤ deg f`;
* `galRep_constSh`, **`wTame_const`**: constant sheaves `M_{A¹}` are tame at `∞`;
* **`hc2_eq_zero_const_tens_Lpsi`**: `H²_c(A¹_k, M_{A¹} ⊗ L_ψ(c t + d)) = 0` for `c ≠ 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.ArtinSchreier
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.K0

variable (Fq : Type) [Field Fq] [Fintype Fq] {Λ : Type} [CommRing Λ] (ψ : AddChar Fq Λ)
  (k : Type) [Field k] [IsAlgClosed k] [Algebra Fq k]

omit [IsAlgClosed k] in
theorem lpsi_eq_pullA1 (f : k[X]) :
    Lpsi Fq Λ ψ (A1 k) (ιA Fq k[X]) (γA k[X] f) =
      (pull (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f)) Λ).obj (Lu Fq Λ ψ) := rfl

omit [Fintype Fq] [IsAlgClosed k] in
/-- The lift of the generic geometric point of `A¹_k` to the AS cover, along `cls f` (root `yGen f`). -/
def lA1 (f : k[X]) : Spec (CommRingCat.of (geomPtAt (X := A1 k) (GenBr.genPt k[X])).Ω) ⟶ SY (asCover Fq) :=
  liftAt Fq ((geomPtAt (X := A1 k) (GenBr.genPt k[X])).pt ≫ cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f))
    (yGen Fq k[X] (FractionRing k[X]) f)

omit [IsAlgClosed k] in
theorem lA1_map (f : k[X]) : lA1 Fq k f ≫ pr (asCover Fq) =
    ((geomPtAt (X := A1 k) (GenBr.genPt k[X])).map (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f))).pt :=
  liftAt_map Fq (geomPtAt (X := A1 k) (GenBr.genPt k[X])) _ (yGen_root Fq k[X] (FractionRing k[X]) f)

omit [IsAlgClosed k] in
/-- **The bridge on `A¹_k`**: `L_ψ(f)_η̄ ≅ Λ` (EtLpsi `stalkL` at the lift `lA1`). -/
def bridgeA1 (f : k[X]) : ((geomPtAt (X := A1 k) (GenBr.genPt k[X])).stalkF Λ).obj
    ((pull (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f)) Λ).obj (Lu Fq Λ ψ)) ≅ ModuleCat.of Λ Λ :=
  stalkL Fq Λ ψ (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f)) (geomPtAt (X := A1 k) (GenBr.genPt k[X])) (lA1 Fq k f)
    (lA1_map Fq k f)

omit [IsAlgClosed k] in
theorem actOfL_A1 (f : k[X]) (σ : Gal (X := A1 k) (GenBr.genPt k[X])) :
    actOfL ((geomPtAt (X := A1 k) (GenBr.genPt k[X])).map (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f)))
      (lA1 Fq k f) (lA1_map Fq k f) (galSpec _ σ)
      (map_aut _ (geomPtAt (X := A1 k) (GenBr.genPt k[X])) (galSpec_comp _ σ)) =
      Multiplicative.ofAdd (-asVal Fq k[X] (FractionRing k[X]) f (GenBr.genToPi1 k[X] (FractionRing k[X]) σ)) :=
  actOfL_gen Fq k[X] (FractionRing k[X]) f σ

omit [IsAlgClosed k] in
/-- `σ` acts on `L_ψ(f)_η̄ ≅ Λ` (on `A¹_k`) by `lpsiChar f (genToPi1 σ)`. -/
theorem bridgeA1_aut (f : k[X]) (σ : Gal (X := A1 k) (GenBr.genPt k[X])) :
    ((geomPtAt (X := A1 k) (GenBr.genPt k[X])).stalkAut Λ (galSpec _ σ) (galSpec_comp _ σ)).app
        ((pull (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f)) Λ).obj (Lu Fq Λ ψ)) ≫ (bridgeA1 Fq ψ k f).hom =
      (bridgeA1 Fq ψ k f).hom ≫
        smulHom Λ (lpsiChar Fq k[X] (FractionRing k[X]) ψ f (GenBr.genToPi1 k[X] (FractionRing k[X]) σ)) := by
  refine (stalkL_stalkAut_hom Fq Λ ψ (geomPtAt (X := A1 k) (GenBr.genPt k[X]))
    (cls Fq (A1 k) (ιA Fq k[X]) (γA k[X] f)) (lA1 Fq k f) (lA1_map Fq k f) (galSpec_comp _ σ)).trans ?_
  refine (congrArg (fun c => (bridgeA1 Fq ψ k f).hom ≫ smulHom Λ (ψ (-deckVal Fq c)))
    (actOfL_A1 Fq k f σ)).trans ?_
  show (bridgeA1 Fq ψ k f).hom ≫
      smulHom Λ (ψ (-(-asVal Fq k[X] (FractionRing k[X]) f (GenBr.genToPi1 k[X] (FractionRing k[X]) σ)))) = _
  rw [neg_neg, lpsiChar_apply]

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AuxSheaf_K6c =====
section

/-!
# S4-AuxSheaf, part 2: K6 for general `F`, from the fibrewise count (K4C)

On `A^2_K = Spec K[z₀, z₁]` (`K` algebraically closed, algebraic over `F_q`), with `pr : A^1_T × A^2 ⟶ A^2` and
`G_q := R^q pr_! (pr_T^* F ⊗ L_ψ(T^N + z₀·T + z₁·T^e))` (`e < N`, `p ∤ N`; Katz's `G` is `e = 2`, or `e = 3` in
characteristic 2) for a lisse `F` on `A^1_K` with free closed stalks and all `∞`-breaks `< N` (`UpperTriv K F N`):
* **`auxR_zero`**, **`auxR_two`**, **`auxR_add_three`**: `G_0 = 0`, `G_2 = 0` (S4-EtH2-W f3 on every fibre
  `F ⊗ L_ψ(f_ab)`), `G_q = 0` for `q ≥ 3`;
* **`auxR_stalk_basis`**: given the fibrewise count `K4C` (`H^1_c(A^1_K, F ⊗ L_ψ(f_ab))` free of rank `r` at every
  `(a, b) ∈ K^2`), the stalk of `G_1` at every `K`-rational point is free of rank `r`;
* **`auxR_isLisse`**: `G_1` is lisse (S4-EtFinite LISSE-SURF, line hypothesis S4-EtOrth FOV-LINE (b) `fovLine_K6`);
* **`k6_of_count`**: the K6 bundle.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.AuxSheaf

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D
  RamanujanPetersson.EtH2W

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)

/-- **Katz's auxiliary sheaves** `G_q = R^q pr_! (pr_T^* F ⊗ L_ψ(T^N + z₀·T + z₁·T^e))` on `A^2_K`. -/
abbrev auxR (F : EtSh Λ (A1 K)) (N e q : ℕ) : EtSh Λ (AnP K 2) :=
  (((A1.cpt K).baseChange (AnP.toSpecK K 2)).Rshriek Λ q).obj
    (famSh Fq K Λ ψ (AnP.toSpecK K 2) (g2Fn K N e) F)

/-- **The fibrewise count (K4C)**: `H^1_c(A^1_K, F ⊗ L_ψ(T^N + a·T + b·T^e))` is free of rank `r` for all `a, b ∈ K`. -/
def K4C (F : EtSh Λ (A1 K)) (N e r : ℕ) : Prop :=
  ∀ a b : K, Nonempty (Module.Basis (Fin r) Λ ((A1.cpt K).Hc Λ Set.univ
    (F ⊗ Lpsi Fq Λ ψ (A1 K) (ιA Fq K[X]) (γA K[X] (X ^ N + C a * X + C b * X ^ e))) 1))

variable (hΛ' : ((l ^ m : ℕ) : Λ) = 0)

include p hl hΛ' in
/-- `G_0 = 0` for lisse `F`. -/
theorem auxR_zero (F : EtSh Λ (A1 K)) (hFl : IsLisse Λ F) (N e : ℕ) : IsZero (auxR Fq K Λ ψ F N e 0) :=
  isZero_rshriek_zero_fam Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') (AnP.toSpecK K 2) _ F hFl

include p hl hΛ' in
/-- `G_q = 0` for `q ≥ 3`. -/
theorem auxR_add_three (F : EtSh Λ (A1 K)) (N e q : ℕ) (hq : 3 ≤ q) : IsZero (auxR Fq K Λ ψ F N e q) := by
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
  exact isZero_rshriek_fam_add_three Fq K Λ ψ p l hl m (smul_eq_zero_of_cast hΛ') (AnP.toSpecK K 2) _ F q'

end RamanujanPetersson.AuxSheaf

end

end


