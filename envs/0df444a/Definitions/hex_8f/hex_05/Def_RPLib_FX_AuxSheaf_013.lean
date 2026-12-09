-- Prove2me | Definitions.hex_8f.hex_05.Def_RPLib_FX_AuxSheaf_013
-- name    : RPLib_FX_AuxSheaf_013
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T16:56:06.091246+00:00
-- url     : https://prove2.me/theorems/8f0555c7-7fbc-584f-80e8-4d3961160221
-- title:
--   Katz's auxiliary sheaf on the affine plane (étale cohomology), library file 013
-- statement:
--   File 013 of the library for Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
--   * `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
--   * `S4.Def_RP_EtArtinVan_Lisse1`: S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover
--   * `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
--   * `S4.Def_RP_EtH2W_Red`: S4-EtH2-W (d): `R¹j_* N = 0` is a condition at the boundary points, checked on a chart
--   * `S4.Def_RP_EtArtinVan_Desc5`: S4-EtArtinVan, part `Desc5`: the class group of `integralClosure k[X] L` is `l`-divisible
--   * `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
--   * `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
--   * `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
--   * `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
--   * `S4.Def_RP_AuxSheaf_CntR`: S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`
--   * `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
--   * `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
--   * `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
--   * `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
--
--   **Formalization note.** One file of a library, built on Mathlib, for Katz's auxiliary sheaf on the affine plane: for an algebraically closed field $K$ algebraic over $\mathbb{F}_q$, a finite local coefficient ring $\Lambda$, an additive character $\psi$ and a lisse sheaf $F$ of rank $r$ on $\mathbb{A}^1_K$, the sheaves $G_q = R^q \mathrm{pr}_! (\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e) \otimes \mathrm{pr}_T^* F)$ on $\mathbb{A}^2_K$ (`auxR`): the count $H^1_c(\mathbb{A}^1_K, F \otimes \mathcal{L}_\psi(T^N + aT + bT^e))$ free of rank $r(N-1)$, lisseness of $G_1$ with $G_0 = G_2 = 0$ and $G_q = 0$ for $q \ge 3$, the Weil structure of $G_q$ and its level system. It also re-hosts the parts it needs of the libraries for Artin vanishing and $H^2$ of affine curves (Kummer theory, Picard descent), $H^2_c$ and wild ramification, absolute wild inertia and Swan conductors. It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier, lisse-criteria and Artin-Schreier family libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_Lisse2D_*` and the series they import). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. Katz, Sommes exponentielles, Astérisque 79 (1980), and Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 1-2 (breaks, Swan conductors, the Grothendieck-Ogg-Shafarevich formula); P. Deligne, SGA 4 1/2, Sommes trigonométriques (Artin-Schreier sheaves L_psi(f)); SGA 4, Exposés IX, X (Artin vanishing, cohomological dimension of curves) and SGA 5, Exposé X; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_b1.hex_9e.Def_RPLib_FX_AuxSheaf_012

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 013

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_AbsWild_Tow`: S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)
* `S4.Def_RP_AbsWild_Onto`: S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)
* `S4.Def_RP_EtArtinVan_Lisse1`: S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover
* `S4.Def_RP_EtArtinVan_Desc4`: S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`
* `S4.Def_RP_EtH2W_Red`: S4-EtH2-W (d): `R¹j_* N = 0` is a condition at the boundary points, checked on a chart
* `S4.Def_RP_EtArtinVan_Desc5`: S4-EtArtinVan, part `Desc5`: the class group of `integralClosure k[X] L` is `l`-divisible
* `S4.Def_RP_EtH2W_Bdry`: S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart
* `S4.Def_RP_EtH2W_Loc`: S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts
* `S4.Def_RP_EtH2W_Wild`: S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open
* `S4.Def_RP_AbsWild_Cnj`: S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`
* `S4.Def_RP_AuxSheaf_CntR`: S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`
* `S4.Def_RP_AuxSheaf_CntX`: S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`
* `S4.Def_RP_EtH2W_WInf`: S4-EtH2-W (f), phase 1, `WInf`: the hypothesis W∞ for sheaves on `A¹`
* `S4.Def_RP_EtH2W_TwL`: S4-EtH2-W, phase 3 (TwL): Herbrand's theorem between two finite levels of `Ω / K`
* `S4.Def_RP_EtH2W_ASU`: S4-EtH2-W, phase 3 (ASU): the ramification filtration of an Artin-Schreier level (K-model)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_AbsWild_PEl =====
section

/-!
# S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`

* `mem_lower_one_of_pow_eq_one` (generic `Swan.LocData G L` with `CharP L p`): if `σ ^ (p ^ a) = 1` then
  `σ ∈ G_1`. Proof: `σ ϖ = u ϖ` with `v u ≥ 0`; `σ` acts trivially on integral elements mod `𝔭` (`res`), so
  `v(σ^n ϖ - u^n ϖ) ≥ 2`; at `n = p^a` this gives `v((1 - u)^(p^a)) ≥ 1`, so `v(1 - u) ≥ 1` and
  `v(σ ϖ - ϖ) ≥ 2`.
* `mem_W_of_pow`: `σ ∈ inertia Q_L`, `σ ^ (p ^ a) = 1` ⇒ `σ ∈ W L Q`;
  `exists_pow_eq_one_of_mem_W`: every `τ ∈ W L Q` has `τ ^ (p ^ b) = 1` (`|W L Q|` is a power of `p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section GenPEl

end GenPEl

section Spec

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω) {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Elements of `W L Q` are `p`-elements.** -/
theorem exists_pow_eq_one_of_mem_W {τ : L ≃ₐ[K] L} (hτ : τ ∈ W k h0 hk L) : ∃ b : ℕ, τ ^ (p ^ b) = 1 := by
  obtain ⟨b, hb⟩ := card_W_eq_pow k h0 hk L (p := p)
  refine ⟨b, ?_⟩
  have h1 : (⟨τ, hτ⟩ : W k h0 hk L) ^ Nat.card (W k h0 hk L) = 1 := pow_card_eq_one'
  rw [hb] at h1
  simpa using congrArg Subtype.val h1

end Spec

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Rst =====
section

/-!
# S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels

* `rst L : Gal(Ω/K) →* Gal(L/K)` (`restrictNormalHom`), `iota_rst_smul`: `iota (rst σ • s) = σ • iota s`;
* `inclS h : S_L1 → S_L2` for `L1 ≤ L2`, `rst_eq_of_le`: `rst L1 σ` only depends on `rst L2 σ`;
* `rst_mem_inertia_iff`: `rst L σ` is in the inertia group of `Q_L` iff `σ • y - y ∈ Q` for `y ∈ S_L`;
  `rst_mem_inertia_of_le`, and (`W` = `p`-elements of inertia, `PEl`) `rst_mem_W_of_le`: if `rst L2 σ ∈ W L2`
  then `rst L1 σ ∈ W L1`;
* `mem_inertia_of_forall`: the elementwise form of `mem_inertia_of_smul_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Rst

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]

variable (Q : Ideal (integralClosure A Ω))

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

variable {p : ℕ} [Fact p.Prime] [CharP K p]

include p in
/-- **Restriction maps `W L2` into `W L1`** (`p`-elements of inertia go to `p`-elements of inertia). -/
theorem rst_mem_W_of_le {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) {σ : Ω ≃ₐ[K] Ω}
    (hσ : rst L2 σ ∈ W k h0 hk L2) : rst L1 σ ∈ W k h0 hk L1 := by
  obtain ⟨b, hb⟩ := exists_pow_eq_one_of_mem_W k h0 hk L2 (p := p) hσ
  refine mem_W_of_pow k h0 hk L1 (p := p) (rst_mem_inertia_of_le Q h (W_le_inertia k h0 hk L2 hσ)) (a := b) ?_
  rw [← map_pow] at hb ⊢
  rw [← map_one (rst L2)] at hb
  rw [rst_eq_of_le h hb, map_one]

end Rst

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Tow =====
section

/-!
# S4-AbsWild, part 6 (Tow): `W L2` maps onto `W L1` for `L1 ≤ L2` (read through `Gal(Ω/K)`)

Here `Ω / K` is Galois (later `Ω = SeparableClosure K`).

* `fixH h12 ⊆ Gal(L2/K)`: the elements fixing `L1`; `mem_L1_of_fixH`: its fixed points in `L2` lie in `L1`
  (infinite Galois theory of `Ω / K`, `InfiniteGalois.fixedField_fixingSubgroup`);
* `exists_fixH_stab`: `fixH` acts transitively on the primes of `S_L2` over `Q_L1`
  (`Algebra.IsInvariant.exists_smul_of_under_eq` over the fixed subalgebra), in elementwise form;
* `exists_rst_inertia`: every `τ` in the inertia group of `Q_L1` is `rst L1 σ` with `rst L2 σ` in the inertia
  group of `Q_L2` (decomposition group = inertia group, `mem_inertia_of_forall`);
* **`exists_rst_W`**: every `τ ∈ W L1` is `rst L1 σ` with `rst L2 σ ∈ W L2` (the `p`-part of a lift, `PEl`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain
open scoped Pointwise

namespace RamanujanPetersson.AbsWild

section Tow

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

variable {Q : Ideal (integralClosure A Ω)} [Q.IsPrime]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

variable {p : ℕ} [Fact p.Prime] [CharP K p]

include h12 p in
/-- **`W L2` maps onto `W L1`**, read through `Gal(Ω/K)`. -/
theorem exists_rst_W {τ : L1 ≃ₐ[K] L1} (hτ : τ ∈ W k h0 hk L1) :
    ∃ σ : Ω ≃ₐ[K] Ω, rst L2 σ ∈ W k h0 hk L2 ∧ rst L1 σ = τ := by
  have hp : p.Prime := Fact.out
  obtain ⟨σ0, hI, hσ0⟩ := exists_rst_inertia h12 k h0 hk (W_le_inertia k h0 hk L1 hτ)
  obtain ⟨c, hc⟩ := exists_pow_eq_one_of_mem_W k h0 hk L1 (p := p) hτ
  have hgN : rst L2 σ0 ^ Nat.card (L2 ≃ₐ[K] L2) = 1 := pow_card_eq_one'
  have hτN : τ ^ Nat.card (L2 ≃ₐ[K] L2) = 1 := by
    rw [← hσ0, ← map_pow, ← map_one (rst L1)]
    exact rst_eq_of_le h12 (by rw [map_pow, map_one]; exact hgN)
  obtain ⟨a, m, hpm, hNam⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.card_pos (α := L2 ≃ₐ[K] L2)).ne' p hp.ne_one
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hoτ : orderOf τ ∣ p ^ a := by
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hc)
    have h1 : orderOf τ ∣ p ^ a * m := by rw [← hNam]; exact orderOf_dvd_of_pow_eq_one hτN
    rw [hj] at h1 ⊢
    exact (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)).dvd_of_dvd_mul_right h1
  obtain ⟨e, he1, he0⟩ := Nat.chineseRemainder hcop 1 0
  refine ⟨σ0 ^ e, ?_, ?_⟩
  · rw [map_pow]
    refine mem_W_of_pow k h0 hk L2 (p := p) (pow_mem hI e) (a := a) ?_
    obtain ⟨t, ht⟩ := Nat.modEq_zero_iff_dvd.1 he0
    rw [← pow_mul, ht, show m * t * p ^ a = p ^ a * m * t by ring, ← hNam, pow_mul, hgN, one_pow]
  · rw [map_pow, hσ0]
    have := (pow_eq_pow_iff_modEq (x := τ) (n := e) (m := 1)).2 (Nat.ModEq.of_dvd hoτ he1)
    rwa [pow_one] at this

end Tow

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AbsWild_Onto =====
section

/-!
# S4-AbsWild, parts 8 and 9 (Onto, Pro): `Pw0` maps onto every `W L`, and `Pw0` is pro-(prime to `l`)

* `exists_pw0_rst`: every `τ ∈ W L` is `rst L σ` for some `σ ∈ Pw0` (finite-intersection property in the
  compact group `Gal(Ω/K)`; the closed sets `{σ | rst L' σ ∈ W L' ∧ rst L σ = τ}` are nonempty by
  `exists_rst_W` and decrease along `⊔` by `rst_mem_W_of_le`);
* `proUnit_pw0`: for `N` open normal, `N = ker (rst L)` for a finite Galois `L` (infinite Galois theory), so
  `(Pw0 : Pw0 ∩ N) = |rst L (Pw0)|` divides `|W L|`, which is prime to `l`; with `l ^ m = 0` in `Λ` it is a unit.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open IsDedekindDomain

namespace RamanujanPetersson.AbsWild

section Onto

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

variable (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  {p : ℕ} [Fact p.Prime] [CharP K p]

include p in
/-- **`Pw0` maps onto every finite-level wild inertia group `W L`.** -/
theorem exists_pw0_rst (L : FiniteGaloisIntermediateField K Ω) {τ : L ≃ₐ[K] L} (hτ : τ ∈ W k h0 hk L) :
    ∃ σ ∈ Pw0 K k h0 hk, rst L σ = τ := by
  let C : FiniteGaloisIntermediateField K Ω → Set (Ω ≃ₐ[K] Ω) :=
    fun L' => {σ | rst L' σ ∈ W k h0 hk L' ∧ rst L σ = τ}
  have hC : ∀ L', C L' = (rst L') ⁻¹' (W k h0 hk L' : Set (L' ≃ₐ[K] L')) ∩ (rst L) ⁻¹' {τ} :=
    fun L' => rfl
  have hne : ∀ L', (C L').Nonempty := fun L' => by
    obtain ⟨σ, h1, h2⟩ := exists_rst_W (le_sup_left : L ≤ L ⊔ L') k h0 hk (p := p) hτ
    exact ⟨σ, rst_mem_W_of_le k h0 hk (p := p) (le_sup_right : L' ≤ L ⊔ L') h1, h2⟩
  have hcl : ∀ L', IsClosed (C L') := fun L' => by
    rw [hC]
    exact (isClosed_rst_preimage L' _).inter (isClosed_rst_preimage L _)
  have hdir : Directed (· ⊇ ·) C := fun L1 L2 => ⟨L1 ⊔ L2,
    fun σ hσ => ⟨rst_mem_W_of_le k h0 hk (p := p) le_sup_left hσ.1, hσ.2⟩,
    fun σ hσ => ⟨rst_mem_W_of_le k h0 hk (p := p) le_sup_right hσ.1, hσ.2⟩⟩
  have : Nonempty (FiniteGaloisIntermediateField K Ω) := ⟨L⟩
  obtain ⟨σ, hσ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun L' => (hcl L').isCompact) hcl
  rw [Set.mem_iInter] at hσ
  exact ⟨σ, (mem_Pw0 (K := K) k h0 hk).2 fun L' => (hσ L').1, (hσ L).2⟩

end Onto

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_EtArtinVan_Lisse1 =====
section

/-!
# S4-EtArtinVan, O3-LISSE (b): the trace step for a Galois cover

`C` a Galois cover `π : Y → X` with group `G`.

* `epi_FVMap_of_surjective`: a surjective `G`-map `V ↠ W` gives an epimorphism `F_V ⟶ F_W`;
* **`H_FV_ind_eq_zero`**: `H^n(Y, Λ) = 0` gives `H^n(X, F_{Ind Λ^ι}) = 0`
  (`F_{Ind Λ^ι} ≅ π_* π^* Λ^ι_X`, `H^n(X, π_* -) = H^n(Y, -)`, `Λ^ι_Y` split).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArtinVan.Lisse

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable {A : Type} [CommRing A] [IsDomain A] {C : GalCover A} (Λ : Type) [CommRing Λ]

/-- **The trace step**: `H^n(Y, Λ) = 0` gives `H^n(X, F_{Ind Λ^ι}) = 0`. -/
theorem H_FV_ind_eq_zero (ι : Type) [Finite ι] (n : ℕ) (h0 : ∀ e : H Λ (unitSh Λ (SY C)) n, e = 0)
    (e : H Λ (FV C Λ (indRep (C := C) (V := ι → Λ) Λ)) n) : e = 0 := by
  have h1 := H_pi_eq_zero ι n h0 (svH C Λ (ι → Λ) n (Hiso Λ (indIso (C := C) (V := ι → Λ) Λ) n e))
  have h2 : Hiso Λ (indIso (C := C) (V := ι → Λ) Λ) n e = 0 := (svH C Λ (ι → Λ) n).map_eq_zero_iff.1 h1
  exact (Hiso Λ (indIso (C := C) (V := ι → Λ) Λ) n).map_eq_zero_iff.1 h2

end RamanujanPetersson.EtArtinVan.Lisse

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc4 =====
section

/-!
# S4-EtArtinVan, part `Desc4`: `L ≃+* F̄`

* `eLF : L ≃+* F̄` and the coercion lemmas `coe_algebraMap_L`, `coe_eLF`, `coe_X`;
  `comp_eq` and `classGroup_div` (the `l`-divisibility of `ClassGroup (integralClosure k[X] L)`) are in `Desc5`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Final

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

theorem coe_eLF (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (hL : L = (RatFunc k)⟮α⟯)
    (z : L) : ((eLF (Fp := Fp) E α L hL z : JacFrob.Fbar (constField E (Fun E α)) (Fun E α)
      (AlgebraicClosure (RatFunc k))) : AlgebraicClosure (RatFunc k)) = z := rfl

end Final

end Main

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtH2W_Red =====
section

/-!
# S4-EtH2-W (d): `R¹j_* N = 0` is a condition at the boundary points, checked on a chart

`j : U ⟶ X` an open immersion, `N` on `U`, `I = Injective.under N`, `pushπ = j_*(I ⟶ I/N)`.
* **`epi_pushπ_of_bdry`**: `j_* I ⟶ j_* (I/N)` is epi once it is epi on the stalks at the points outside `j(U)`
  (inside, `ParSuf.epi_push_stalk_range`);
* **`epi_stalk_push_of_chart`**: for an open immersion `c : V ⟶ X` and `t : V`, the stalk map of `j_* φ` at `c t` is
  epi once the stalk map of `j'_*(i^* φ)` at `t` is (`j' = fst : V ×_X U ⟶ V`, `i = snd`; `PushBC.stkBC`,
  `SpNat.stkBC_natural`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Λ : Type u} [CommRing Λ] {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- **Chart transport**: the stalk map of `j_* φ` at `c t` is epi when that of `j'_*(i^* φ)` at `t` is. -/
theorem epi_stalk_push_of_chart {V : Scheme.{u}} (c : V ⟶ X) [IsOpenImmersion c] (t : V) {F F' : EtSh Λ U}
    (φ : F ⟶ F')
    (h : Epi (((geomPtAt t).stalkF Λ).map
      ((push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ)))) :
    Epi (((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ)) := by
  have hA : ((geomPtAt (c t)).stalkF Λ).map ((push j Λ).map φ) =
      (PushBC.stkBC c j Λ F t).hom ≫
        ((geomPtAt t).stalkF Λ).map ((push (pullback.fst c j) Λ).map ((res (pullback.snd c j) Λ).map φ)) ≫
          (PushBC.stkBC c j Λ F' t).inv := by
    rw [← Category.assoc, ← SpNat.stkBC_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hA]
  infer_instance

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtArtinVan_Desc5 =====
section

/-!
# S4-EtArtinVan, part `Desc5`: the class group of `integralClosure k[X] L` is `l`-divisible

`comp_eq`: `eLF` intertwines `k[X] → L` with `k̄[X] → F̄` along `mapEquiv sigmaK`;
**`classGroup_div`**: for `k = k̄` algebraic over a finite field, `L / k(X)` finite separable inside
`Ω = (k(X))^alg` and `l ≠ char k`, every class of `ClassGroup (integralClosure k[X] L)` is an `l`-th power.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial IntermediateField

namespace RamanujanPetersson.EtArtinVan.Desc

open RamanujanPetersson.Places (constField Rfin)

section Main

variable {Fp : Type} [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k]

section Final

variable (E : IntermediateField Fp k) (α : AlgebraicClosure (RatFunc k)) [Fintype E]
  [DecidableEq (RatFunc E)] [FunctionField E (Fun E α)] [Algebra.IsSeparable (RatFunc E) (Fun E α)]

-- (AuxSheaf G0) pack env also has Lefschetz.algPolyKc; prefer the lib env's PicDescent.algebra_polyK
attribute [local instance 2000] RamanujanPetersson.PicDescent.algebra_polyK in
theorem comp_eq (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) (hL : L = (RatFunc k)⟮α⟯) :
    (algebraMap (JacFrob.kbar (constField E (Fun E α)) (AlgebraicClosure (RatFunc k)))[X]
        (JacFrob.Fbar (constField E (Fun E α)) (Fun E α) (AlgebraicClosure (RatFunc k)))).comp
      (mapEquiv (sigmaK (Fp := Fp) E α)).toRingHom =
    (eLF (Fp := Fp) E α L hL).toRingHom.comp (algebraMap k[X] L) := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · apply Subtype.ext
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, mapEquiv_apply, map_C]
    rw [JacFrob.algebraMap_polyK, aeval_C, JacFrob.coe_algebraMap_kF, coe_sigmaK (Fp := Fp) E α, coe_eLF (Fp := Fp) E α L hL, coe_algebraMap_L,
      algebraMap_poly_eq_aeval, aeval_C]
  · apply Subtype.ext
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, mapEquiv_apply, map_X]
    rw [coe_X (Fp := Fp) E α, coe_eLF (Fp := Fp) E α L hL, coe_algebraMap_L, algebraMap_poly_eq_aeval, aeval_X]

end Final

end Main

-- (AuxSheaf G0) pack env also has Lefschetz.algPolyKc; prefer the lib env's PicDescent.algebra_polyK
attribute [local instance 2000] RamanujanPetersson.PicDescent.algebra_polyK in
/-- **Class-group divisibility over `k̄`**: for `k = k̄` algebraic over a finite field `Fp`, `L / k(X)` finite
separable inside `Ω = (k(X))^alg` and `l ≠ char k`, every ideal class of `k[X]`'s integral closure in `L`
is an `l`-th power. -/
theorem classGroup_div (Fp : Type) [Field Fp] [Fintype Fp] {k : Type} [Field k] [IsAlgClosed k] [Algebra Fp k]
    [Algebra.IsAlgebraic Fp k] (L : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)))
    [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) (c : ClassGroup (integralClosure k[X] L)) : ∃ c', c' ^ l = c := by
  obtain ⟨E, α, hE, ⟨f0, hmon, hsep0, heval⟩, hL⟩ := exists_desc (Fp := Fp) L
  haveI : Finite E := Module.finite_of_finite Fp
  letI : Fintype E := Fintype.ofFinite E
  letI : DecidableEq (RatFunc E) := Classical.decEq _
  have hint : IsIntegral (RatFunc E) α := ⟨f0, hmon, heval⟩
  have hsepα : IsSeparable (RatFunc E) α := hsep0.of_dvd (minpoly.dvd _ _ heval)
  haveI := functionField_Fun E hint
  haveI := isSeparable_Fun E hsepα
  exact ClDiv.classGroup_pow_surj_of_ringEquiv
    (integralClosureEquiv (mapEquiv (sigmaK (Fp := Fp) E α)) (eLF (Fp := Fp) E α L hL)
      (comp_eq (Fp := Fp) E α L hL)).symm (classGroup_fbar E α l hl) c

end RamanujanPetersson.EtArtinVan.Desc


end

-- ===== S4.Def_RP_EtH2W_Bdry =====
section

/-!
# S4-EtH2-W (d)+(e): `H²_c(A¹, G) = 0` from the local condition at `∞` on the chart

`k` an algebraic closure of a finite field, `l^m Λ = 0` with `l` invertible in `k`, `j = chartA1 k`, `G` lisse on
`A¹`. Write `c∞ = p1Chart k ∞ : A¹ ⟶ P¹` (the chart at infinity), `t∞ = p1Pt k ∞` (its origin),
`j' = fst : A¹ ×_{P¹} A¹ ⟶ A¹` and `i = snd` (the punctured chart).
* **`hc2_eq_zero_of_chart`**: if the stalk map at `t∞` of `j'_* i^*(I ⟶ I/G)` is epi then `H²_c(A¹, G) = 0`
  (`epi_pushπ_of_bdry`: the boundary of `j` is `{∞}` (`P1.mem_range_chartA1_iff`); `epi_stalk_push_of_chart`;
  `hc2_eq_zero_of_epi`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k] [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime]

/-- `R¹j_* G = 0` from the local condition at `∞`. -/
theorem epi_pushπ_of_locInf (G : EtSh Λ (A1 k)) (hG : LocInf k G) :
    Epi (LerayG.pushπ (push (chartA1 k) Λ) G) := by
  refine epi_pushπ_of_bdry (chartA1 k) G (fun x hx => ?_)
  have hx' : x = P1.infPt k := by
    by_contra hne
    exact hx ((P1.mem_range_chartA1_iff (K := k) x).2 hne)
  subst hx'
  have := epi_stalk_push_of_chart (chartA1 k) (PushBC.p1Chart k (P1.infPt k)) (PushBC.p1Pt k (P1.infPt k))
    (cokernel.π (Injective.ι G)) hG
  rwa [PushBC.p1Chart_p1Pt] at this

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Loc =====
section

/-!
# S4-EtH2-W (a)+(c): the local condition at a closed point of `A¹` from fixed lifts on etale charts

`k` algebraically closed, `t` a closed point of `A¹ = Spec k[X]`, `jI : U ⟶ A¹` an open immersion, `U ≠ ∅`.
* `FixAt k t jI G'`: on every etale chart `Spec B ⟶ A¹` (`B` a domain) and every point `v` over `t`, every lisse
  extension of `Λ` by `G'` (pulled back to `Spec B ×_{A¹} U`) has an `II B v`-fixed generic lift of `1`;
* `exists_pre_of_natIso`: preimages transported along a natural isomorphism;
* `exists_gg_lift`: on one chart, global germs of `j_* Q` lift through `j_* I` (`exists_lift_of_fix'`, `pushResBC`);
* **`epi_stalk_of_fixAt`**: for `0 → G' → I → Q → 0` on `U` with `G'` lisse, `FixAt` makes `(jI_* I)_t̄ → (jI_* Q)_t̄`
  onto (germs, `GenPt.exists_chart_lift`, `germ_mem_range`);
* **`locInf_of_fixAt`**: hence `LocInf k G` for `G` lisse on `A¹`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- **The local condition at a closed point** of `A¹` from fixed lifts on etale charts. -/
theorem epi_stalk_of_fixAt (t : A1 k) (ht : IsClosed ({t} : Set (A1 k))) {U : Scheme.{0}} (jI : U ⟶ A1 k)
    [IsOpenImmersion jI] [Nonempty U] (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (hfix : FixAt k t jI S.X₁) :
    Epi (((geomPtAt t).stalkF Λ).map ((push jI Λ).map S.g)) := by
  rw [ModuleCat.epi_iff_surjective]
  intro x
  obtain ⟨W, a, z, rfl⟩ : ∃ (W : (A1 k).Etale) (a : (geomPtAt t).point.fiber.obj W)
      (z : ((push jI Λ).obj S.X₃).obj.obj (op W)),
      ((geomPtAt t).point.toPresheafFiber W a ((push jI Λ).obj S.X₃).obj).hom z = x := by
    obtain ⟨W, a, z, hz⟩ := (geomPtAt t).point.toPresheafFiber_jointly_surjective x
    exact ⟨W, a, z, hz⟩
  obtain ⟨B, _, _, _, Fm, a', rfl, huniq⟩ := GenPt.exists_chart_lift (A := k[X]) (t := t) W a
  have hw := congrArg (fun f => ModuleCat.Hom.hom f z)
    ((geomPtAt t).point.toPresheafFiber_w Fm a' ((push jI Λ).obj S.X₃).obj)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hw
  rw [← hw]
  obtain ⟨v, hv, hva⟩ : ∃ v : Spec (CommRingCat.of B), chMap k B v = t ∧ Cech.fpt t a' = v :=
    ⟨_, Cech.fib_over t a', rfl⟩
  subst hv
  have : Etale (LT.specEt k[X] B).hom := (LT.specEt k[X] B).prop
  have : Subsingleton (Gal ((LT.specEt k[X] B).hom v)) := CurveHn.gal_closed k k[X] (chMap k B v) ht
  exact germ_mem_range ((push jI Λ).map S.g) (LT.specEt k[X] B) v a' hva _
    (exists_gg_lift k B huniq v ht jI S hS hG hfix _)

/-- **`LocInf` from fixed lifts** on the etale charts over `∞`. -/
theorem locInf_of_fixAt (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    (hfix : FixAt k (PushBC.p1Pt k (P1.infPt k)) (pullback.fst (PushBC.p1Chart k (P1.infPt k)) (chartA1 k))
      ((res (pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ).obj G)) : LocInf k G :=
  epi_stalk_of_fixAt k _ (PushBC.isClosed_p1Pt k _ (P1.isClosed_infPt k)) _
    ((injPres G).map (res (pullback.snd (PushBC.p1Chart k (P1.infPt k)) (chartA1 k)) Λ))
    ((injPres_shortExact G).map_of_exact _) (PushBC.isLisse_res _ hG) hfix

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_EtH2W_Wild =====
section

/-!
# S4-EtH2-W (c) LOC-VAN on `(j_* P)` at a point of the open

`j : Y ⟶ X` an open immersion, `u0 : Y`, `x = j u0`, `0 → G → P → Λ_Y → 0` short exact on `Y` with `P` lisse.
* **`exists_fixed_push`**: if `Pw ≤ Gal x` is pro-(unit in `Λ`), normalised by `I ≤ Gal x`, and `(j_* G)_x̄^{Pw} = 0`,
  then `(j_* g)_x̄` hits `(unitPush)_x̄ 1` at an `I`-fixed vector (`exists_fixed_lift_of_wild` on the extension
  `(j_* G)_x̄ → (j_* P)_x̄ → Λ`, built through `pushGenIso` from `isRepExt_stalk` at `u0`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtH2W

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

variable {Λ : Type u} [CommRing Λ] {Y X : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (u0 : Y)

/-- **LOC-VAN on the stalk of `j_*` at a point of the open.** -/
theorem exists_fixed_push {G P : EtSh Λ Y} {f : G ⟶ P} {g : P ⟶ unitSh Λ Y} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) (hP : IsLisse Λ P)
    (I Pw : Subgroup (Gal (j u0))) (hPn : ∀ σ ∈ I, ∀ π ∈ Pw, σ⁻¹ * π * σ ∈ Pw) (hPu : ProUnit Λ Pw)
    (hM : ∀ m : stalk Λ ((push j Λ).obj G) (j u0),
      (∀ π ∈ Pw, galRep Λ ((push j Λ).obj G) (j u0) π m = m) → m = 0) :
    ∃ w' : stalk Λ ((push j Λ).obj P) (j u0), (∀ σ ∈ I, galRep Λ ((push j Λ).obj P) (j u0) σ w' = w') ∧
      (((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map g)).hom w' =
        (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (j u0)) := by
  have h0 := isRepExt_stalk (x := u0) hS
  let i := (((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map f)).hom
  let q := (((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map g)).hom
  have hqi : ∀ n, q (i n) = 0 := fun n => by
    show (((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map f) ≫
      ((geomPtAt (j u0)).stalkF Λ).map ((push j Λ).map g)).hom n = 0
    rw [← Functor.map_comp, ← Functor.map_comp, w, Functor.map_zero, Functor.map_zero]
    rfl
  have hR : IsRepExt (galRep Λ ((push j Λ).obj G) (j u0)) (galRep Λ ((push j Λ).obj P) (j u0)) i
      (pushCoord j u0 ∘ₗ q) := by
    refine ⟨fun n1 n2 h => ?_, ?_, fun σ => galRep_natural Λ _ (j u0) σ, fun σ => ?_⟩
    · have h' := congrArg (pushGenIso j u0 P).hom.hom h
      rw [pushGenIso_natural_apply, pushGenIso_natural_apply] at h'
      exact (pushGenIso j u0 G).toLinearEquiv.injective (h0.inj h')
    · ext m
      simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply]
      constructor
      · rintro ⟨n, rfl⟩
        rw [hqi, map_zero]
      · intro hm
        have hq : q m = 0 := pushCoord_injective j u0 (by rw [map_zero]; exact hm)
        have h1 : (((geomPtAt u0).stalkF Λ).map g).hom ((pushGenIso j u0 P).hom.hom m) = 0 := by
          rw [← pushGenIso_natural_apply]
          show (pushGenIso j u0 _).hom.hom (q m) = 0
          rw [hq, map_zero]
        have h2 : (pushGenIso j u0 P).hom.hom m ∈
            LinearMap.ker (unitCoord Λ u0 ∘ₗ (((geomPtAt u0).stalkF Λ).map g).hom) := by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, h1, map_zero]
        rw [← h0.exact] at h2
        obtain ⟨n0, hn0⟩ := h2
        refine ⟨(pushGenIso j u0 G).inv.hom n0, (pushGenIso j u0 P).toLinearEquiv.injective ?_⟩
        show (pushGenIso j u0 P).hom.hom (i _) = (pushGenIso j u0 P).hom.hom m
        rw [pushGenIso_natural_apply, ← hn0]
        congr 1
        show ((pushGenIso j u0 G).inv ≫ (pushGenIso j u0 G).hom).hom n0 = n0
        rw [Iso.inv_hom_id]
        rfl
    · apply LinearMap.ext
      intro m
      have := congrArg (fun φ => φ m) (galRep_natural Λ ((push j Λ).map g) (j u0) σ)
      simp only [LinearMap.comp_apply] at this ⊢
      rw [this, galRep_pushUnit]
  have : Module.Finite Λ (stalk Λ P u0) := hP.finite_stalkF (geomPtAt u0)
  have : Module.Finite Λ (stalk Λ ((push j Λ).obj P) (j u0)) :=
    Module.Finite.equiv (pushGenIso j u0 P).toLinearEquiv.symm
  have hρE := isOpen_ker_galRep_of_finite ((push j Λ).obj P) (j u0) inferInstance
  have := hS.epi_g
  have hsurj : Function.Surjective (((geomPtAt u0).stalkF Λ).map g).hom :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  obtain ⟨e0, he0⟩ := hsurj ((pushGenIso j u0 (unitSh Λ Y)).hom.hom
    ((((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j)).hom (oneStalk Λ (j u0))))
  have hw : q ((pushGenIso j u0 P).inv.hom e0) =
      (((geomPtAt (j u0)).stalkF Λ).map (ParExt.unitPush (Λ := Λ) j)).hom (oneStalk Λ (j u0)) := by
    apply (pushGenIso j u0 (unitSh Λ Y)).toLinearEquiv.injective
    show (pushGenIso j u0 _).hom.hom (q _) = (pushGenIso j u0 _).hom.hom _
    rw [pushGenIso_natural_apply, ← he0]
    congr 1
    show ((pushGenIso j u0 P).inv ≫ (pushGenIso j u0 P).hom).hom e0 = e0
    rw [Iso.inv_hom_id]
    rfl
  obtain ⟨w', hw'1, hw'fix⟩ := exists_fixed_lift_of_wild hR hρE ((pushGenIso j u0 P).inv.hom e0)
    (by rw [LinearMap.comp_apply, hw, pushCoord_one]) I Pw hPn hPu hM
  refine ⟨w', hw'fix, pushCoord_injective j u0 ?_⟩
  rw [pushCoord_one]
  exact hw'1

end RamanujanPetersson.EtH2W

end

end

-- ===== S4.Def_RP_AbsWild_Cnj =====
section

/-!
# S4-AbsWild, parts 10 and 11 (Cnj, Base): the absolute wild inertia `Pw ⊆ Gal(genPt A)` and `WildBase`

`Ω_A = (genS A).Ω = SeparableClosure κ0` with `κ0 = Frac A`.

* `conjK : Gal(genPt A) ≃* Gal(Ω_A/κ0)` (conjugation by `sepE`), with `conjK_open` (the `IPro.phi_open` pattern);
* `Pw A k h0 hk := (Pw0 κ0 k h0 hk).comap conjK`, with **`pw_stab`**, **`pw_normal`**, **`proUnit_pw`** and
  **`exists_pw_restr`** (`Pw` maps onto every finite-level `W L`);
* `A = k[X]`, `t` closed: `PwT k t ht Q hQ hQt` and **`wildBase_of_pw`**: `WildBase t jI G'` as soon as every
  `Pw`-invariant stalk element vanishes.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open RamanujanPetersson.EtSheaves

namespace RamanujanPetersson.AbsWild

section Cnj

end Cnj

section Pw

variable (A : Type) [CommRing A] [IsDedekindDomain A] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A (EtCompact.GenPt.genS A).Ω)} [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈
    Q.comap (algebraMap A (integralClosure A (EtCompact.GenPt.genS A).Ω)))

/-- **`Pw` stabilises `Q`.** -/
theorem pw_stab {π : Gal (GenBr.genPt A)} (hπ : π ∈ Pw A k h0 hk)
    (y : integralClosure A (EtCompact.GenPt.genS A).Ω) :
    EtCompact.SpecLift.galB (EtCompact.GenPt.conj A π) y ∈ Q ↔ y ∈ Q := by
  rw [galB_conj_eq_smul]
  exact pw0_stab k h0 hk hπ y

/-- **`Pw` is normalised by the stabiliser of `Q`.** -/
theorem pw_normal (σ : Gal (GenBr.genPt A))
    (hσ : ∀ y, EtCompact.SpecLift.galB (EtCompact.GenPt.conj A σ) y ∈ Q ↔ y ∈ Q)
    {π : Gal (GenBr.genPt A)} (hπ : π ∈ Pw A k h0 hk) : σ⁻¹ * π * σ ∈ Pw A k h0 hk := by
  rw [mem_Pw, map_mul, map_mul, map_inv]
  exact pw0_normal k h0 hk (fun y => by rw [← galB_conj_eq_smul]; exact hσ y) hπ

/-- **`Pw` is pro-(prime to `l`).** -/
theorem proUnit_pw {p : ℕ} [Fact p.Prime] [CharP (EtCompact.GenFrac.κ0 A) p] (Λ : Type*) [CommRing Λ]
    {l m : ℕ} (hl : l.Prime) (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    EtH2W.ProUnit Λ (Pw A k h0 hk) :=
  EtH2W.IPro.proUnit_comap (conjK A).toMonoidHom _
    (fun x _ => MonoidHom.mem_range.2 ⟨(conjK A).symm x, (conjK A).apply_symm_apply x⟩)
    (conjK_open A) (proUnit_pw0 (K := EtCompact.GenFrac.κ0 A) k h0 hk (p := p) Λ hl hlp hΛ)

end Pw

section Base

open Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

variable {Λ : Type} [CommRing Λ]

/-- **HEADLINE: `WildBase` from the absolute wild inertia** at a closed point `t` of `A¹_k`. -/
theorem wildBase_of_pw {p : ℕ} [Fact p.Prime] [CharP k p] {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0)
    {m : ℕ} (hΛ : ((l ^ m : ℕ) : Λ) = 0) (t : Spec (CommRingCat.of k[X]))
    (ht : IsClosed ({t} : Set (Spec (CommRingCat.of k[X])))) {U : Scheme.{0}}
    (jI : U ⟶ Spec (CommRingCat.of k[X])) [IsOpenImmersion jI] (G' : EtSh Λ U)
    (hM : ∀ (Q : Ideal (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) (hQ : Q.IsPrime)
      (hQt : Q.comap (algebraMap k[X] (integralClosure k[X] (EtCompact.GenPt.genS k[X]).Ω)) = t.asIdeal),
      ∀ m : stalk Λ ((push jI Λ).obj G') (GenBr.genPt k[X]),
        (∀ π ∈ PwT k t ht Q hQ hQt, galRep Λ _ (GenBr.genPt k[X]) π m = m) → m = 0) :
    EtH2W.WildBase t jI G' := by
  intro Q hQ hQt
  have := hQ
  have := charP_κ0 k[X] k p
  have hlp : l ≠ p := fun h => hl (by rw [h]; exact CharP.cast_eq_zero k p)
  refine ⟨PwT k t ht Q hQ hQt, fun π hπ y => pw_stab k[X] k _ _ hπ y,
    fun σ hσ π hπ => pw_normal k[X] k _ _ σ hσ hπ,
    proUnit_pw k[X] k _ _ (p := p) Λ Fact.out hlp hΛ, hM Q hQ hQt⟩

end Base

end RamanujanPetersson.AbsWild

end

end

-- ===== S4.Def_RP_AuxSheaf_CntR =====
section

/-!
# S4-AuxSheaf L2f (part 1): breaks at `∞` over a local coefficient ring `Λ`

For the count over a finite local ring `Λ` the representations are `Λ`-linear, not over a field.
* `chiRes χ`: the residue character `G → (Λ/𝔪)ˣ` of `χ : G →* Λ`; if `χ g ≠ 1` forces `χ g - 1` to be a unit
  (`hχu`, true for `p`-th roots of unity with `p` a unit in `Λ`), `chiRes χ` has the kernel of `χ`.
* `upperTriv_sup_left`: if `I^x` acts trivially on a `Λ`-representation `ρ` at every place of `M₁` over `∞`, it does
  on `ρ ∘ res₁` at every place of `M₁ ⊔ M₂` (Herbrand, `Tower.map_upper`).
* `chiUnit_sup_right`: for a nontrivial `Λ`-valued Artin-Schreier character of conductor `N`, `I^v` (`v > N`) is in
  its kernel and some `σ ∈ I^N` at every place of `M₁ ⊔ M₂` over `∞` has `χ σ - 1` a unit.
* `coinvKer_eq_top_of_surj`, `surj_sub_of_unit`: an element `w` with `ρ w - 1` onto kills all coinvariants.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine Representation

section Res

end Res

section Coinv

end Coinv

section Up

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
  {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))}
  [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1]
  [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

/-- Upper-`x` triviality of a representation over any ring passes up from `M₁` to `M₁ ⊔ M₂`. -/
theorem upperTriv_sup_left (hM1 : M1 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (hM : M1 ⊔ M2 ∈ unramSet (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    {Λ V : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] (ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) V)
    (x : ℚ) (hρ : ∀ P : HeightOneSpectrum (infChart Fq M1),
      ∀ σ ∈ ((covM Fq hM1).infRamFn Fq M1 P).upper x, ρ σ.1 = 1)
    (Q0 : HeightOneSpectrum (infChart Fq ↥(M1 ⊔ M2))) :
    ∀ σ ∈ ((covM Fq hM).infRamFn Fq ↥(M1 ⊔ M2) Q0).upper x,
      ρ (resLE (RatFunc Fq) (le_sup_left : M1 ≤ M1 ⊔ M2) σ.1) = 1 := by
  classical
  letI : Algebra M1 ↥(M1 ⊔ M2) := (IntermediateField.inclusion le_sup_left).toAlgebra
  haveI : IsScalarTower (RatFunc Fq) M1 ↥(M1 ⊔ M2) :=
    IsScalarTower.of_algHom (IntermediateField.inclusion le_sup_left)
  have hf : ∀ b : (covM Fq hM1).B, algebraMap M1 ↥(M1 ⊔ M2) (algebraMap (covM Fq hM1).B M1 b) =
      algebraMap (covM Fq hM).B ↥(M1 ⊔ M2)
        ((coverHomLE (Rfin Fq (RatFunc Fq)) (RatFunc Fq) le_sup_left hM1 hM).ringHom b) := fun _ => rfl
  haveI : Fintype (infInertiaRes (coverHomLE (Rfin Fq (RatFunc Fq)) (RatFunc Fq) le_sup_left hM1 hM)
    Fq hf Q0).ker := Fintype.ofFinite _
  intro σ hσ
  have hm := (infTower (coverHomLE (Rfin Fq (RatFunc Fq)) (RatFunc Fq) le_sup_left hM1 hM) Fq hf Q0).map_upper x
  exact hρ _ _ ((SetLike.ext_iff.1 hm _).1 (Subgroup.mem_map_of_mem _ hσ))

end Up

end RamanujanPetersson.AuxSheaf

end

end

-- ===== S4.Def_RP_AuxSheaf_CntX =====
section

/-!
# S4-AuxSheaf L2f (part 4): `twR` and the cone differential for `ρ ⊗ L_ψ(f)`

`twR ρ χ`: `twistP ρ χ` pulled back to `π₁` along `cmpPi`, with `isOpen_ker_twR` and `isEquivariant_twR` (a
`ρ`-equivariant `Λ`-linear map is `twR`-equivariant); `subrep_eq_one` / `quotient_eq_one` (trivial actions pass to
subrepresentations and quotients). **`cx1_surjective_twist`**: the cone differential `d¹` of `twR ρ χ` is onto
(`H2K ≅ H²_c = 0`, `subsingleton_h2c_of_twist`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open IsDedekindDomain Module

namespace RamanujanPetersson.AuxSheaf

open Places GalCover Lefschetz GOS EtPi1Geo JLine CurveCoh CP4a PerfectCx Representation EtOrth

section Rep

end Rep

section CntX

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime] [CharP (RatFunc Fq) p] {M1 M2 : IntermediateField (RatFunc Fq) (AlgebraicClosure (RatFunc Fq))} [FiniteDimensional (RatFunc Fq) M1] [IsGalois (RatFunc Fq) M1] [FiniteDimensional (RatFunc Fq) M2] [IsGalois (RatFunc Fq) M2]

/-- A `ρ`-equivariant `Λ`-linear map is `twR`-equivariant. -/
theorem isEquivariant_twR (h1 : M1 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (h2 : M2 ≤ maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)) {Λ V V' : Type} [CommRing Λ] [AddCommGroup V]
    [Module Λ V] [AddCommGroup V'] [Module Λ V'] {ρ : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) V}
    {ρ' : Representation Λ (M1 ≃ₐ[RatFunc Fq] M1) V'} (χ : (M2 ≃ₐ[RatFunc Fq] M2) →* Λ) {φ : V →ₗ[Λ] V'}
    (hφ : ∀ g v, φ (ρ g v) = ρ' g (φ v)) : IsEquivariant (twR Fq h1 h2 ρ χ) (twR Fq h1 h2 ρ' χ) φ :=
  fun _ v => (φ.map_smul _ _).trans (congrArg _ (hφ _ v))

end CntX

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

variable {Λ : Type} [CommRing Λ]

/-- **W∞, generic-stalk form**: no nonzero `θ∞(Pw)`-fixed vector in `G_η̄`, for every `Q` over `t∞`. -/
def WGen (G : EtSh Λ (A1 k)) : Prop :=
  ∀ (Q : Ideal (integralClosure k[X] (GenPt.genS k[X]).Ω)) (hQ : Q.IsPrime) (hQt : OverInf k Q),
    ∀ v : stalk Λ G (GenBr.genPt k[X]),
      (∀ π ∈ AbsWild.PwT k (tInf k) (isClosed_tInf k) Q hQ hQt,
        galRep Λ G (GenBr.genPt k[X]) (thInf k π) v = v) → v = 0

/-- **`WGen ⇒ WInf`** (through `AbsWild.wildBase_of_pw` and `GenTr.genIso`). -/
theorem wInf_of_wGen {p : ℕ} [Fact p.Prime] [CharP k p] {l : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) {m : ℕ}
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) (G : EtSh Λ (A1 k)) (hG : WGen k G) : WInf k G := by
  refine AbsWild.wildBase_of_pw k hl hΛ (tInf k) (isClosed_tInf k) (jInf k) _ fun Q hQ hQt v hv => ?_
  have : Nonempty (Spec (CommRingCat.of k[X])) := ⟨GenBr.genPt _⟩
  have h := hG Q hQ hQt ((GenTr.genIso k[X] k[X] (jInf k) (sInf k) Λ G).hom.hom v) fun π hπ => by
    have h2 := GenTr.genIso_galRep k[X] k[X] (jInf k) (sInf k) Λ G π v
    rw [hv π hπ] at h2
    exact h2.symm
  exact (GenTr.genIso k[X] k[X] (jInf k) (sInf k) Λ G).toLinearEquiv.map_eq_zero_iff.1 h

end RamanujanPetersson.EtH2W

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

open AbsWild

section Lev

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  {L1 L2 : FiniteGaloisIntermediateField K Ω} (h12 : L1 ≤ L2)

variable (Q : Ideal (integralClosure A Ω))

variable [IsGalois K Ω] (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] [Q.IsPrime]
  (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))

include h0 hk in
theorem resI_surjective : Function.Surjective (resI h12 Q) := fun τ => by
  obtain ⟨σ, hσ, hστ⟩ := exists_rst_inertia h12 k h0 hk τ.2
  exact ⟨⟨rst L2 σ, hσ⟩, Subtype.ext ((res12_rst h12 σ).trans hστ)⟩

include h0 hk in
/-- **`locData L1` and `locData L2` form a tower** along `L1 ⊆ L2` and `resI`. -/
theorem tower12 [Fintype (resI h12 Q).ker] :
    Swan.LocData.Tower (locData k h0 hk L1) (locData k h0 hk L2)
      (IntermediateField.inclusion h12).toRingHom (resI h12 Q) := by
  letI : Algebra L1 L2 := (IntermediateField.inclusion h12).toRingHom.toAlgebra
  letI alg : Algebra (integralClosure A L1) (integralClosure A L2) := (inclS h12).toRingHom.toAlgebra
  letI : SMul (integralClosure A L1) (integralClosure A L2) := alg.toSMul
  letI : Module (integralClosure A L1) (integralClosure A L2) := alg.toModule
  letI : SMul (integralClosure A L1) L2 := Algebra.toSMul
  have : IsScalarTower A (integralClosure A L1) (integralClosure A L2) :=
    IsScalarTower.of_algebraMap_eq fun a => ((inclS h12).commutes a).symm
  have hinj : Function.Injective (algebraMap (integralClosure A L1) (integralClosure A L2)) :=
    fun x y h => iota_injective L1 (by
      rw [← iota_inclS h12, ← iota_inclS h12 y]
      exact congrArg (iota L2) h)
  have : FaithfulSMul (integralClosure A L1) (integralClosure A L2) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Module.Finite (integralClosure A L1) (integralClosure A L2) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have : Module.IsTorsionFree (integralClosure A L1) (integralClosure A L2) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have : IsScalarTower (integralClosure A L1) L1 L2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (integralClosure A L1) (integralClosure A L2) L2 :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr : ∀ (σ : L2 ≃ₐ[K] L2) (s : integralClosure A L1),
      σ • algebraMap (integralClosure A L1) (integralClosure A L2) s =
        algebraMap (integralClosure A L1) (integralClosure A L2) (res12 h12 σ • s) :=
    fun σ s => iota_injective L2 ((iota_res12_smul h12 σ s).symm.trans (iota_inclS h12 _).symm)
  have hQ : (QLh h0 L2).under (integralClosure A L1) = QLh h0 L1 :=
    HeightOneSpectrum.ext (Ideal.ext fun _ => Iff.rfl)
  have hk' : ∀ s : integralClosure A L2, ∃ c : k,
      s - algebraMap A (integralClosure A L2) (algebraMap k A c) ∈ (QLh h0 L2).asIdeal := by
    intro s
    obtain ⟨a, ha⟩ := res_QL k h0 hk L2 s
    obtain ⟨c, hc⟩ := hk a
    refine ⟨c, ?_⟩
    have hc' : algebraMap A (integralClosure A L2) (a - algebraMap k A c) ∈ QL Q L2 := by
      rw [← Ideal.mem_comap, QL_under]
      exact hc
    have e : s - algebraMap A (integralClosure A L2) (algebraMap k A c) =
        (s - algebraMap A (integralClosure A L2) a) +
          algebraMap A (integralClosure A L2) (a - algebraMap k A c) := by
      rw [map_sub]
      abel
    rw [e]
    exact add_mem ha hc'
  letI : Fintype (@MonoidHom.ker ((QLh h0 L2).asIdeal.inertia (L2 ≃ₐ[K] L2)) _
      ((QLh h0 L1).asIdeal.inertia (L1 ≃ₐ[K] L1)) _ (resI h12 Q)) := ‹Fintype (resI h12 Q).ker›
  exact resTower (R := A) (S := integralClosure A L1) (S' := integralClosure A L2)
    (G := L1 ≃ₐ[K] L1) (G' := L2 ≃ₐ[K] L2) (L := L1) (L' := L2)
    (r := res12 h12) (hr := hr) (hc := fun _ _ => rfl) (hc' := fun _ _ => rfl)
    (Q := QLh h0 L1) (Q' := QLh h0 L2) (hQ := hQ) (k := k) (fk := algebraMap k A) (hk' := hk')
    (hres := fun b => by
      obtain ⟨a, ha⟩ := res_QL k h0 hk L1 b
      exact ⟨algebraMap A (integralClosure A L1) a, fun σ _ => smul_algebraMap_SL L1 σ a, ha⟩)
    (hres' := fun b => by
      obtain ⟨a, ha⟩ := res_QL k h0 hk L2 b
      exact ⟨algebraMap A (integralClosure A L2) a, fun σ _ => smul_algebraMap_SL L2 σ a, ha⟩)
    (rI := resI h12 Q) (hrI := fun _ => rfl) (hsurj := resI_surjective h12 Q k h0 hk)

end Lev

end RamanujanPetersson.EtH2W.Tw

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

section ASU

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (Fq : Type) [Field Fq] [Fintype Fq] (ιq : Fq →+* K)

include hk ιq in
/-- **One ramification jump at `N`** for an Artin-Schreier level: `i(σ) = N + 1` for `σ ≠ 1` in `I(Q_L)`. -/
theorem as_constI (L : FiniteGaloisIntermediateField K Ω) {y : L} {g : K} {N : ℕ}
    (hy : y ^ Fintype.card Fq - y = algebraMap K L g)
    (hg : Swan.adicAdd ((AbsWild.QLh h0 L).under A) g = ((-(N : ℤ) : ℤ) : WithTop ℤ)) (hN : 1 ≤ N)
    (hcop : Nat.Coprime N (Fintype.card Fq)) (hgen : ∀ σ : L ≃ₐ[K] L, σ y = y → σ = 1) :
    (AbsWild.locData k h0 hk L).ramFn.ConstI N := by
  obtain ⟨he, -, hyv⟩ := as_card_inertia_val k h0 hk Fq ιq L hy hg hN hcop hgen
  have := AbsWild.perfectField_QLh_under k h0 hk L
  obtain ⟨b, m, hbm⟩ := exists_bezout' hcop Fintype.one_lt_card
  have hbF : (b : Fq) ≠ 0 := by
    intro h0'
    have h1 := congrArg (Nat.cast : ℕ → Fq) hbm
    push_cast at h1
    rw [FiniteField.cast_card_eq_zero, h0'] at h1
    simp at h1
  have hb : Swan.adicAdd (AbsWild.QLh h0 L) (b : L) = 0 := by
    have : (b : L) = algebraMap K L (ιq (b : Fq)) := by simp
    rw [this]
    exact adicAdd_const h0 Fq ιq L hbF
  obtain ⟨t, ht⟩ := Swan.exists_adicAdd_eq_one (L := K) ((AbsWild.QLh h0 L).under A)
  have hxv : Swan.adicAdd (AbsWild.QLh h0 L) (algebraMap K L (t ^ m)) =
      ((Nat.card ((AbsWild.QL Q L).inertia (L ≃ₐ[K] L)) * m : ℤ) : WithTop ℤ) :=
    AbsWild.adicAdd_algebraMap_eq' (A := A) (L ≃ₐ[K] L) (AbsWild.QLh h0 L) (t ^ m) (m : ℤ)
      (by rw [AddValuation.map_pow, ht]; simp)
  have hϖ : Swan.adicAdd (AbsWild.QLh h0 L) (algebraMap K L (t ^ m) * y ^ b) = 1 := by
    rw [AddValuation.map_mul, hxv, AddValuation.map_pow, hyv, he, ← WithTop.coe_nsmul,
      ← WithTop.coe_add, ← WithTop.coe_one, WithTop.coe_eq_coe, nsmul_eq_mul]
    have h1 : ((Fintype.card Fq * m : ℕ) : ℤ) = ((1 + N * b : ℕ) : ℤ) := by rw [hbm]
    push_cast at h1
    linear_combination h1
  have hD : (AbsWild.locData k h0 hk L).v = Swan.adicAdd (AbsWild.QLh h0 L) := rfl
  intro σ hσ
  obtain ⟨c, hc⟩ := as_exists_shift Fq ιq hy (σ : L ≃ₐ[K] L)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, add_zero] at hc
    exact hσ (Subtype.ext (hgen _ hc))
  exact (AbsWild.locData k h0 hk L).ramFn_i_of_as hN (x := algebraMap K L (t ^ m))
    (AlgEquiv.commutes (σ : L ≃ₐ[K] L) _) hc (by rw [hD]; exact adicAdd_const h0 Fq ιq L hc0)
    (by rw [hD]; exact hyv) (by rw [hD]; exact hb) (by rw [hD]; exact hϖ)

end ASU

end RamanujanPetersson.EtH2W

end

end


