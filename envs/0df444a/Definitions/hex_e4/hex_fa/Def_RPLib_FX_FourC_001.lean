-- Prove2me | Definitions.hex_e4.hex_fa.Def_RPLib_FX_FourC_001
-- name    : RPLib_FX_FourC_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T14:37:08.774321+00:00
-- url     : https://prove2.me/theorems/e4fa22d3-35f7-5366-9243-1e304810f10c
-- title:
--   Irreducibility of Katz's auxiliary sheaf, library file 001
-- statement:
--   File 001 of the library for the irreducibility of Katz's auxiliary sheaf on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
--   * `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
--   * `S4.Def_RP_EtPi1_Lev`: S4-EtPi1, O3: the level ring `𝔽'[x₁, …, xₙ]` of a constant extension of `Frac 𝔽[x₁, …, xₙ]`
--   * `S4.Def_RP_EtPi1_Ord`: S4-EtPi1, O5 (part 1): `N`-th roots in unramified extensions have orders divisible by `N`
--   * `S4.Def_RP_EtPi1_K12`: S4-EtPi1, O5 (part 2): K12, `H¹(𝔸ⁿ ⊗ 𝔽̄, ℤ/N) = 0` for `p ∤ N`
--   * `S4.Def_RP_EtPi1_Tor`: S4-EtPi1, O5 (part 3): K12 with general torsion coefficients, `ℤ_l` and coefficient towers
--   * `S4.Def_RP_FourierC_K12`: S4-FourierC, part 24 (K12): characters of `π₁(𝔸ⁿ ⊗ 𝔽̄)` with finite local coefficients
--   * `S4.Def_RP_FourierC_DetG`: S4-FourierC, part 26 (K12): the determinant of a lisse sheaf on `Aⁿ`
--   * `S4.Def_RP_FourierC_InstAn`: S4-FourierC, part 25 (InstAn): `π₁(k[T₁, …, Tₙ], FK) ≃ₜ* π₁^geo(𝔽_q[T₁, …, Tₙ], Frac)`
--   * `S4.Def_RP_FourierC_DetAn`: S4-FourierC, part 27 (K12): `det G₁` is geometrically of finite order (Katz p. 27)
--
--   **Formalization note.** One file of a library formalizing the geometric irreducibility of Katz's auxiliary sheaf $G_1 = R^1\mathrm{pr}_!(\mathcal L_\psi(T^N + aT + bT^e) \otimes \mathrm{pr}_T^*\mathcal F)$ on $\mathbb A^2_K$, where $K$ is an algebraic closure of a finite field of characteristic $p$ and the coefficients are finite local rings of residue characteristic $\ell \ne p$ (étale sheaves of $\Lambda$-modules `EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), or a discrete valuation ring $\mathcal O$ with fraction field $E$, through lattices with compatible reductions (`KatzLevel`). The results are that $G_1$ is irreducible over $E$ if $\mathcal L_\psi(T^N) \otimes \mathcal F$ is (`irrOver_auxR`, through the naive Fourier transform and Fourier inversion, `isIrrFree_nft`), and that its determinant has finite order on $\pi_1(\mathbb A^2_K)$ (`det_auxR_lat_pow_eq_one`). It builds on the étale sheaf, compact support, proper base change, Artin-Schreier sheaf, naive Fourier transform and cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourA_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`, `RPLib_FX_EtCupB_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988); N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001)

import Mathlib
import Definitions.hex_91.hex_1f.Def_RPLib_FX_EtArithC2_007
import Definitions.hex_96.hex_e5.Def_RPLib_FX_EtCupB_001

/-!
# Irreducibility of Katz's auxiliary sheaf, library file 001

Declarations of the formalization of the geometric irreducibility of Katz's auxiliary sheaf
G_1 = R^1 pr_!(L_psi(T^N + aT + bT^e) tensor pr_T^*F) on the affine plane over an algebraic closure of a finite
field, and of the finite order of its determinant (irrOver_auxR, det_auxR_lat_pow_eq_one): lisse subsheaves and
the naive Fourier transform, Fourier inversion, the restriction to the line b = 0, lattices over a discrete
valuation ring and their reductions, characters of the fundamental group of affine space,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Artin-Schreier and naive Fourier transform libraries RPLib_FX_EtPBC*,
RPLib_FX_Lisse2D_*, RPLib_FX_AuxSheaf_*, RPLib_FX_FourA_*, RPLib_FX_FourB_* and RPLib_FX_EtCup*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Kummer_H1`: S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action
* `S4.Def_RP_Kummer_Fix`: S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels
* `S4.Def_RP_EtPi1_Lev`: S4-EtPi1, O3: the level ring `𝔽'[x₁, …, xₙ]` of a constant extension of `Frac 𝔽[x₁, …, xₙ]`
* `S4.Def_RP_EtPi1_Ord`: S4-EtPi1, O5 (part 1): `N`-th roots in unramified extensions have orders divisible by `N`
* `S4.Def_RP_EtPi1_K12`: S4-EtPi1, O5 (part 2): K12, `H¹(𝔸ⁿ ⊗ 𝔽̄, ℤ/N) = 0` for `p ∤ N`
* `S4.Def_RP_EtPi1_Tor`: S4-EtPi1, O5 (part 3): K12 with general torsion coefficients, `ℤ_l` and coefficient towers
* `S4.Def_RP_FourierC_K12`: S4-FourierC, part 24 (K12): characters of `π₁(𝔸ⁿ ⊗ 𝔽̄)` with finite local coefficients
* `S4.Def_RP_FourierC_DetG`: S4-FourierC, part 26 (K12): the determinant of a lisse sheaf on `Aⁿ`
* `S4.Def_RP_FourierC_InstAn`: S4-FourierC, part 25 (InstAn): `π₁(k[T₁, …, Tₙ], FK) ≃ₜ* π₁^geo(𝔽_q[T₁, …, Tₙ], Frac)`
* `S4.Def_RP_FourierC_DetAn`: S4-FourierC, part 27 (K12): `det G₁` is geometrically of finite order (Katz p. 27)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Kummer_H1 =====
section

/-!
# S4-Kummer, part 2: `H¹(Γ, ZMod N)` is the Kummer group, with the Frobenius action

Setting of part 1 (`Def_RP_Kummer_Gal`): fields `K ⊆ E` with `E/K` integral, `Γ ≤ Gal(E/K)`, a primitive `N`-th root
of unity `ζ` fixed by `Γ`. Cohomology is the locally constant cohomology of `Def_RP_CurveCoh_Pair` with TRIVIAL
coefficients `ZMod N` (`triv K E N`).

* `B1_triv_eq_bot`, `H1mk_triv_injective`: with trivial coefficients there are no coboundaries;
* `kclass hζ hζΓ hα : H1 (triv K E N) Γ`: the class of the Kummer character of a radical `α`;
* `kummerEquiv`: **Kummer theory**, `rad Γ N / (Γ-fixed units) ≃* H¹(Γ, ZMod N)`;
* `frobH1_kclass`: for `ψ` with `ψ ζ = ζ ^ w'` (and `Γ` normal), `T_ψ [kchar α] = w • [kchar (ψ α)]` when `w w' = 1`;
* `geomFrob_kclass`: for an ARITHMETIC Frobenius `φ ζ = ζ ^ q`, the GEOMETRIC Frobenius `F = T_{φ⁻¹}` acts by
  `F [kchar α] = q • [kchar (φ⁻¹ α)]`: on `H¹(Γ, ZMod N) = (Kummer group) ⊗ μ_N^{⊗ -1}` the twist is the scalar `q`
  (review R4: eigenvalues `q / ω_i`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh

noncomputable section

section Triv

end Triv

section Classes

variable {K E : Type} [Field K] [Field E] [Algebra K E] [Algebra.IsIntegral K E] {N : ℕ} [NeZero N]
  {Γ : Subgroup (E ≃ₐ[K] E)} {ζ : E} (hζ : IsPrimitiveRoot ζ N) (hζΓ : ∀ σ ∈ Γ, σ ζ = ζ)

include hζ hζΓ

/-- The Kummer homomorphism `rad Γ N → H¹(Γ, ZMod N)` (target written multiplicatively). -/
def kummerHom : rad Γ N →* Multiplicative (H1 (triv K E N) Γ) where
  toFun α := Multiplicative.ofAdd (kclass hζ hζΓ α.2)
  map_one' := by
    rw [ofAdd_eq_one, kclass_eq_zero_iff]
    intro σ _
    simp
  map_mul' α β := by
    rw [← ofAdd_add, ← kclass_mul]

theorem ker_kummerHom : (kummerHom hζ hζΓ).ker = (fixUnits Γ).subgroupOf (rad Γ N) := by
  ext α
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  show Multiplicative.ofAdd _ = 1 ↔ _
  rw [ofAdd_eq_one, kclass_eq_zero_iff]

theorem kummerHom_surjective : Function.Surjective (kummerHom hζ hζΓ) := by
  intro x
  obtain ⟨α, hα, h⟩ := kclass_surjective hζ hζΓ (Multiplicative.toAdd x)
  refine ⟨⟨α, hα⟩, ?_⟩
  show Multiplicative.ofAdd _ = x
  rw [h]
  rfl

/-- **Kummer theory**: `rad Γ N / (Γ-fixed units) ≃* H¹(Γ, ZMod N)`. -/
def kummerEquiv :
    rad Γ N ⧸ (fixUnits Γ).subgroupOf (rad Γ N) ≃* Multiplicative (H1 (triv K E N) Γ) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_kummerHom hζ hζΓ).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (kummerHom_surjective hζ hζΓ))

theorem kummerEquiv_mk {α : Eˣ} (hα : α ∈ rad Γ N) :
    kummerEquiv hζ hζΓ (QuotientGroup.mk ⟨α, hα⟩) = Multiplicative.ofAdd (kclass hζ hζΓ hα) := rfl

end Classes

section Frob

end Frob

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_Kummer_Fix =====
section

/-!
# S4-Kummer, part K5a: the fixed field of `π₁^geo` is the union of the constant levels

`pi1geo A K q` (automorphisms of `K_U` fixing every constant) has fixed field `⋃_k K(𝔽_{p^k}) ∩ K_U`
(infinite Galois correspondence on `K_U / K`):

* `fixed_iff_mem_constLevel`: `x ∈ K_U` is fixed by `π₁^geo` iff `x ∈ constLevel K p k` for some `k > 0`;
* `mem_rad_pi1geo_iff`: `α ∈ rad π₁^geo N` iff `α ^ N` lies in some constant level.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Kummer

open CurveCoh Polynomial

noncomputable section

section Fix

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]

variable {A K}

/-- **Fixed field of `π₁^geo`.** -/
theorem fixed_iff_mem_constLevel {e : ℕ} (he : 0 < e) (x : maxUnram A K) :
    (∀ σ ∈ pi1geo A K (p ^ e), σ x = x) ↔ ∃ k, 0 < k ∧ (x : AlgebraicClosure K) ∈ constLevel K p k := by
  constructor
  · intro hx
    obtain ⟨k, hk, h⟩ := exists_constLevel_of_fixed he hx
    exact ⟨e * k, Nat.mul_pos he hk, h⟩
  · rintro ⟨k, hk, h⟩
    exact fixed_of_mem_constLevel he hk h

/-- **Kummer radicals for `π₁^geo`**: `α ∈ rad π₁^geo N` iff `α ^ N` lies in a constant level. -/
theorem mem_rad_pi1geo_iff {e : ℕ} (he : 0 < e) (N : ℕ) (α : (maxUnram A K)ˣ) :
    α ∈ rad (pi1geo A K (p ^ e)) N ↔
      ∃ k, 0 < k ∧ (((α : maxUnram A K) ^ N : maxUnram A K) : AlgebraicClosure K) ∈ constLevel K p k :=
  (mem_rad _ _ α).trans (fixed_iff_mem_constLevel he _)

/-- `α ∈ K_U` is fixed by `π₁^geo` iff it is a unit of a constant level. -/
theorem mem_fixUnits_pi1geo_iff {e : ℕ} (he : 0 < e) (α : (maxUnram A K)ˣ) :
    α ∈ fixUnits (pi1geo A K (p ^ e)) ↔
      ∃ k, 0 < k ∧ ((α : maxUnram A K) : AlgebraicClosure K) ∈ constLevel K p k :=
  (mem_fixUnits _ α).trans (fixed_iff_mem_constLevel he _)

end Fix

end

end Kummer
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_Lev =====
section

/-!
# S4-EtPi1, O3: the level ring `𝔽'[x₁, …, xₙ]` of a constant extension of `Frac 𝔽[x₁, …, xₙ]`

`A = 𝔽[x₁, …, xₙ]` (`𝔽` a field, later finite), `K` a fraction field of `A`, `char K = p`. For `m > 0`:

* `constF F K p m = 𝔽(roots of X^(p^m) - X) ⊆ K̄`, a finite extension of `𝔽` (`constF_finiteDimensional`); every element
  is a constant (`exists_pow_eq_of_mem_constF`, for finite `𝔽`);
* `levRing F n K p m = constF[x₁, …, xₙ]` (a noetherian UFD), `levMap : levRing → K̄` (`xᵢ ↦ xᵢ`) is injective
  (`levMap_injective`: algebraic independence extends to algebraic base changes) with image in `constLevel K p m`;
* `levRing` is a fraction ring of `constLevel K p m` (`isFractionRing_lev`), compatibly with `A → levRing`
  (`MvPolynomial.algebraMvPolynomial`, `levMap_map`, `isScalarTower_lev`); units of `levRing` map to constants
  (`levMap_isUnit_pow_eq`); `constLevel_mono`: `k ∣ m → constLevel K p k ≤ constLevel K p m`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open Polynomial Kummer

noncomputable section

/-- `x ^ (q ^ k) = x` gives `x ^ (q ^ (k * l)) = x`. -/
theorem pow_pow_mul_eq {M : Type} [Monoid M] {x : M} {q k : ℕ} (h : x ^ (q ^ k) = x) (l : ℕ) :
    x ^ (q ^ (k * l)) = x := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

section Roots

variable (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

theorem pow_eq_of_mem_rootSet {m : ℕ} {x : AlgebraicClosure K}
    (hx : x ∈ ((X : K[X]) ^ (p ^ m) - X).rootSet (AlgebraicClosure K)) : x ^ (p ^ m) = x := by
  have h := ((mem_rootSet).1 hx).2
  simpa [sub_eq_zero] using h

theorem pos_of_mem_rootSet {m : ℕ} {x : AlgebraicClosure K}
    (hx : x ∈ ((X : K[X]) ^ (p ^ m) - X).rootSet (AlgebraicClosure K)) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · have h := ((mem_rootSet).1 hx).1
    simp at h
  · exact h

/-- `k ∣ m`, `m > 0` give `constLevel K p k ≤ constLevel K p m`. -/
theorem constLevel_mono {k m : ℕ} (hkm : k ∣ m) (hm : 0 < m) : constLevel K p k ≤ constLevel K p m := by
  refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
  obtain ⟨l, rfl⟩ := hkm
  exact mem_constLevel hm (pow_pow_mul_eq (pow_eq_of_mem_rootSet K p hx) l)

end Roots

section Const

variable (F : Type) [Field F] (K : Type) [Field K] [Algebra F K] (p : ℕ) [Fact p.Prime] [CharP K p]

/-- The constants of level `m`: `𝔽(roots of X^(p^m) - X) ⊆ K̄`. -/
def constF (m : ℕ) : IntermediateField F (AlgebraicClosure K) :=
  IntermediateField.adjoin F (((X : K[X]) ^ (p ^ m) - X).rootSet (AlgebraicClosure K))

theorem isIntegral_of_mem_rootSet {m : ℕ} {x : AlgebraicClosure K}
    (hx : x ∈ ((X : K[X]) ^ (p ^ m) - X).rootSet (AlgebraicClosure K)) : IsIntegral F x := by
  have hm := pos_of_mem_rootSet K p hx
  refine ⟨X ^ (p ^ m) - X, monic_X_pow_sub ?_, ?_⟩
  · rw [degree_X]; exact_mod_cast one_lt_pow_p hm
  · simp [pow_eq_of_mem_rootSet K p hx]

instance constF_finiteDimensional (m : ℕ) : FiniteDimensional F (constF F K p m) :=
  IntermediateField.finiteDimensional_adjoin fun _ hx => isIntegral_of_mem_rootSet F K p hx

theorem constF_le (m : ℕ) {c : AlgebraicClosure K} (hc : c ∈ constF F K p m) : c ∈ constLevel K p m := by
  have h : constF F K p m ≤ (constLevel K p m).restrictScalars F :=
    IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin K _ hx
  exact h hc

/-- Every element of `constF` is a constant (`𝔽` finite). -/
theorem exists_pow_eq_of_mem_constF [Finite F] (m : ℕ) (c : constF F K p m) :
    ∃ j, 0 < j ∧ (c : AlgebraicClosure K) ^ (p ^ j) = c := by
  have : Finite (constF F K p m) := Module.finite_of_finite F
  let := Fintype.ofFinite (constF F K p m)
  have : CharP (constF F K p m) p :=
    (algebraMap (constF F K p m) (AlgebraicClosure K)).charP (RingHom.injective _) p
  obtain ⟨j, -, hj⟩ := FiniteField.card (constF F K p m) p
  have h := FiniteField.pow_card c
  rw [hj] at h
  exact ⟨j, j.pos, by simpa using congrArg Subtype.val h⟩

end Const

section Lev

variable (F : Type) [Field F] (n : ℕ) (K : Type) [Field K] [Algebra (MvPolynomial (Fin n) F) K]
  [Algebra F K] [IsScalarTower F (MvPolynomial (Fin n) F) K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ)

/-- The coordinates `xᵢ ∈ K̄`. -/
def xs (i : Fin n) : AlgebraicClosure K := algebraMap (MvPolynomial (Fin n) F) (AlgebraicClosure K) (MvPolynomial.X i)

/-- The level ring `constF[x₁, …, xₙ]`. -/
abbrev levRing : Type := MvPolynomial (Fin n) (constF F K p m)

/-- `levRing → K̄`, `xᵢ ↦ xᵢ`. -/
def levMap : levRing F n K p m →ₐ[constF F K p m] AlgebraicClosure K := MvPolynomial.aeval (xs F n K)

@[simp] theorem levMap_C (c : constF F K p m) : levMap F n K p m (MvPolynomial.C c) = c := by
  simp [levMap]

@[simp] theorem levMap_X (i : Fin n) : levMap F n K p m (MvPolynomial.X i) = xs F n K i := by
  simp [levMap]

theorem levMap_mem (f : levRing F n K p m) : levMap F n K p m f ∈ constLevel K p m := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [levMap_C]; exact constF_le F K p m c.2
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | mul_X f i hf =>
    rw [map_mul, levMap_X]
    refine mul_mem hf ?_
    rw [xs, IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) F) K (AlgebraicClosure K)]
    exact IntermediateField.algebraMap_mem _ _

/-- `levMap` restricted to `constLevel K p m`. -/
def levHom : levRing F n K p m →+* constLevel K p m :=
  (levMap F n K p m).toRingHom.codRestrict (constLevel K p m) (levMap_mem F n K p m)

instance levAlgebra : Algebra (levRing F n K p m) (constLevel K p m) := (levHom F n K p m).toAlgebra

@[simp] theorem coe_algebraMap_lev (f : levRing F n K p m) :
    ((algebraMap (levRing F n K p m) (constLevel K p m) f : constLevel K p m) : AlgebraicClosure K) =
      levMap F n K p m f := rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- `levMap` extends `A → K → K̄`. -/
theorem levMap_map (a : MvPolynomial (Fin n) F) :
    levMap F n K p m (algebraMap (MvPolynomial (Fin n) F) (levRing F n K p m) a) =
      algebraMap (MvPolynomial (Fin n) F) (AlgebraicClosure K) a := by
  rw [MvPolynomial.algebraMap_def, levMap, MvPolynomial.aeval_map_algebraMap]
  exact (DFunLike.congr_fun (MvPolynomial.aeval_unique
    (IsScalarTower.toAlgHom F (MvPolynomial (Fin n) F) (AlgebraicClosure K))) a).symm

attribute [local instance] MvPolynomial.algebraMvPolynomial in
instance isScalarTower_lev :
    IsScalarTower (MvPolynomial (Fin n) F) (levRing F n K p m) (constLevel K p m) :=
  IsScalarTower.of_algebraMap_eq fun a => Subtype.ext (levMap_map F n K p m a).symm

variable [IsFractionRing (MvPolynomial (Fin n) F) K]

theorem algebraMap_A_injective :
    Function.Injective (algebraMap (MvPolynomial (Fin n) F) (AlgebraicClosure K)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin n) F) K (AlgebraicClosure K), RingHom.coe_comp]
  exact (algebraMap K (AlgebraicClosure K)).injective.comp (IsFractionRing.injective _ K)

theorem xs_algebraicIndependent : AlgebraicIndependent F (xs F n K) := by
  have hinj : Function.Injective
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin n) F) (AlgebraicClosure K)) := by
    rw [IsScalarTower.coe_toAlgHom']
    exact algebraMap_A_injective F n K
  have h := (MvPolynomial.algebraicIndependent_X (Fin n) F).map' hinj
  have he : (IsScalarTower.toAlgHom F (MvPolynomial (Fin n) F) (AlgebraicClosure K)) ∘ MvPolynomial.X =
      xs F n K := by
    funext i
    rw [Function.comp_apply, IsScalarTower.coe_toAlgHom']
    rfl
  rwa [he] at h

theorem levMap_injective : Function.Injective (levMap F n K p m) :=
  (xs_algebraicIndependent F n K).extendScalars (constF F K p m)

instance isFractionRing_lev : IsFractionRing (levRing F n K p m) (constLevel K p m) := by
  have : FaithfulSMul (levRing F n K p m) (constLevel K p m) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 fun x y h =>
      levMap_injective F n K p m (congrArg Subtype.val h)
  refine IsFractionRing.of_field _ _ fun z => ?_
  set T : Subfield (AlgebraicClosure K) := Subfield.closure (Set.range (levMap F n K p m)) with hT
  have hrange : ∀ f, levMap F n K p m f ∈ T := fun f => Subfield.subset_closure ⟨f, rfl⟩
  have hK : ∀ x : K, algebraMap K (AlgebraicClosure K) x ∈ T := by
    intro x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin n) F) x
    rw [map_div₀, ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) F) K (AlgebraicClosure K) a,
      ← IsScalarTower.algebraMap_apply (MvPolynomial (Fin n) F) K (AlgebraicClosure K) b,
      ← levMap_map F n K p m a, ← levMap_map F n K p m b]
    exact div_mem (hrange _) (hrange _)
  have hle : constLevel K p m ≤ T.toIntermediateField hK := by
    refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
    have h := hrange (MvPolynomial.C ⟨x, IntermediateField.subset_adjoin F _ hx⟩)
    rwa [levMap_C] at h
  obtain ⟨y, hy, w, hw, hyw⟩ := (Subfield.mem_closure_iff).1 (hle z.2)
  have hsub : Subring.closure (Set.range (levMap F n K p m)) ≤ (levMap F n K p m).toRingHom.range :=
    Subring.closure_le.2 (by rintro _ ⟨g, rfl⟩; exact ⟨g, rfl⟩)
  obtain ⟨f, hf⟩ := RingHom.mem_range.1 (hsub hy)
  obtain ⟨g, hg⟩ := RingHom.mem_range.1 (hsub hw)
  change levMap F n K p m f = y at hf
  change levMap F n K p m g = w at hg
  refine ⟨f, g, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div, coe_algebraMap_lev, coe_algebraMap_lev, hf, hg, hyw]

/-- Units of `levRing` map to constants (`𝔽` finite). -/
theorem levMap_isUnit_pow_eq [Finite F] {u : levRing F n K p m} (hu : IsUnit u) :
    ∃ j, 0 < j ∧ (levMap F n K p m u) ^ (p ^ j) = levMap F n K p m u := by
  obtain ⟨r, -, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
  rw [levMap_C]
  exact exists_pow_eq_of_mem_constF F K p m r

end Lev

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_Ord =====
section

/-!
# S4-EtPi1, O5 (part 1): `N`-th roots in unramified extensions have orders divisible by `N`

`A = 𝔽[x₁, …, xₙ]`, `K = Frac A`, `K' = constLevel K p m` with its level ring `R' = constF[x₁, …, xₙ]` (a UFD,
`Def_RP_EtPi1_Lev`). If `L ∈ unramSet A K` contains `K'` and an `N`-th root `α` of `a ∈ K'ˣ`, then for every prime
element `π` of `R'`, `N ∣ ord_π(den a) - ord_π(num a)` (`dvd_ord_of_unram`): localize `R'` at `π` inside `K'` (a DVR,
`isDedekindDomain_atPrime`), the inertia of `Gal(L/K')` there is trivial (`inertia_eq_bot_of_unramSet`), so `N` divides
the valuation (`dvd_log_valuation_of_inertia`), which is `ord_π(den) - ord_π(num)` (`log_valuation_place`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open Polynomial Kummer

noncomputable section

section Ord

variable (F : Type) [Field F] (n : ℕ) (K : Type) [Field K] [Algebra (MvPolynomial (Fin n) F) K]
  [IsFractionRing (MvPolynomial (Fin n) F) K] [Algebra F K] [IsScalarTower F (MvPolynomial (Fin n) F) K]
  (p : ℕ) [Fact p.Prime] [CharP K p]

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- The local ring of `levRing` at a prime element `π`, as a subalgebra of `constLevel K p m`. -/
abbrev locAt (m : ℕ) (π : levRing F n K p m) [(Ideal.span {π}).IsPrime] :
    Subalgebra (levRing F n K p m) (constLevel K p m) :=
  Localization.subalgebra.ofField (constLevel K p m) (Ideal.span {π}).primeCompl
    (Ideal.primeCompl_le_nonZeroDivisors _)

/-- **Orders of `N`-th powers.** -/
theorem dvd_ord_of_unram {m : ℕ} {L : IntermediateField K (AlgebraicClosure K)}
    (hL : L ∈ unramSet (MvPolynomial (Fin n) F) K) (hmL : constLevel K p m ≤ L)
    {N : ℕ} {α : AlgebraicClosure K} (hαL : α ∈ L) {a : constLevel K p m}
    (ha : α ^ N = (a : AlgebraicClosure K)) (ha0 : a ≠ 0) (π : levRing F n K p m) (hπ : Prime π) :
    (N : ℤ) ∣ (multiplicity π (IsFractionRing.den (levRing F n K p m) a : levRing F n K p m) : ℤ) -
      multiplicity π (IsFractionRing.num (levRing F n K p m) a) := by
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  let D := locAt F n K p m π
  let _ : Algebra (levRing F n K p m) D := Subalgebra.algebra D
  let _ : Algebra D (constLevel K p m) := Subalgebra.toAlgebra D
  let _ : Algebra (MvPolynomial (Fin n) F) D := Subalgebra.algebra' D
  have : @IsScalarTower (levRing F n K p m) D (constLevel K p m) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization.AtPrime D (Ideal.span {π}) :=
    Localization.subalgebra.isLocalization_ofField (constLevel K p m) _ _
  have : IsFractionRing D (constLevel K p m) :=
    Localization.subalgebra.isFractionRing_ofField (constLevel K p m) _ _
  have : IsLocalRing D := IsLocalization.AtPrime.isLocalRing D (Ideal.span {π})
  have : IsDedekindDomain D := isDedekindDomain_atPrime π D
  let _ : Algebra (constLevel K p m) L := (IntermediateField.inclusion hmL).toRingHom.toAlgebra
  have : @IsScalarTower K (constLevel K p m) L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra D L := ((algebraMap (constLevel K p m) L).comp (algebraMap D (constLevel K p m))).toAlgebra
  have : @IsScalarTower D (constLevel K p m) L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : @IsScalarTower (MvPolynomial (Fin n) F) D L Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K L := hL.1
  have : IsGalois K L := hL.2.1
  have : FiniteDimensional (constLevel K p m) L := Module.Finite.of_restrictScalars_finite K _ L
  have : IsGalois (constLevel K p m) L := IsGalois.tower_top_of_isGalois K (constLevel K p m) L
  have hI : InertiaTrivial D (constLevel K p m) L := fun Q hQ => inertia_eq_bot_of_unramSet hL Q hQ
  have hαN : (⟨α, hαL⟩ : L) ^ N = algebraMap (constLevel K p m) L a := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow]
    exact ha
  have h := dvd_log_valuation_of_inertia D (constLevel K p m) L hI hαN (place π D hπ.ne_zero)
  rwa [log_valuation_place π D (constLevel K p m) hπ.ne_zero ha0] at h

end Ord

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_K12 =====
section

/-!
# S4-EtPi1, O5 (part 2): K12, `H¹(𝔸ⁿ ⊗ 𝔽̄, ℤ/N) = 0` for `p ∤ N`

`A = 𝔽[x₁, …, xₙ]` (`𝔽` finite of characteristic `p`), `K = Frac A`, `K_U = maxUnram A K`.

* `exists_constLevel_of_pow_mem`: if `α ∈ K_Uˣ` and `α ^ N` lies in a constant level `K' = constLevel K p k`, then so
  does `α` (some level): `N` divides every `π`-order of `a = α ^ N` in the UFD `constF[x₁, …, xₙ]` (`dvd_ord_of_unram`),
  so `a = u b ^ N` with `u` a unit, hence a constant, and `α / b` is an `N`-th root of a constant;
* `rad_le_fixUnits`: Kummer radicals for `π₁^geo` are `π₁^geo`-fixed;
* `H1_pi1geo_subsingleton`: **K12**, `H¹(π₁^geo, ℤ/N) = 0` (Kummer theory, `kummerEquiv`);
* `hom_eq_zero`: every locally constant homomorphism `π₁^geo → ℤ/N` is zero.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open Polynomial Kummer CurveCoh

noncomputable section

section K12

variable {F : Type} [Field F] [Finite F] {n : ℕ} {K : Type} [Field K] [Algebra (MvPolynomial (Fin n) F) K]
  [IsFractionRing (MvPolynomial (Fin n) F) K] [Algebra F K] [IsScalarTower F (MvPolynomial (Fin n) F) K]
  {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **K12 core**: an `N`-th root (`p ∤ N`) in `K_U` of an element of a constant level lies in a constant level. -/
theorem exists_constLevel_of_pow_mem {N : ℕ} [NeZero N] (hpN : Nat.Coprime p N) {α : AlgebraicClosure K}
    (hα : α ∈ maxUnram (MvPolynomial (Fin n) F) K) (hα0 : α ≠ 0) {k : ℕ} (hk : 0 < k)
    (ha : α ^ N ∈ constLevel K p k) : ∃ j, 0 < j ∧ α ∈ constLevel K p j := by
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite (A := MvPolynomial (Fin n) F) (K := K) {α}
    (fun x hx => by rw [Finset.mem_singleton] at hx; exact hx ▸ hα)
  have hαL : α ∈ L :=
    hle (IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 (Finset.mem_singleton_self α)))
  have hL' : L ⊔ constLevel K p k ∈ unramSet (MvPolynomial (Fin n) F) K :=
    sup_mem_unramSet (A := MvPolynomial (Fin n) F) (K := K) hL (constLevel_mem_unramSet _ hk)
  have ha0 : (⟨α ^ N, ha⟩ : constLevel K p k) ≠ 0 := fun h =>
    hα0 ((pow_eq_zero_iff (NeZero.ne N)).1 (congrArg Subtype.val h))
  have hdvd := fun π hπ => dvd_ord_of_unram F n K p hL' le_sup_right
    ((le_sup_left : L ≤ L ⊔ constLevel K p k) hαL) (a := ⟨α ^ N, ha⟩) rfl ha0 π hπ
  obtain ⟨u, b, hab⟩ := exists_eq_unit_mul_pow (R := levRing F n K p k) (constLevel K p k) ha0 hdvd
  have hab' : α ^ N = levMap F n K p k u * (b : AlgebraicClosure K) ^ N := by
    simpa using congrArg Subtype.val hab
  have hb0 : (b : AlgebraicClosure K) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (NeZero.ne N), mul_zero] at hab'
    exact hα0 ((pow_eq_zero_iff (NeZero.ne N)).1 hab')
  obtain ⟨j, hj, hc⟩ := levMap_isUnit_pow_eq F n K p k u.isUnit
  have hc0 : levMap F n K p k u ≠ 0 := fun h =>
    u.ne_zero (levMap_injective F n K p k (h.trans (map_zero _).symm))
  have hcv : (α / b) ^ N = levMap F n K p k u := by
    rw [div_pow, hab', mul_div_assoc, div_self (pow_ne_zero N hb0), mul_one]
  obtain ⟨t, ht, hpt⟩ := isConst_of_pow_eq (Fact.out : p.Prime).one_lt hj hpN hc hc0 hcv
  refine ⟨k * t, Nat.mul_pos hk ht, ?_⟩
  have h1 : α / b ∈ constLevel K p (k * t) :=
    constLevel_mono K p (dvd_mul_left t k) (Nat.mul_pos hk ht) (mem_constLevel ht hpt)
  have h2 : (b : AlgebraicClosure K) ∈ constLevel K p (k * t) :=
    constLevel_mono K p (dvd_mul_right k t) (Nat.mul_pos hk ht) b.2
  have h3 := mul_mem h1 h2
  rwa [div_mul_cancel₀ α hb0] at h3

/-- **Kummer radicals of `π₁^geo(𝔸ⁿ)` are fixed** (`p ∤ N`). -/
theorem rad_le_fixUnits {e : ℕ} (he : 0 < e) {N : ℕ} [NeZero N] (hpN : Nat.Coprime p N) :
    rad (pi1geo (MvPolynomial (Fin n) F) K (p ^ e)) N ≤ fixUnits (pi1geo (MvPolynomial (Fin n) F) K (p ^ e)) := by
  intro α hα
  obtain ⟨k, hk, hmem⟩ := (mem_rad_pi1geo_iff he N α).1 hα
  have hα0 : ((α : maxUnram (MvPolynomial (Fin n) F) K) : AlgebraicClosure K) ≠ 0 := fun h =>
    α.ne_zero (Subtype.ext h)
  obtain ⟨j, hj, hj'⟩ :=
    exists_constLevel_of_pow_mem hpN (α : maxUnram (MvPolynomial (Fin n) F) K).2 hα0 hk (by simpa using hmem)
  exact (mem_fixUnits_pi1geo_iff he α).2 ⟨j, hj, hj'⟩

theorem natCast_ne_zero_of_coprime {N : ℕ} (hpN : Nat.Coprime p N) : (N : K) ≠ 0 := fun h =>
  ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hpN) ((CharP.cast_eq_zero_iff K p N).1 h)

/-- **K12**: `H¹(𝔸ⁿ ⊗ 𝔽̄, ℤ/N) = 0` for `p ∤ N` (locally constant cohomology of `π₁^geo`). -/
theorem H1_pi1geo_subsingleton {e : ℕ} (he : 0 < e) {N : ℕ} [NeZero N] (hpN : Nat.Coprime p N) :
    Subsingleton (H1 (triv K (maxUnram (MvPolynomial (Fin n) F) K) N)
      (pi1geo (MvPolynomial (Fin n) F) K (p ^ e))) := by
  obtain ⟨ζ, hζ, hc⟩ := exists_zeta (MvPolynomial (Fin n) F) K p he N (natCast_ne_zero_of_coprime hpN)
  let E := kummerEquiv hζ (zeta_fixed hc)
  refine ⟨fun x y => Multiplicative.ofAdd.injective (E.symm.injective ?_)⟩
  obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective (E.symm (Multiplicative.ofAdd x))
  obtain ⟨v, hv⟩ := QuotientGroup.mk_surjective (E.symm (Multiplicative.ofAdd y))
  rw [← hu, ← hv, QuotientGroup.eq]
  exact Subgroup.mem_subgroupOf.2 (rad_le_fixUnits he hpN (u⁻¹ * v).2)

/-- **Every locally constant homomorphism `π₁^geo(𝔸ⁿ) → ℤ/N` is zero** (`p ∤ N`). -/
theorem hom_eq_zero {e : ℕ} (he : 0 < e) {N : ℕ} [NeZero N] (hpN : Nat.Coprime p N)
    (c : pi1geo (MvPolynomial (Fin n) F) K (p ^ e) → ZMod N) (hlc : IsLocallyConstant c)
    (hadd : ∀ g h, c (g * h) = c g + c h) : c = 0 := by
  have hZ : c ∈ Z1 (triv K (maxUnram (MvPolynomial (Fin n) F) K) N)
      (pi1geo (MvPolynomial (Fin n) F) K (p ^ e)) :=
    (mem_Z1 _ _ c).2 ⟨hlc, fun g h => by rw [hadd]; simp [triv]⟩
  have := H1_pi1geo_subsingleton (F := F) (n := n) (K := K) he hpN
  let ρ := triv K (maxUnram (MvPolynomial (Fin n) F) K) N
  let Γ := pi1geo (MvPolynomial (Fin n) F) K (p ^ e)
  have h0 := H1mk_triv_injective (K := K) (E := maxUnram (MvPolynomial (Fin n) F) K) (N := N) Γ
    (Subsingleton.elim ((H1.mk ρ Γ) ⟨c, hZ⟩) ((H1.mk ρ Γ) 0))
  exact congrArg Subtype.val h0

end K12

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1_Tor =====
section

/-!
# S4-EtPi1, O5 (part 3): K12 with general torsion coefficients, `ℤ_l` and coefficient towers

`A = 𝔽[x₁, …, xₙ]`, `π₁^geo = π₁(𝔸ⁿ ⊗ 𝔽̄)` (`pi1geo A K (p ^ e)`).

* `addHom_eq_zero_of_finite`: every locally constant homomorphism `π₁^geo → M`, `M` finite abelian killed by `N`
  with `p ∤ N`, is zero (complex characters of `M` separate points; each is `ζ_N ^ (hom to ℤ/N)`, zero by K12);
* `tower_hom_eq_zero`: for a coefficient tower `O = lim Λ_k` (`Def_RP_Coeffs_Tower`) with finite levels of order prime
  to `p`, every homomorphism `π₁^geo → O` with locally constant levels is zero: **`Hom(π₁(𝔸ⁿ ⊗ 𝔽̄), O_λ) = 0`**;
* `zl_hom_eq_zero`: the case `O = ℤ_l`, `l ≠ p`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open Kummer CurveCoh

noncomputable section

theorem dlog_mul {E : Type} [Field E] {N : ℕ} [NeZero N] {ζ : E} (hζ : IsPrimitiveRoot ζ N) {x y : E}
    (hx : x ^ N = 1) (hy : y ^ N = 1) : dlog hζ (x * y) = dlog hζ x + dlog hζ y :=
  epow_injective hζ (by
    rw [epow_dlog hζ (by rw [mul_pow, hx, hy, one_mul]), epow_add hζ, epow_dlog hζ hx, epow_dlog hζ hy])

section Tor

variable {F : Type} [Field F] [Finite F] {n : ℕ} {K : Type} [Field K] [Algebra (MvPolynomial (Fin n) F) K]
  [IsFractionRing (MvPolynomial (Fin n) F) K] [Algebra F K] [IsScalarTower F (MvPolynomial (Fin n) F) K]
  {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Locally constant homomorphisms `π₁(𝔸ⁿ ⊗ 𝔽̄) → M` vanish** for finite `M` killed by `N`, `p ∤ N`. -/
theorem addHom_eq_zero_of_finite {e : ℕ} (he : 0 < e) {M : Type} [AddCommGroup M] [Finite M] {N : ℕ}
    (hpN : Nat.Coprime p N) (hM : ∀ x : M, N • x = 0)
    (c : pi1geo (MvPolynomial (Fin n) F) K (p ^ e) → M) (hlc : IsLocallyConstant c)
    (hadd : ∀ g h, c (g * h) = c g + c h) : c = 0 := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact (Fact.out : p.Prime).one_lt.ne' (by simpa using hpN)
  have : NeZero N := ⟨hN0⟩
  have hζ := Complex.isPrimitiveRoot_exp N hN0
  have hpow : ∀ (ψ : AddChar M ℂ) (x : M), ψ x ^ N = 1 := fun ψ x => by
    rw [← AddChar.map_nsmul_eq_pow, hM, AddChar.map_zero_eq_one]
  funext g
  refine AddChar.forall_apply_eq_zero.1 fun ψ => ?_
  have h := hom_eq_zero (F := F) (n := n) (K := K) (p := p) he hpN (fun γ => dlog hζ (ψ (c γ)))
    (hlc.comp fun x => dlog hζ (ψ x)) (fun γ δ => by
      rw [hadd, AddChar.map_add_eq_mul, dlog_mul hζ (hpow ψ _) (hpow ψ _)])
  have hg := congrFun h g
  simp only [Pi.zero_apply] at hg
  rw [← epow_dlog hζ (hpow ψ (c g)), hg]
  simp [epow]

end Tor

end

end EtPi1
end RamanujanPetersson


end

-- ===== S4.Def_RP_FourierC_K12 =====
section

/-!
# S4-FourierC, part 24 (K12): characters of `π₁(𝔸ⁿ ⊗ 𝔽̄)` with finite local coefficients

`Λ` a finite local ring whose residue characteristic `l` is `≠ p`.  Writing `k_Λ` for the residue field:

* `oneUnits Λ`: the subgroup `1 + 𝔪 ⊆ Λˣ` (the kernel of `Λˣ → k_Λˣ`);
* `card_oneUnits`: `#(1 + 𝔪) = #𝔪`, so `p ∤ #(1 + 𝔪)` (`not_dvd_card_oneUnits`): the additive group of `Λ` is
  killed by `l ^ m`, hence `p ∤ #Λ`;
* **`char_pow_card_residueUnits_eq_one`**: every locally constant character `χ : π₁(𝔸ⁿ ⊗ 𝔽̄) → Λˣ` satisfies
  `χ ^ (#k_Λˣ) = 1`.  Indeed `χ ^ (#k_Λˣ)` lands in `1 + 𝔪`, a finite abelian group of order prime to `p`, and
  `Hom(π₁(𝔸ⁿ ⊗ 𝔽̄), M) = 0` for such `M` (`EtPi1.addHom_eq_zero_of_finite`, K12).

This is the uniform form of "geometrically of finite order": the exponent `#k_Λˣ` does not depend on the level
`l ^ n`, so it passes to the limit `O_λ` (for one fixed finite `Λ` the bare statement "finite order" is vacuous).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtPi1 CurveCoh

section OneUnits

variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ]

/-- The units of a local ring that are `≡ 1` modulo the maximal ideal. -/
def oneUnits : Subgroup Λˣ :=
  MonoidHom.ker (Units.map (IsLocalRing.residue Λ).toMonoidHom)

variable {Λ}

theorem mem_oneUnits {x : Λˣ} : x ∈ oneUnits Λ ↔ (x : Λ) - 1 ∈ IsLocalRing.maximalIdeal Λ := by
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
  simp [oneUnits, MonoidHom.mem_ker, Units.ext_iff]

/-- Every unit raised to `#k_Λˣ` is `≡ 1` modulo the maximal ideal. -/
theorem mem_oneUnits_pow (u : Λˣ) :
    u ^ Nat.card (IsLocalRing.ResidueField Λ)ˣ ∈ oneUnits Λ := by
  simp [oneUnits, MonoidHom.mem_ker, map_pow]

/-- `u ↦ u ^ #k_Λˣ`, as a map `Λˣ → 1 + 𝔪`. -/
def wPow (u : Λˣ) : ↥(oneUnits Λ) :=
  ⟨u ^ Nat.card (IsLocalRing.ResidueField Λ)ˣ, mem_oneUnits_pow u⟩

theorem isUnit_one_add {y : Λ} (hy : y ∈ IsLocalRing.maximalIdeal Λ) : IsUnit (1 + y) := by
  have h : -y ∈ nonunits Λ :=
    (IsLocalRing.mem_maximalIdeal _).1 ((IsLocalRing.maximalIdeal Λ).neg_mem hy)
  simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-y) h

/-- `1 + 𝔪 ≃ 𝔪`. -/
def oneUnitsEquiv : ↥(oneUnits Λ) ≃ ↥(IsLocalRing.maximalIdeal Λ) where
  toFun x := ⟨((x : Λˣ) : Λ) - 1, mem_oneUnits.1 x.2⟩
  invFun y := ⟨(isUnit_one_add y.2).unit, mem_oneUnits.2 (by simp)⟩
  left_inv x := by
    apply Subtype.ext
    apply Units.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp

theorem card_oneUnits : Nat.card ↥(oneUnits Λ) = Nat.card ↥(IsLocalRing.maximalIdeal Λ) :=
  Nat.card_congr oneUnitsEquiv

end OneUnits

section Card

variable {Λ : Type} [CommRing Λ] [Finite Λ] [IsLocalRing Λ] {p l m : ℕ} [Fact p.Prime] [Fact l.Prime]

/-- `p` does not divide `#Λ` when `l ^ m = 0` in `Λ` and `l ≠ p`. -/
theorem not_dvd_card (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) : ¬ p ∣ Nat.card Λ := by
  intro h
  have : Fintype Λ := Fintype.ofFinite Λ
  have hc : p ∣ ringChar Λ := (prime_dvd_char_iff_dvd_card p).2 (by
    rwa [← Nat.card_eq_fintype_card])
  have hd : p ∣ l ^ m := hc.trans (ringChar.dvd hΛ)
  have hpl : p ∣ l := (Fact.out : p.Prime).dvd_of_dvd_pow hd
  exact hlp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : l.Prime)).1 hpl).symm

/-- `p` does not divide `#(1 + 𝔪)`. -/
theorem not_dvd_card_oneUnits (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    ¬ p ∣ Nat.card ↥(oneUnits Λ) := by
  intro h
  refine not_dvd_card (l := l) (m := m) hlp hΛ (h.trans ?_)
  rw [card_oneUnits]
  exact AddSubgroup.card_addSubgroup_dvd_card (IsLocalRing.maximalIdeal Λ).toAddSubgroup

end Card

section K12

variable {F : Type} [Field F] [Finite F] {n : ℕ} {K : Type} [Field K]
  [Algebra (MvPolynomial (Fin n) F) K] [IsFractionRing (MvPolynomial (Fin n) F) K] [Algebra F K]
  [IsScalarTower F (MvPolynomial (Fin n) F) K] {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **K12, multiplicative form**: a locally constant character of `π₁(𝔸ⁿ ⊗ 𝔽̄)` with values in the units of a
finite local ring `Λ` of residue characteristic `l ≠ p` satisfies `χ ^ (#k_Λˣ) = 1`. -/
theorem char_pow_card_residueUnits_eq_one {e : ℕ} (he : 0 < e) {Λ : Type} [CommRing Λ] [Finite Λ]
    [IsLocalRing Λ] {l m : ℕ} [Fact l.Prime] (hlp : l ≠ p) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (χ : pi1geo (MvPolynomial (Fin n) F) K (p ^ e) → Λˣ) (hlc : IsLocallyConstant χ)
    (hmul : ∀ g h, χ (g * h) = χ g * χ h) (g : pi1geo (MvPolynomial (Fin n) F) K (p ^ e)) :
    χ g ^ Nat.card (IsLocalRing.ResidueField Λ)ˣ = 1 := by
  have hc := addHom_eq_zero_of_finite (F := F) (n := n) (K := K) (p := p) he
    (M := Additive ↥(oneUnits Λ)) (N := Nat.card ↥(oneUnits Λ))
    ((Fact.out : p.Prime).coprime_iff_not_dvd.2 (not_dvd_card_oneUnits (l := l) (m := m) hlp hΛ))
    (fun x => by
      obtain ⟨y, rfl⟩ := Additive.ofMul.surjective x
      have hy : y ^ Nat.card ↥(oneUnits Λ) = 1 := pow_card_eq_one'
      exact ofMul_eq_zero.2 hy)
    (fun γ => Additive.ofMul (wPow (χ γ)))
    (hlc.comp fun u => Additive.ofMul (wPow u))
    (fun γ δ => by
      have h : (χ (γ * δ)) ^ Nat.card (IsLocalRing.ResidueField Λ)ˣ =
          (χ γ) ^ Nat.card (IsLocalRing.ResidueField Λ)ˣ *
            (χ δ) ^ Nat.card (IsLocalRing.ResidueField Λ)ˣ := by
        rw [hmul, mul_pow]
      exact congrArg Additive.ofMul (Subtype.ext h))
  have hg := congrFun hc g
  exact Subtype.ext_iff.1 (Additive.ofMul.injective hg)

end K12

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_DetG =====
section

/-!
# S4-FourierC, part 26 (K12): the determinant of a lisse sheaf on `Aⁿ`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtArithB1
  RamanujanPetersson.EtPi1

section Gen

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

/-- `det G`: the determinant character of `π₁(Spec A)` on the generic geometric stalk of a lisse sheaf `G`. -/
def detU (hG : IsLisse Λ G) : Pi1 A K →* Λˣ :=
  (Units.map (LinearMap.det (M := stalk Λ G (genPt A)) (A := Λ))).comp (rhoU A K Λ G hG)

theorem coe_detU (hG : IsLisse Λ G) (g : Pi1 A K) :
    (detU A K Λ G hG g : Λ) = LinearMap.det (EssSurj.fibRep A K G hG g) := rfl

theorem isOpen_ker_detU (hG : IsLisse Λ G) : IsOpen ((detU A K Λ G hG).ker : Set (Pi1 A K)) := by
  refine Subgroup.isOpen_mono (H₁ := (rhoU A K Λ G hG).ker) ?_ (isOpen_ker_rhoU A K Λ G hG)
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  rw [detU, MonoidHom.comp_apply, hg, map_one]

end Gen

/-- A group homomorphism with open kernel is locally constant. -/
theorem isLocallyConstant_of_isOpen_ker {P M : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group M] (f : P →* M) (h : IsOpen (f.ker : Set P)) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨(fun x => g⁻¹ * x) ⁻¹' (f.ker : Set P), h.preimage (continuous_const_mul _), by simp, ?_⟩
  intro x hx
  have hx' : f (g⁻¹ * x) = 1 := hx
  rw [map_mul, map_inv, inv_mul_eq_one] at hx'
  exact hx'.symm

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_InstAn =====
section

/-!
# S4-FourierC, part 25 (InstAn): `π₁(k[T₁, …, Tₙ], FK) ≃ₜ* π₁^geo(𝔽_q[T₁, …, Tₙ], Frac)`

S4-EtPi1Geo's dimension-free comparison `cmp` at `A' = 𝔽_q[T₁, …, Tₙ]`, `AK = k[T₁, …, Tₙ]` (as `MvPolynomial (Fin n)`,
the coordinate ring of `EtFinite.AnP k n`), `k` algebraically closed and algebraic over `𝔽_q`, `FK` any fraction field.
(`EtArithB1.cmpA2` is the same for the iterated polynomial ring `k[X][Y]`.)  Exports **`cmpAn`**.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.FourierC

open MvPolynomial IntermediateField CurveCoh EtPi1Geo

section An

variable (n : ℕ) (Fq k FK : Type) [Field Fq] [Field k] [Algebra Fq k] [Field FK]
  [Algebra (MvPolynomial (Fin n) k) FK] [IsFractionRing (MvPolynomial (Fin n) k) FK]

/-- `Frac 𝔽_q[T₁, …, Tₙ]`. -/
abbrev Fn : Type := FractionRing (MvPolynomial (Fin n) Fq)

/-- `𝔽_q[T] → k[T]` coefficientwise (local use only). -/
abbrev algPKn : Algebra (MvPolynomial (Fin n) Fq) (MvPolynomial (Fin n) k) :=
  (MvPolynomial.map (algebraMap Fq k)).toAlgebra

theorem injective_PFn : Function.Injective
    ((algebraMap (MvPolynomial (Fin n) k) FK).comp (MvPolynomial.map (algebraMap Fq k))) :=
  (IsFractionRing.injective (MvPolynomial (Fin n) k) FK).comp (map_injective _ (algebraMap Fq k).injective)

/-- `𝔽_q[T] → FK` through `k[T]` (local use only). -/
abbrev algPFn : Algebra (MvPolynomial (Fin n) Fq) FK :=
  ((algebraMap (MvPolynomial (Fin n) k) FK).comp (MvPolynomial.map (algebraMap Fq k))).toAlgebra

/-- `Frac 𝔽_q[T] → FK` (local use only). -/
abbrev algRFn : Algebra (Fn n Fq) FK :=
  (IsFractionRing.lift (K := Fn n Fq) (injective_PFn n Fq k FK)).toAlgebra

/-- `k → FK` (local use only). -/
abbrev algKFn : Algebra k FK := ((algebraMap (MvPolynomial (Fin n) k) FK).comp C).toAlgebra

theorem algRFn_alg (a : MvPolynomial (Fin n) Fq) : letI := algRFn n Fq k FK
    algebraMap (Fn n Fq) FK (algebraMap (MvPolynomial (Fin n) Fq) (Fn n Fq) a) =
      algebraMap (MvPolynomial (Fin n) k) FK (MvPolynomial.map (algebraMap Fq k) a) := by
  letI := algRFn n Fq k FK
  exact IsFractionRing.lift_algebraMap _ a

theorem tower_PRFn : letI := algRFn n Fq k FK; letI := algPFn n Fq k FK
    IsScalarTower (MvPolynomial (Fin n) Fq) (Fn n Fq) FK := by
  letI := algRFn n Fq k FK; letI := algPFn n Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun a =>
    (IsFractionRing.lift_algebraMap (K := Fn n Fq) (injective_PFn n Fq k FK) a).symm

omit [IsFractionRing (MvPolynomial (Fin n) k) FK] in
theorem tower_PKFn : letI := algPKn n Fq k; letI := algPFn n Fq k FK
    IsScalarTower (MvPolynomial (Fin n) Fq) (MvPolynomial (Fin n) k) FK := by
  letI := algPKn n Fq k; letI := algPFn n Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- `FK = Frac 𝔽_q[T] (k)`. -/
theorem mem_adjoin_An (y : FK) : letI := algRFn n Fq k FK; letI := algKFn n k FK
    y ∈ adjoin (Fn n Fq) (Set.range (algebraMap k FK)) := by
  letI := algRFn n Fq k FK; letI := algKFn n k FK
  have hX : ∀ i, algebraMap (MvPolynomial (Fin n) k) FK (X i) ∈
      adjoin (Fn n Fq) (Set.range (algebraMap k FK)) := by
    intro i
    have h := algRFn_alg n Fq k FK (X i)
    rw [map_X] at h
    rw [← h]
    exact IntermediateField.algebraMap_mem _ _
  have hpoly : ∀ f : MvPolynomial (Fin n) k, algebraMap (MvPolynomial (Fin n) k) FK f ∈
      adjoin (Fn n Fq) (Set.range (algebraMap k FK)) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C a => exact subset_adjoin _ _ ⟨a, rfl⟩
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f i hf => rw [map_mul]; exact mul_mem hf (hX i)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) k) y
  exact div_mem (hpoly a) (hpoly b)

variable (p : ℕ) [Fact p.Prime] [Finite Fq] [CharP Fq p]

omit [Fact p.Prime] [Finite Fq] in
theorem charP_Fn : CharP (Fn n Fq) p :=
  charP_of_injective_ringHom (f := (algebraMap (MvPolynomial (Fin n) Fq) (Fn n Fq)).comp C)
    ((IsFractionRing.injective (MvPolynomial (Fin n) Fq) (Fn n Fq)).comp (C_injective _ _)) p

omit [Fact p.Prime] in
theorem hgen_An [Algebra.IsAlgebraic Fq k] : letI := algRFn n Fq k FK
    ∀ c : FK, c ∈ adjoin (Fn n Fq) {x : FK | IsConst p x} := by
  letI := algRFn n Fq k FK; letI := algKFn n k FK
  exact hgen_of p (Fn n Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_An n Fq k FK)

include p in
theorem isAlgebraic_An [Algebra.IsAlgebraic Fq k] : letI := algRFn n Fq k FK
    Algebra.IsAlgebraic (Fn n Fq) FK := by
  letI := algRFn n Fq k FK; letI := algKFn n k FK
  exact isAlgebraic_of p (Fn n Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_An n Fq k FK)

omit [IsFractionRing (MvPolynomial (Fin n) k) FK] [Fact p.Prime] [Finite Fq] [CharP Fq p] in
theorem isIntegral_An [Algebra.IsAlgebraic Fq k] : letI := algPKn n Fq k
    Algebra.IsIntegral (MvPolynomial (Fin n) Fq) (MvPolynomial (Fin n) k) := by
  letI := algPKn n Fq k
  refine ⟨fun f => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨P, hP, h0⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := Fq) a).isIntegral
    refine ⟨P.map C, hP.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (MvPolynomial (Fin n) Fq) (MvPolynomial (Fin n) k)).comp C =
        (C : k →+* MvPolynomial (Fin n) k).comp (algebraMap Fq k) := by
      ext a
      exact congrArg _ (map_C (algebraMap Fq k) a)
    rw [hc, ← Polynomial.hom_eval₂, h0, map_zero]
  | add f g hf hg => exact hf.add hg
  | mul_X f i hf =>
    refine hf.mul ?_
    have h : (X i : MvPolynomial (Fin n) k) =
        algebraMap (MvPolynomial (Fin n) Fq) (MvPolynomial (Fin n) k) (X i) :=
      (map_X (algebraMap Fq k) i).symm
    rw [h]
    exact isIntegral_algebraMap

include n k in
omit [IsFractionRing (MvPolynomial (Fin n) k) FK] in
theorem hcl_An [IsAlgClosed k] :
    ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x :=
  letI := algKFn n k FK
  hcl_of_isAlgClosed p FK k

end An

section CmpAn

variable (n p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra (MvPolynomial (Fin n) k) FK]
  [IsFractionRing (MvPolynomial (Fin n) k) FK]

/-- **PI1-CMP for `Aⁿ`**: `π₁(k[T₁, …, Tₙ], FK) ≃ₜ* π₁^geo(𝔽_q[T₁, …, Tₙ], Frac)`. -/
def cmpAn : Pi1 (MvPolynomial (Fin n) k) FK ≃ₜ*
    pi1geo (MvPolynomial (Fin n) Fq) (Fn n Fq) (Fintype.card Fq) :=
  letI := algPKn n Fq k; letI := algPFn n Fq k FK; letI := algRFn n Fq k FK
  haveI := tower_PRFn n Fq k FK; haveI := tower_PKFn n Fq k FK
  haveI := charP_Fn n Fq p; haveI := isAlgebraic_An n Fq k FK p; haveI := isIntegral_An n Fq k
  EtPi1Geo.cmp p (MvPolynomial (Fin n) Fq) (Fn n Fq) FK (MvPolynomial (Fin n) k) (Fintype.card Fq)
    (hgen_An n Fq k FK p) (hq_A1 Fq p) (hcl_An n k FK p)

end CmpAn

end RamanujanPetersson.FourierC

end

end

-- ===== S4.Def_RP_FourierC_DetAn =====
section

/-!
# S4-FourierC, part 27 (K12): `det G₁` is geometrically of finite order (Katz p. 27)

* **`detU_pow_eq_one`**: for a finite local `Λ` of residue characteristic `l ≠ p` and any lisse `Λ`-sheaf `G` on
  `𝔸ⁿ ⊗ 𝔽̄`, the determinant character `detU : π₁(𝔸ⁿ ⊗ 𝔽̄) → Λˣ` satisfies `(det G) ^ #k_Λˣ = 1`.  The exponent does
  not depend on the level `l ^ m`.
* **`detU_auxR_pow_eq_one`**: the case of `G₁ = auxR F N e 1` on `𝔸²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.FourierC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtFinite
  RamanujanPetersson.EtCompact RamanujanPetersson.AuxSheaf RamanujanPetersson.EtPi1 RamanujanPetersson.CurveCoh

section An

variable (n p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra (MvPolynomial (Fin n) k) FK]
  [IsFractionRing (MvPolynomial (Fin n) k) FK]
  (Λ : Type) [CommRing Λ] [Finite Λ] [IsLocalRing Λ] (l m : ℕ) [Fact l.Prime]

include p Fq in
/-- **K12 for characters of `π₁(𝔸ⁿ ⊗ k)`**: `χ ^ #k_Λˣ = 1` for every homomorphism `χ : π₁(𝔸ⁿ ⊗ k) → Λˣ` with open
kernel. -/
theorem pi1_char_pow_eq_one (hlp : l ≠ p) (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (χ : Pi1 (MvPolynomial (Fin n) k) FK →* Λˣ)
    (hχ : IsOpen (χ.ker : Set (Pi1 (MvPolynomial (Fin n) k) FK))) (g : Pi1 (MvPolynomial (Fin n) k) FK) :
    χ g ^ Nat.card (IsLocalRing.ResidueField Λ)ˣ = 1 := by
  obtain ⟨e, he, hq⟩ := EtPi1Geo.hq_A1 Fq p
  have hchar := charP_Fn n Fq p
  let E := cmpAn n p Fq k FK
  have hE : IsLocallyConstant fun γ => χ (E.symm γ) :=
    (isLocallyConstant_of_isOpen_ker χ hχ).comp_continuous E.symm.continuous
  have key : ∀ (q : ℕ) (_ : q = p ^ e) (χ' : pi1geo (MvPolynomial (Fin n) Fq) (Fn n Fq) q → Λˣ)
      (_ : IsLocallyConstant χ') (_ : ∀ g h, χ' (g * h) = χ' g * χ' h)
      (γ : pi1geo (MvPolynomial (Fin n) Fq) (Fn n Fq) q),
      χ' γ ^ Nat.card (IsLocalRing.ResidueField Λ)ˣ = 1 := by
    rintro q rfl χ' h1 h2 γ
    exact char_pow_card_residueUnits_eq_one (F := Fq) he hlp hΛ' χ' h1 h2 γ
  have h := key _ hq (fun γ => χ (E.symm γ)) hE (fun a b => by
    show χ (E.symm (a * b)) = _
    rw [map_mul, map_mul]) (E g)
  rwa [ContinuousMulEquiv.symm_apply_apply] at h

include p Fq in
/-- **K12 for sheaves**: the determinant of a lisse `Λ`-sheaf on `𝔸ⁿ ⊗ k` is of finite order, with the exponent
`#k_Λˣ` independent of the level. -/
theorem detU_pow_eq_one (hlp : l ≠ p) (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (G : EtSh Λ (AnP k n)) (hG : IsLisse Λ G)
    (g : Pi1 (MvPolynomial (Fin n) k) FK) :
    detU (MvPolynomial (Fin n) k) FK Λ G hG g ^ Nat.card (IsLocalRing.ResidueField Λ)ˣ = 1 :=
  pi1_char_pow_eq_one n p Fq k FK Λ l m hlp hΛ' _ (isOpen_ker_detU _ FK Λ G hG) g

end An

section Aux

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK]
  [IsFractionRing (MvPolynomial (Fin 2) K) FK] (Λ : Type) [CommRing Λ] [Finite Λ] [IsLocalRing Λ]
  (ψ : AddChar Fq Λ) (p : ℕ) [Fact p.Prime] [CharP Fq p] (l : ℕ) [Fact l.Prime] (m : ℕ)

include p in
/-- **`det G₁` is geometrically of finite order (Katz p. 27)**: `(det G₁) ^ #k_Λˣ = 1` on `π₁(𝔸² ⊗ K)`. -/
theorem detU_auxR_pow_eq_one (hlp : l ≠ p) (hΛ' : ((l ^ m : ℕ) : Λ) = 0) (F : EtSh Λ (A1 K)) (N e : ℕ)
    (hG : IsLisse Λ (auxR Fq K Λ ψ F N e 1)) (g : Pi1 (MvPolynomial (Fin 2) K) FK) :
    detU (MvPolynomial (Fin 2) K) FK Λ (auxR Fq K Λ ψ F N e 1) hG g ^
      Nat.card (IsLocalRing.ResidueField Λ)ˣ = 1 :=
  detU_pow_eq_one 2 p Fq K FK Λ l m hlp hΛ' _ hG g

end Aux

end RamanujanPetersson.FourierC

end

end


