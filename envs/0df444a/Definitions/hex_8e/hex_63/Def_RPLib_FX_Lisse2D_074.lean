-- Prove2me | Definitions.hex_8e.hex_63.Def_RPLib_FX_Lisse2D_074
-- name    : RPLib_FX_Lisse2D_074
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:36:13.964029+00:00
-- url     : https://prove2.me/theorems/8e636238-47f1-5fe2-b951-43c77652bf60
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 074
-- statement:
--   File 074 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
--   * `S3.Places_C`: 8. Functions without poles are constants
--   * `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
--   * `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
--   * `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_fa.hex_1b.Def_RPLib_FX_Lisse2D_068
import Definitions.hex_ed.hex_e1.Def_RPLib_FX_Lisse2D_069
import Definitions.hex_2f.hex_f0.Def_RPLib_FX_Lisse2D_070

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 074

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S3.Places_B`: 4. Function fields over `Fq`: the two rings of places
* `S3.Places_C`: 8. Functions without poles are constants
* `S3.SB_GalA`: S3-ZetaSB, E2b: the Galois action on `Rfin` and the twisted point bound
* `S3.SB_GalC`: S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field
* `S3.SB_Upper`: S3-ZetaSB, D1: the Galois-twist upper bound
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
-/

set_option autoImplicit false

-- ===== S3.Places_B =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 4. Function fields over `Fq`: the two rings of places -/

section FunctionFieldSetup

/-! ### Norm bridge -/

end FunctionFieldSetup

/-! ## 5. Places, divisors, principal divisors -/

section Divisors

end Divisors

/-! ## 6. The full constant field -/

section ConstantField

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- Constants are regular at the finite places. -/
def constToRfin : constField Fq F →ₐ[Fq] Rfin Fq F where
  toFun c := ⟨(c : F), (isIntegral_of_mem_constField Fq F c).tower_top⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Constants are regular at the infinite places. -/
def constToRinf : constField Fq F →ₐ[Fq] Rinf Fq F where
  toFun c := ⟨(c : F), (isIntegral_of_mem_constField Fq F c).tower_top⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem finrank_constField_dvd (P : Place Fq F) : finrank Fq (constField Fq F) ∣ P.deg := by
  rcases P with P | P
  · haveI := P.isMaximal
    exact (moduleFinite_of_algHom Fq (constToRfin Fq F) P.asIdeal).2
  · haveI := P.isMaximal
    exact (moduleFinite_of_algHom Fq (constToRinf Fq F) P.asIdeal).2

instance finiteDimensional_constField : FiniteDimensional Fq (constField Fq F) := by
  obtain ⟨P⟩ := nonempty_infPlace Fq F
  have := P.isMaximal
  exact (moduleFinite_of_algHom Fq (constToRinf Fq F) P.asIdeal).1

/-- A place of degree one forces the full constant field to be `Fq`. -/
theorem constField_eq_bot_of_deg_one {P : Place Fq F} (h : P.deg = 1) : constField Fq F = ⊥ :=
  IntermediateField.finrank_eq_one_iff.mp (Nat.dvd_one.mp (h ▸ finrank_constField_dvd Fq F P))

end ConstantField

/-! ## 7. Places of bounded degree; points with values in finite extensions of `Fq` -/

section FiniteFields

variable (Fq : Type*) [Field Fq] [Fintype Fq]

theorem pow_card_pow_eq {K : Type*} [Field K] [Fintype K] (x : K) (k : ℕ) :
    x ^ (Fintype.card K ^ k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]

/-- A finite field of degree `d` over `Fq` has `d` embeddings into one of degree divisible by `d`. -/
theorem card_algHom_of_dvd {K L : Type*} [Field K] [Field L] [Algebra Fq K] [Algebra Fq L]
    [Finite K] [Finite L] (h : finrank Fq K ∣ finrank Fq L) : Nat.card (K →ₐ[Fq] L) = finrank Fq K := by
  have : Fintype K := Fintype.ofFinite K
  have : Fintype L := Fintype.ofFinite L
  have : Module.Finite Fq K := Module.Finite.of_finite
  obtain ⟨k, hk⟩ := h
  have hcard : Fintype.card L = Fintype.card K ^ k := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := Fq) (V := L), Module.natCard_eq_pow_finrank (K := Fq) (V := K), hk,
      pow_mul]
  have hL1 : 1 < Fintype.card L := Fintype.one_lt_card
  have hsplit : (X ^ Fintype.card L - X : L[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, FiniteField.X_pow_card_sub_X_natDegree_eq L hL1]
    exact Finset.card_univ
  have hspl : ∀ x : K, (map (algebraMap Fq L) (minpoly Fq x)).Splits := by
    intro x
    apply Splits.of_dvd hsplit (FiniteField.X_pow_card_sub_X_ne_zero L hL1)
    have hd : minpoly Fq x ∣ (X ^ Fintype.card L - X : Fq[X]) := by
      apply minpoly.dvd
      rw [map_sub, map_pow, aeval_X, hcard, pow_card_pow_eq, sub_self]
    simpa using Polynomial.map_dvd (algebraMap Fq L) hd
  rw [← AlgHom.card_of_splits Fq K L hspl]
  exact Nat.card_eq_fintype_card

end FiniteFields

section PointCount

end PointCount

section FunctionFieldCount

end FunctionFieldCount

end RamanujanPetersson.Places

end

end

-- ===== S3.Places_C =====
section

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Polynomial IsDedekindDomain Module

namespace RamanujanPetersson.Places

/-! ## 8. Functions without poles are constants -/

section Valuation

end Valuation

section NoPoles

variable (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable (F : Type*) [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- Constants have no poles. -/
theorem ord_nonneg_of_mem_constField {f : F} (hf : f ∈ constField Fq F) (P : Place Fq F) :
    0 ≤ P.ord f := by
  rcases P with P | P
  · show 0 ≤ -WithZero.log (P.valuation F f)
    exact neg_log_nonneg_algebraMap (K := F) P (constToRfin Fq F ⟨f, hf⟩)
  · show 0 ≤ -WithZero.log (P.valuation F f)
    exact neg_log_nonneg_algebraMap (K := F) P (constToRinf Fq F ⟨f, hf⟩)

end NoPoles

/-! ## 9. Degree-one places of a constant field extension -/

section ConstantFieldExtension

end ConstantFieldExtension

end RamanujanPetersson.Places

end

end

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

/-- If `ℓ0 ∣ m`, a twisted Frobenius point forces `g` to fix the constant field. -/
theorem fix_const_of_twist {m : ℕ} (hm : Module.finrank Fq (Places.constField Fq E) ∣ m)
    (g : E ≃ₐ[RatFunc Fq] E) (φ : L →ₐ[Fq] L) (hφ : ∀ x, φ x = x ^ (Fintype.card Fq ^ m))
    (y : Places.Rfin Fq E →ₐ[Fq] L) (hy : twist y g = φ.comp y) (c : Places.constField Fq E) :
    g (c : E) = c := by
  classical
  have hgc : IsIntegral Fq (g (c : E)) := by
    have hc := Places.isIntegral_of_mem_constField Fq E c
    exact hc.map ((g : E →ₐ[RatFunc Fq] E).restrictScalars Fq)
  let gc : Places.constField Fq E := ⟨g c, mem_algebraicClosure_iff.mpr hgc.isAlgebraic⟩
  let ψ : Places.constField Fq E →ₐ[Fq] L := y.comp (Places.constToRfin Fq E)
  have hconst : ∀ x : Places.constField Fq E, x ^ (Fintype.card Fq ^ m) = x := by
    intro x
    have : Finite (Places.constField Fq E) := Module.finite_of_finite Fq
    let _ : Fintype (Places.constField Fq E) := Fintype.ofFinite _
    obtain ⟨j, hj⟩ := hm
    have hcard : Fintype.card (Places.constField Fq E) =
        Fintype.card Fq ^ Module.finrank Fq (Places.constField Fq E) := Module.card_eq_pow_finrank
    rw [hj, pow_mul, ← hcard]
    exact Places.pow_card_pow_eq x j
  have hψ : ψ gc = ψ c := by
    have h1 : Places.constToRfin Fq E gc = g • Places.constToRfin Fq E c := Subtype.ext rfl
    change y (Places.constToRfin Fq E gc) = y (Places.constToRfin Fq E c)
    rw [h1, ← twist_apply, hy, AlgHom.comp_apply, hφ, ← map_pow, ← map_pow, hconst]
  have := ψ.toRingHom.injective hψ
  exact congrArg Subtype.val this

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_GalC =====
section

/-!
# S3-ZetaSB, E2b part C: the Galois-twist lower bound for a Galois function field

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`, group `G`, `Hs = Gal(E/F)` as the fixing subgroup of `ι F`):
* `constRes : G →* Aut(k'/Fq)` (restriction to the constant field `k'` of `E`) has range of size `ℓ0 = [k' : Fq]`
  (`card_gal_eq : |G| = ℓ0 |ker|`), and `|Hs| ≤ ℓ0 |Hs ⊓ ker|`;
* the `F`-side count `Σ_{h ∈ Hs} N(h) ≤ |Hs| · N_m(F)` and the `K`-side count `|G| q ^ m ≤ Σ_{g ∈ G} N(g)`;
* `lower_bound_core`: `q ^ m ≤ N_m(F) + |G| (2 g_E + 1) q ^ (m/2)` when `q ^ m = Q0 ^ 2` is large and `E` has a
  place of degree `ℓ0`.
-/

set_option autoImplicit false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]

instance finite_constField : Finite (Places.constField Fq E) := Module.finite_of_finite Fq

variable (Fq E) in
/-- Restriction of `Gal(E/K)` to the constant field `k'` of `E`. -/
noncomputable def constRes :
    (E ≃ₐ[RatFunc Fq] E) →* (Places.constField Fq E ≃ₐ[Fq] Places.constField Fq E) :=
  (AlgEquiv.restrictNormalHom (Places.constField Fq E)).comp (AlgEquiv.restrictScalarsHom Fq)

theorem constRes_apply (g : E ≃ₐ[RatFunc Fq] E) (c : Places.constField Fq E) :
    ((constRes Fq E g c : Places.constField Fq E) : E) = g c := by
  change ((AlgEquiv.restrictNormalHom (Places.constField Fq E) (AlgEquiv.restrictScalarsHom Fq g) c :
    Places.constField Fq E) : E) = g c
  rw [AlgEquiv.restrictNormalHom_apply]
  rfl

theorem mem_ker_constRes (g : E ≃ₐ[RatFunc Fq] E) :
    g ∈ (constRes Fq E).ker ↔ ∀ c : Places.constField Fq E, g (c : E) = c := by
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff]
  refine forall_congr' fun c => ?_
  rw [AlgEquiv.one_apply, ← constRes_apply, Subtype.ext_iff]

theorem fixedField_range_constRes [IsGalois (RatFunc Fq) E] :
    IntermediateField.fixedField (constRes Fq E).range = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [IntermediateField.mem_fixedField_iff] at hc
  have hfix : ∀ g : E ≃ₐ[RatFunc Fq] E, g (c : E) = c := fun g => by
    have := hc (constRes Fq E g) ⟨g, rfl⟩
    rw [← constRes_apply, this]
  have hmem : (c : E) ∈ (⊥ : IntermediateField (RatFunc Fq) E) := by
    rw [← IsGalois.fixedField_fixingSubgroup (⊥ : IntermediateField (RatFunc Fq) E)]
    exact fun g => hfix g
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hmem
  have hint : IsIntegral Fq r := by
    have h2 : IsIntegral Fq (c : E) := Places.isIntegral_of_mem_constField Fq E c
    rw [← hr] at h2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom Fq (RatFunc Fq) E)
      (algebraMap (RatFunc Fq) E).injective).mp h2
  obtain ⟨a, ha⟩ := ratFunc_eq_of_isIntegral hint
  rw [IntermediateField.mem_bot]
  refine ⟨a, Subtype.ext ?_⟩
  rw [← hr, ← ha, ← IsScalarTower.algebraMap_apply Fq (RatFunc Fq) E]
  rfl

theorem card_range_constRes [IsGalois (RatFunc Fq) E] :
    Nat.card (constRes Fq E).range = finrank Fq (Places.constField Fq E) := by
  have h1 : finrank Fq (IntermediateField.fixedField (constRes Fq E).range) = 1 :=
    IntermediateField.finrank_eq_one_iff.mpr fixedField_range_constRes
  rw [← IntermediateField.finrank_fixedField_eq_card, ← Module.finrank_mul_finrank Fq
    (IntermediateField.fixedField (constRes Fq E).range) (Places.constField Fq E), h1, one_mul]

/-- `|G| = ℓ0 · |ker constRes|`. -/
theorem card_gal_eq [IsGalois (RatFunc Fq) E] :
    Nat.card (E ≃ₐ[RatFunc Fq] E) = finrank Fq (Places.constField Fq E) * Nat.card (constRes Fq E).ker := by
  rw [← Subgroup.card_mul_index (constRes Fq E).ker, Subgroup.index_ker, card_range_constRes, mul_comm]

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S3.SB_Upper =====
section

/-!
# S3-ZetaSB, D1: the Galois-twist upper bound

For `F ⊆ E` with `E / K` Galois (`K = RatFunc Fq`) and `F` with full constant field `Fq`:
* `exists_lift_tower` (U1): Frobenius-fixed points of `R` lift to `S` for a tower `R0 → R → S` with `S` free of
  finite rank over `R0`;
* `piInfR_mem`, `Cinf` (U2): every place over `x = ∞` contains `1/x`, so these places are finite in number;
  `Cinf` is the sum of their degrees;
* `numPoints_le_fixed_add` (U3): `N_m(F) ≤ #{w : Rfin F → L, Frob^m-fixed} + Cinf`;
* `card_Hs_eq` (U4): `|Gal(E/F)| = ℓ0 · |Gal(E/F) ⊓ ker constRes|`;
* `sum_twisted_H_eq` (U5): `Σ_{h ∈ Gal(E/F)} N(h) = |Gal(E/F)| · #{w fixed}`;
* `upper_bound_core` (U6): `N_m(F) ≤ q ^ m + (2 g_E + 1) q ^ (m/2) + Cinf`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.ZetaSB

open RR

section Generic

end Generic

section FF

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)]
variable {E : Type*} [Field E] [Algebra Fq E] [Algebra Fq[X] E] [Algebra (RatFunc Fq) E]
  [IsScalarTower Fq[X] (RatFunc Fq) E] [IsScalarTower Fq Fq[X] E] [FunctionField Fq E]
  [Algebra.IsSeparable (RatFunc Fq) E]
variable {F : Type*} [Field F] [Algebra Fq F] [Algebra Fq[X] F] [Algebra (RatFunc Fq) F]
  [IsScalarTower Fq[X] (RatFunc Fq) F] [IsScalarTower Fq Fq[X] F] [FunctionField Fq F]
  [Algebra.IsSeparable (RatFunc Fq) F]

/-- (U4) If `F` has full constant field, `Gal(E/F)` maps onto `Aut(k'/Fq)`, so
`|Gal(E/F)| = ℓ0 · |Gal(E/F) ⊓ ker constRes|`. -/
theorem card_Hs_eq [IsGalois (RatFunc Fq) E] (hk : Places.constField Fq F = ⊥) (ι : F →ₐ[RatFunc Fq] E) :
    Nat.card ι.fieldRange.fixingSubgroup = finrank Fq (Places.constField Fq E) *
      Nat.card (ι.fieldRange.fixingSubgroup ⊓ (constRes Fq E).ker : Subgroup (E ≃ₐ[RatFunc Fq] E)) := by
  set Hs := ι.fieldRange.fixingSubgroup with hHs
  let ρ' := (constRes Fq E).comp Hs.subtype
  have h1 : Nat.card ρ'.ker * Nat.card ρ'.range = Nat.card Hs := by
    rw [← Subgroup.index_ker]; exact Subgroup.card_mul_index _
  have h3 : Nat.card ρ'.ker = Nat.card (Hs ⊓ (constRes Fq E).ker : Subgroup (E ≃ₐ[RatFunc Fq] E)) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, Subgroup.mem_inf.mpr ⟨x.1.2, MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp x.2)⟩⟩
        invFun := fun x => ⟨⟨x.1, (Subgroup.mem_inf.mp x.2).1⟩,
          MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp (Subgroup.mem_inf.mp x.2).2)⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
  have hfix : IntermediateField.fixedField ρ'.range = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [IntermediateField.mem_fixedField_iff] at hc
    have hfixc : ∀ h ∈ Hs, h (c : E) = c := fun h hh => by
      have := hc (ρ' ⟨h, hh⟩) ⟨⟨h, hh⟩, rfl⟩
      rw [← constRes_apply]
      exact congrArg Subtype.val this
    have hmem : (c : E) ∈ ι.fieldRange := by
      rw [← IsGalois.fixedField_fixingSubgroup ι.fieldRange]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr hfixc
    obtain ⟨a, ha⟩ := ι.mem_fieldRange.mp hmem
    have hint : IsIntegral Fq a := by
      have h2 : IsIntegral Fq (c : E) := Places.isIntegral_of_mem_constField Fq E c
      rw [← ha] at h2
      exact (isIntegral_algHom_iff (ι.restrictScalars Fq) (ι : F →+* E).injective).mp h2
    have ha' : a ∈ Places.constField Fq F := hint
    rw [hk] at ha'
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp ha'
    rw [IntermediateField.mem_bot]
    refine ⟨x, Subtype.ext ?_⟩
    rw [← ha, ← hx]
    exact ((ι.restrictScalars Fq).commutes x).symm
  have hrange : Nat.card ρ'.range = finrank Fq (Places.constField Fq E) := by
    have h1 : finrank Fq (IntermediateField.fixedField ρ'.range) = 1 :=
      IntermediateField.finrank_eq_one_iff.mpr hfix
    rw [← IntermediateField.finrank_fixedField_eq_card, ← Module.finrank_mul_finrank Fq
      (IntermediateField.fixedField ρ'.range) (Places.constField Fq E), h1, one_mul]
  rw [← h1, h3, hrange, mul_comm]

end FF

end RamanujanPetersson.ZetaSB


end

-- ===== S4.Def_RP_EtCompact_GenFld =====
section

/-!
# S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`

* `chainSep j' i η : Ω_{j' η} ≃ Ω_{i η}` with `chainGal_apply` (`chainGal σ = chainSep ∘ σ ∘ chainSep⁻¹`, rfl);
  `trSep`, `trGal_apply` (the same at arbitrary points);
* on `P¹` (`j : Spec A ⟶ P¹` open, `s : P¹`): `sepP1 j s`, `thetaP1_apply`; `phiP1 j s : Ω_genS(A¹) ≃ Ω_{η, A}`
  (`SpInv.sepE` then `sepP1`) with **`thetaP1_conj`** (`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`);
* `phiP1_mem_bot`: `Φ(k[X]) ⊆ κ(η_A)` (fixed by `Gal(Ω/κ(η))`, infinite Galois theory), hence the **base map**
  `iotaP1 j s : k[X] →+* κ(η_A)` with **`iotaP1_spec`**: `algebraMap κ Ω (ι a) = Φ (algebraMap k[X] Ω_genS a)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.GenFld

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenTr

universe u

section Chain

end Chain

section Tr

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- **`θ_s σ = Φ ∘ conj σ ∘ Φ⁻¹`.** -/
theorem thetaP1_conj (σ : Gal (GenBr.genPt (Polynomial k))) (y : SeparableClosure (GenBr.genField A)) :
    thetaP1 j s σ y = phiP1 j s (conj (Polynomial k) σ ((phiP1 j s).symm y)) := by
  rw [thetaP1_apply]
  show _ = sepP1 j s ((sepE (Polynomial k)).symm (sepE (Polynomial k) (σ ((sepE (Polynomial k)).symm
    (sepE (Polynomial k) ((sepP1 j s).symm y))))))
  rw [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]

theorem phiP1_fixed (τ : Gal (GenBr.genPt A)) (a : Polynomial k) :
    τ (phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a)) =
      phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) := by
  obtain ⟨σ, rfl⟩ := (thetaP1 j s).surjective τ
  rw [thetaP1_conj, RingEquiv.symm_apply_apply, AlgEquiv.commutes]

end P1

end RamanujanPetersson.EtCompact.GenFld

end

end

-- ===== S4.Def_RP_EtCompact_Inert =====
section

/-!
# S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`

Generic part (any `k[X]`-algebra structures on `κ(η_A)`, `K`, `K_U`, `Ω_η` with `Φ` `k[X]`-linear, `hΦ`):
`phiA`, `phiB` (`Φ` on integral closures), `PPq = Φ(𝔓)` (prime), **`stab_iff`** (`σ ∈ II ↔ θ_s σ • 𝔓' = 𝔓'`),
`PPq_res` (`B/𝔓'` is the image of `k[X]`), `chartPrime = 𝔓' ∩ proChart A K k[X]` and **`map_II_eq`**
(`genToPi1 (θ_s (II)) = I(P_s)`, via `InGal.toPi1_mem_inertia` and `InGal.exists_lift_stab`).
`invH_genToPi1`: `Gal`-invariants are `fibRep`-invariants of the image.
On `P¹` with the base map `iotaP1 j s`: **`inertP1 K j s : Subgroup (Pi1 A K)`**, `map_II_eq_inertP1`, and
**`stalkEquivInert K j G hG s hs : (j_* G)_s̄ ≃ₗ[Λ] invH (fibRep A K G hG) (inertP1 K j s)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact.Inert

open scoped Pointwise

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Gen

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

theorem phiB_symm_smul (σ : Gal (GenBr.genPt (Polynomial k)))
    (b : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :
    (phiB j s hΦ).symm (thetaP1 j s σ • b) = galB (conj (Polynomial k) σ) ((phiB j s hΦ).symm b) := by
  apply Subtype.ext
  show (phiP1 j s).symm (thetaP1 j s σ (b : SeparableClosure (GenBr.genField A))) =
    conj (Polynomial k) σ ((phiP1 j s).symm (b : SeparableClosure (GenBr.genField A)))
  rw [thetaP1_conj, RingEquiv.symm_apply_apply]

/-- **`σ ∈ II` iff `θ_s σ` stabilizes `𝔓'`.** -/
theorem stab_iff (σ : Gal (GenBr.genPt (Polynomial k))) :
    thetaP1 j s σ • PPq j s hΦ = PPq j s hΦ ↔ σ ∈ II (Polynomial k) (p1Pt k s) := by
  rw [mem_II]
  constructor
  · intro h b0
    have e := phiB_symm_smul j s hΦ σ (phiB j s hΦ b0)
    rw [AlgEquiv.symm_apply_apply] at e
    rw [← e, ← mem_PPq, ← h, Ideal.smul_mem_pointwise_smul_iff, mem_PPq, AlgEquiv.symm_apply_apply]
  · intro h
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have e := phiB_symm_smul j s hΦ σ ((thetaP1 j s σ)⁻¹ • x)
    rw [smul_inv_smul] at e
    rw [mem_PPq, mem_PPq, e, h]

/-- **The image of `II` in `π₁` is the inertia group of `P_s`.** -/
theorem map_II_eq (hs : IsClosed ({s} : Set (P1 k))) :
    ((II (Polynomial k) (p1Pt k s)).map
      (thetaP1 j s : Gal (GenBr.genPt (Polynomial k)) →* Gal (GenBr.genPt A))).map (GenBr.genToPi1 A K) =
      (chartPrime K j s hΦ).inertia (Pi1 A K) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact InGal.toPi1_mem_inertia A K (SeparableClosure (GenBr.genField A)) (GenBr.genField A) (Polynomial k)
      (PPq j s hΦ) (thetaP1 j s σ) ((stab_iff j s hΦ σ).2 hσ) (PPq_res j s hΦ hs)
  · intro g hg
    have hst : g • chartPrime K j s hΦ = chartPrime K j s hΦ :=
      Ideal.inertia_le_stabilizer (M := Pi1 A K) (chartPrime K j s hΦ) hg
    obtain ⟨τ, hτ, rfl⟩ := InGal.exists_lift_stab A K (SeparableClosure (GenBr.genField A)) (GenBr.genField A)
      (Polynomial k) (GenBr.fracIso A K).surjective (PPq j s hΦ) g hst
    refine ⟨τ, ⟨(thetaP1 j s).symm τ, (stab_iff j s hΦ _).1 ?_, ?_⟩, rfl⟩
    · rw [MulEquiv.apply_symm_apply]
      exact hτ
    · exact MulEquiv.apply_symm_apply _ _

end Gen

section Rep

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

end

end


