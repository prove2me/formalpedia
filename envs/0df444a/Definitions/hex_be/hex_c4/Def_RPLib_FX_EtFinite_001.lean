-- Prove2me | Definitions.hex_be.hex_c4.Def_RPLib_FX_EtFinite_001
-- name    : RPLib_FX_EtFinite_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T03:51:44.603029+00:00
-- url     : https://prove2.me/theorems/bec41436-ebb7-58f4-95e1-b2f50cd5d538
-- title:
--   Lisse criteria for étale sheaves on affine space and curves, library file 001
-- statement:
--   File 001 of the library for lisse criteria of étale sheaves on affine space and curves: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Supp`: S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)
--   * `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
--   * `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
--   * `S4.Def_RP_JacDivisors_R`: S4-JacDivisors R (O10, algebra part): étale over a regular ring is regular
--   * `S4.Def_RP_JacDivisors_A`: S4-JacDivisors A (O1): first facts on regular local rings
--   * `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
--   * `S4.Def_RP_ThetaCube_SmPP`: S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial
--   * `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
--   * `S4.Def_RP_EtFinite_LC`: S4-EtFinite, part LC: a lisse criterion from closed points and purity (D1 step T1a)
--   * `S4.Def_RP_EtFinite_LLift`: S4-EtFinite, part LLift: finitely many stalk elements are germs over one etale neighbourhood (D1 step T1b (i))
--   * `S4.Def_RP_EtFinite_LGerm`: S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))
--   * `S4.Def_RP_EtFinite_LAsm`: S4-EtFinite, part LAsm: the lisse criterion from purity and closed stalks (D1 step T1b)
--   * `S4.Def_RP_EtFinite_LRel`: S4-EtFinite, part LRel: stalks along a locally closed subset are detected at its closed points
--   * `S4.Def_RP_EtFinite_PurN`: S4-EtFinite, part PurN: purity from the absence of thin sections (D1 step T2, formal part)
--   * `S4.Def_RP_EtFinite_LocIrr`: S4-EtFinite, part LocIrr: smooth schemes over a field are etale-locally irreducible (R27 item (1))
--   * `S4.Def_RP_EtFinite_LocIrrA1`: S4-EtFinite, part LocIrrA1: `EtLocIrr` for `A^n_K`, `A^1_K`, `P^1_K` and their etale schemes (R27 item (1))
--   * `S4.Def_RP_EtFinite_PtGen`: S4-EtFinite, part PtGen: thin supports lie over closed points (R27 item (2), topological part)
--   * `S4.Def_RP_EtFinite_PtDesc`: S4-EtFinite, part PtDesc: thin sections descend to point sections (R27 item (2), descent)
--   * `S4.Def_RP_EtFinite_PtHc0`: S4-EtFinite, part PtHc0: the predicate `HcZero` and point sections in the boundary sequence
--   * `S4.Def_RP_EtFinite_SlLine`: S4-EtFinite, part SlLine: parametrised lines in `A^n` (R27 (3) SLICE-SURF, algebra half)
--   * `S4.Def_RP_EtFinite_Slice`: S4-EtFinite, part Slice: R27 (3) SLICE-SURF and (4) LISSE-SURF
--
--   **Formalization note.** One file of a library formalizing lisse criteria for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): stalks at geometric points (`geomPtAt`, `stalkF`), the vanishing of $H^0_c$ for a compactification (`HcZero c G`, $H^0_c = \operatorname{Ext}^0(\Lambda_P, i_* j_! G)$), sheaves without nonzero sections of nowhere dense support (`NoThinSec`), purity and étale-local irreducibility of smooth schemes over a field, and the criterion `isLisse_of_lines`: on $\mathbb{A}^n_K$ ($K$ algebraically closed, $\Lambda$ finite) a sheaf with $H^0_c(\mathbb{A}^1_K, \varphi^* G) = 0$ on every parametrised line $\varphi(t) = z + t d$ ($d \neq 0$) whose closed stalks are free and finite of one cardinality is lisse (`IsLisse`). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé IX (locally constant and constructible étale sheaves), Lecture Notes in Math. 305, Springer (1973); SGA 1, Exposé X, Théorème 3.1 (purity of the branch locus); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_43.hex_c8.Def_RPLib_FX_EtPBCC4_001

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 001

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Supp`: S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)
* `S4.Def_RP_EtCompact_BdSeq`: S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`
* `S4.Def_RP_JacLaw_Sch`: S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`
* `S4.Def_RP_JacDivisors_R`: S4-JacDivisors R (O10, algebra part): étale over a regular ring is regular
* `S4.Def_RP_JacDivisors_A`: S4-JacDivisors A (O1): first facts on regular local rings
* `S4.Def_RP_JacDivisors_S`: S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
* `S4.Def_RP_ThetaCube_SmPP`: S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial
* `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
* `S4.Def_RP_EtFinite_LC`: S4-EtFinite, part LC: a lisse criterion from closed points and purity (D1 step T1a)
* `S4.Def_RP_EtFinite_LLift`: S4-EtFinite, part LLift: finitely many stalk elements are germs over one etale neighbourhood (D1 step T1b (i))
* `S4.Def_RP_EtFinite_LGerm`: S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))
* `S4.Def_RP_EtFinite_LAsm`: S4-EtFinite, part LAsm: the lisse criterion from purity and closed stalks (D1 step T1b)
* `S4.Def_RP_EtFinite_LRel`: S4-EtFinite, part LRel: stalks along a locally closed subset are detected at its closed points
* `S4.Def_RP_EtFinite_PurN`: S4-EtFinite, part PurN: purity from the absence of thin sections (D1 step T2, formal part)
* `S4.Def_RP_EtFinite_LocIrr`: S4-EtFinite, part LocIrr: smooth schemes over a field are etale-locally irreducible (R27 item (1))
* `S4.Def_RP_EtFinite_LocIrrA1`: S4-EtFinite, part LocIrrA1: `EtLocIrr` for `A^n_K`, `A^1_K`, `P^1_K` and their etale schemes (R27 item (1))
* `S4.Def_RP_EtFinite_PtGen`: S4-EtFinite, part PtGen: thin supports lie over closed points (R27 item (2), topological part)
* `S4.Def_RP_EtFinite_PtDesc`: S4-EtFinite, part PtDesc: thin sections descend to point sections (R27 item (2), descent)
* `S4.Def_RP_EtFinite_PtHc0`: S4-EtFinite, part PtHc0: the predicate `HcZero` and point sections in the boundary sequence
* `S4.Def_RP_EtFinite_SlLine`: S4-EtFinite, part SlLine: parametrised lines in `A^n` (R27 (3) SLICE-SURF, algebra half)
* `S4.Def_RP_EtFinite_Slice`: S4-EtFinite, part Slice: R27 (3) SLICE-SURF and (4) LISSE-SURF
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Supp =====
section

/-!
# S4-EtCompact, part 52: global sections of `Λ`-morphisms and where they vanish (F7a of plan v5)

For `c : Λ_X ⟶ F`:

* `sc c V := c(1) ∈ F(V)`; `sc_map` (restriction), `sc_comp`, `stalk_sc` (the stalk value at `1` is the germ of
  `sc c V`), **`stalk_eq_zero_of`** (`sc c V = 0` kills the stalk at every point of the image of `V`),
  **`eq_zero_of`** (`c = 0` when every point has such a `V`), **`exists_local_sc`** (local lifts of `sc c` along an
  epimorphism);
* on `X = Spec A`: **`exists_affine`** (every étale `V` is covered by `specEt A R` with `R` étale over `A`),
  `Good c` (points with a vanishing neighbourhood) and **`isOpen_good`** (Chevalley: `Spec R → Spec A` is open).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.Supp

open RamanujanPetersson.EtSheaves

section General

variable {X : Scheme.{u}} {Λ : Type u} [CommRing Λ]

theorem sc_zero {F : EtSh Λ X} (V : X.Etale) : sc (0 : unitSh Λ X ⟶ F) V = 0 := by
  simp [sc]

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact.Supp

end

end

-- ===== S4.Def_RP_EtCompact_BdSeq =====
section

/-!
# S4-EtCompact, E6a (O9c-1): the boundary sequence `0 → j_! G → j_* G → Q → 0`

For an open immersion `j : U ⟶ X` and `G` on `U`:
* `cnt j G : j_! j^* j_* G ⟶ j_* G` (the counit; mono), `bdQ j G` its cokernel, **`bd_shortExact`**;
* `lshIso j G : j_! G ≅ j_! j^* j_* G`; the long exact sequence maps `cmp` (`H^n(j_! G) → H^n(j_* G)`) and
  `toQ`; elementwise exactness **`bd_exact₂`**, `toQ_cmp`, **`cmp_exact`**.

The boundary map `bdδ` and the other exactness statements are in `Def_RP_EtCompact_BdLes`, the injectivity and
surjectivity of `cmp` and `H^0(X, j_* G) ≃ H^0(U, G)` in `Def_RP_EtCompact_BdCmp`, the `P¹` part in
`Def_RP_EtCompact_BdP1`. (Split for compile time: every declaration mentioning `H` costs the kernel ≥ 2 s.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.BdSeq

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- The counit `j_! j^* j_* G ⟶ j_* G`. -/
abbrev cnt (G : EtSh Λ U) : (lsh j Λ).obj ((res j Λ).obj ((push j Λ).obj G)) ⟶ (push j Λ).obj G :=
  (lshAdj j Λ).counit.app ((push j Λ).obj G)

/-- `j_! G ≅ j_! j^* j_* G`. -/
def lshIso (G : EtSh Λ U) : (lsh j Λ).obj G ≅ (lsh j Λ).obj ((res j Λ).obj ((push j Λ).obj G)) :=
  (lsh j Λ).mapIso ((asIso (resAdj j Λ).counit).app G).symm

end RamanujanPetersson.EtCompact.BdSeq

end

end

-- ===== S4.Def_RP_JacLaw_Sch =====
section

/-!
# S4-JacLaw, file O10b: from algebraic chunk data on `R` to a `StrictChunk` on `Spec R`

* `kpt x`: the point of `Spec A` of a `K`-point `x : A →ₐ[K] K`; `comap_kpt`, `kpt_injective`, `isClosed_kpt`,
  `exists_kpt` (closed points are `kpt`s for `K` algebraically closed and `A` of finite type), `SpecMap_kpt`.
* `AffChunk K R`: a law `μ : R → (R ⊗ R)[1/ω]` with point-level inverse data for `Φ = (pr₁, m)` and `Ψ = (m, pr₂)`
  (the hypotheses of `isOpenImmersion_of_ptInv`), fibres and associativity at `K`-points.
* `AffChunk.toStrict`: the `StrictChunk` on `Spec R` (structure map `sR K R`), `Ω = D(ω) ⊆ Spec (R ⊗ R) ≅ X ×_K X`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacLaw

open CategoryTheory Limits AlgebraicGeometry
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Kpt

end Kpt

section Sch

variable {K : Type u} [Field K] {R : Type u} [CommRing R] [Algebra K R]

instance finiteType_RR [Algebra.FiniteType K R] : Algebra.FiniteType K (R ⊗[K] R) :=
  Algebra.FiniteType.trans (S := R) inferInstance inferInstance

/-- The structure map of `Spec R` over `Spec K`. -/
noncomputable abbrev sR (K R : Type u) [Field K] [CommRing R] [Algebra K R] : Spec (.of R) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K R))

namespace AffChunk

end AffChunk

end Sch

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_JacDivisors_R =====
section

/-!
# S4-JacDivisors R (O10, algebra part): étale over a regular ring is regular
* `isRegularLocalRing_of_etale_of_liesOver`, `isRegularLocalRing_of_etale`: if `A` is a regular
  ring and `B` is an étale `A`-algebra, then `B_Q` is a regular local ring for every prime `Q`.
* `isRegularRing_of_etale`: `B` is a regular ring.
Proof: `m_{B_Q} = p B_Q` (unramified), so `m_{B_Q}` needs at most `dim A_p = ht p` generators,
and `ht p ≤ ht Q` by going-down (flat).
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open IsLocalRing

universe u v

theorem isRegularLocalRing_of_etale_of_liesOver {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] [IsRegularRing A] [Algebra.Etale A B] (p : Ideal A) [p.IsPrime]
    (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  let := Localization.AtPrime.algebraOfLiesOver p Q
  have hun : Algebra.IsUnramifiedAt A Q := by
    show Algebra.FormallyUnramified A (Localization.AtPrime Q)
    have : Algebra.FormallyUnramified B (Localization.AtPrime Q) :=
      Algebra.FormallyUnramified.of_isLocalization Q.primeCompl
    exact Algebra.FormallyUnramified.comp A B _
  have hmap : p.map (algebraMap A (Localization.AtPrime Q)) = maximalIdeal _ :=
    ((Algebra.isUnramifiedAt_iff_map_eq A p Q).mp hun).2
  have e : p.map (algebraMap A (Localization.AtPrime Q)) =
      (maximalIdeal (Localization.AtPrime p)).map
        (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
  have h1 : (maximalIdeal (Localization.AtPrime Q)).spanFinrank ≤
      (maximalIdeal (Localization.AtPrime p)).spanFinrank := by
    rw [← hmap, e]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
  have h2 : ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) = p.height := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal,
      IsLocalization.AtPrime.ringKrullDim_eq_height p]
  have h3 : p.height ≤ Q.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p Q]
    exact le_self_add
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q]
  calc ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : WithBot ℕ∞)
      ≤ ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) := by
        exact_mod_cast h1
    _ = p.height := h2
    _ ≤ Q.height := by exact_mod_cast h3

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_A =====
section

/-!
# S4-JacDivisors A (O1): first facts on regular local rings
For `x ∈ m \ m²` in a regular local ring `R`, `R ⧸ (x)` is regular local with one generator fewer;
regular local rings are domains; such `x` generate prime ideals.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open IsLocalRing Ideal

universe u

section Cotangent

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A nonzero vector extends to a spanning set with `finrank` elements. -/
theorem exists_finite_span_insert {v : V} (hv : v ≠ 0) :
    ∃ t : Set V, t.Finite ∧ t.ncard + 1 ≤ Module.finrank K V ∧
      Submodule.span K (insert v t) = ⊤ := by
  have hs : LinearIndepOn K id ({v} : Set V) := (linearIndepOn_singleton_iff K (v := id)).mpr hv
  let b := Module.Basis.extend hs
  set T := hs.extend (Set.subset_univ _) with hTdef
  have : Finite T := Module.Finite.finite_basis b
  have hT : T.Finite := Set.toFinite T
  have hvT : v ∈ T := hs.subset_extend _ (Set.mem_singleton v)
  refine ⟨T \ {v}, hT.sdiff, ?_, ?_⟩
  · rw [Set.ncard_sdiff_singleton_add_one hvT hT, Module.finrank_eq_nat_card_basis b,
      Nat.card_coe_set_eq]
  · rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hvT]
    have h := (Module.Basis.extend hs).span_eq
    rw [Module.Basis.range_extend] at h
    exact h

end Cotangent

variable {R : Type u} [CommRing R]

theorem isLocalRing_quotient_span [IsLocalRing R] {x : R} (hx : x ∈ maximalIdeal R) :
    IsLocalRing (R ⧸ span {x}) := by
  have : Nontrivial (R ⧸ span {x}) := Ideal.Quotient.nontrivial_iff.mpr (by
    rw [Ne, Ideal.span_singleton_eq_top]
    exact (IsLocalRing.mem_maximalIdeal x).mp hx)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- The Krull dimension of a Noetherian local ring is a natural number. -/
theorem exists_nat_ringKrullDim_eq [IsLocalRing R] [IsNoetherianRing R] :
    ∃ k : ℕ, ringKrullDim R = k := by
  have h := ringKrullDim_le_spanFinrank_maximalIdeal R
  have h0 : ringKrullDim R ≠ ⊥ := by
    intro h'
    have h0' := ringKrullDim_nonneg_of_nontrivial (R := R)
    rw [h'] at h0'
    exact absurd h0' (by simp)
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp h0
  rw [← ha] at h ⊢
  have ha' : a ≤ (maximalIdeal R).spanFinrank := WithBot.coe_le_coe.mp h
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) ha')
  exact ⟨k, rfl⟩

/-- Prime avoidance: an element of `m` outside `m²` and outside every minimal prime. -/
theorem exists_mem_maximalIdeal_avoid [IsLocalRing R] [IsNoetherianRing R]
    (hm : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2) (hmin : maximalIdeal R ∉ minimalPrimes R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ minimalPrimes R, x ∉ P := by
  classical
  by_contra hcon
  push Not at hcon
  let s : Finset (Ideal R) := insert (maximalIdeal R ^ 2)
    (minimalPrimes.finite_of_isNoetherianRing R).toFinset
  have hp : ∀ i ∈ s, i ≠ maximalIdeal R ^ 2 → i ≠ maximalIdeal R ^ 2 → IsPrime (id i) := by
    intro i hi h1 _
    rcases Finset.mem_insert.mp hi with h | h
    · exact absurd h h1
    · exact ((Set.Finite.mem_toFinset _).mp h).1.1
  have hsub : ((maximalIdeal R : Set R)) ⊆ ⋃ i ∈ (↑s : Set (Ideal R)), id i := by
    intro y hy
    simp only [id, Set.mem_iUnion, SetLike.mem_coe, exists_prop]
    by_cases hy2 : y ∈ maximalIdeal R ^ 2
    · exact ⟨_, by simp [s], hy2⟩
    · obtain ⟨P, hP, hyP⟩ := hcon y hy hy2
      exact ⟨P, by simp [s, hP], hyP⟩
  obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime _ _ hp).mp hsub
  rcases Finset.mem_insert.mp hi with h | h
  · exact hm (h ▸ hle)
  · have hP := (Set.Finite.mem_toFinset _).mp h
    have heq : i = maximalIdeal R := le_antisymm (le_maximalIdeal hP.1.1.ne_top) hle
    exact hmin (heq ▸ hP)

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_JacDivisors_S =====
section

/-!
# S4-JacDivisors S (O10, scheme part, and the smooth form of Weil's extension theorem)
* `isRegularLocalRing_stalk_of_smooth`: the local rings of a smooth `k`-scheme are regular
  (standard smooth charts are étale over a polynomial ring, file R).
* `uniqueFactorizationMonoid_stalk_of_smooth`: they are factorial (file G, Auslander-Buchsbaum).
* `domain_eq_top_of_smooth`, `domain_eq_top_of_smooth_of_isProper` (Milne I.3.2): for `k`
  algebraically closed, `V` smooth over `k` with `V` and `V ×_k V` integral, every rational map
  from `V` to a separated group `G` over `k` (locally of finite type, valuative existence, e.g.
  proper) is defined everywhere.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacDivisors

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory

universe u

/-- The stalks of `X` at points of an affine open with regular ring of sections are regular. -/
theorem isRegularLocalRing_stalk_of_isAffineOpen {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    [IsRegularRing Γ(X, V)] (y : V) : IsRegularLocalRing (X.presheaf.stalk y) := by
  have := hV.isLocalization_stalk y
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv
    (hV.primeIdealOf y).asIdeal.primeCompl (Localization.AtPrime (hV.primeIdealOf y).asIdeal)
    (X.presheaf.stalk y)).toRingEquiv

section
variable {k : Type u} [Field k] {V G : Over (Spec (.of k))}

instance smooth_tensor_hom [Smooth V.hom] : Smooth (V ⊗ V).hom :=
  show Smooth (pullback.fst V.hom V.hom ≫ V.hom) from inferInstance

end

end RamanujanPetersson.JacDivisors


end

-- ===== S4.Def_RP_ThetaCube_SmPP =====
section

/-!
# S4-ThetaCube, file SmPP (D-B0, part 2): `X1` and `X1^n` are smooth, so their stalks are factorial

* `smooth_chart`: the singleton charts `Sym¹ B_c ≅ B_c` of `X1` are smooth over `K` (file SmDed);
* `smooth_X1O`: `X1 → Spec K` is smooth (smoothness is local on the source; singleton charts cover `X1`);
* `smooth_PP`: `X1^n → Spec K` is smooth (base change and composition);
* `ufd_PP`: the stalks of `X1^n` are factorial (`JacDivisors.uniqueFactorizationMonoid_stalk_of_smooth`), so the
  line test `eq_zero_of_lines` and `eq_zero_of_cpull_surj` hold with no extra hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 3
set_option linter.style.haveILetI false

open IsDedekindDomain Polynomial

namespace RamanujanPetersson.ThetaCube

open RamanujanPetersson.JacDivisors
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite TopologicalSpace

universe u

section SmPP

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F] [IsAlgClosed K]

/-- Instance search does not find this here (it fails even for `Flat`); state it once. -/
instance isZariskiLocalAtSource_smooth : IsZariskiLocalAtSource @AlgebraicGeometry.Smooth.{u} :=
  (HasRingHomProperty.instIsZariskiLocalAtSource : IsZariskiLocalAtSource @AlgebraicGeometry.Smooth.{u})

end SmPP

end RamanujanPetersson.ThetaCube


end

-- ===== S4.Def_RP_EtPBC_C1_RcEx =====
section

/-!
# S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)

For a short exact `0 ⟶ F' ⟶ F ⟶ F'' ⟶ 0` of etale sheaves on `X` and `c : Cpt f`, `f : X ⟶ B`:

* **`rshriek_stalk_exact`**: at a geometric point `s` with `PBCGood Λ c.fbar s`, the stalk sequence
  `(R^q f_! F')_s ⟶ (R^q f_! F)_s ⟶ (R^q f_! F'')_s` is exact (from `pbcEquivC_natural` and the
  covariant `Ext` sequence of the fibre);
* **`exact_of_closed`, `mono_of_closed`, `epi_of_closed`**: on a scheme locally of finite type over a field,
  exactness, monos and epis of etale sheaves are detected at closed points (from `isZero_of_closed`);
* **`rshriek_exact`**: if `f` is `PBCGood` at the closed points of `B` (`B` locally of finite type over `K`),
  `R^q f_! F' ⟶ R^q f_! F ⟶ R^q f_! F''` is exact; **`rshriek_mono`**: its left map is a mono when
  `R^p f_! F'' = 0` (`q = p + 1`), and always for `q = 0` (**`rshriek_mono_zero`**); **`rshriek_epi`**: its right map
  is an epi when `R^(q+1) f_! F' = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

section Transport

end Transport

section ExtGen

open Abelian

/- Kernel cost (laptop): each declaration whose statement mentions `H Λ F n`/`Hmap` costs ~2.5 s (the H/Ext
crossing of kb/lean_kernel_syntactic_hypothesis_match.md); so `hmap_exact₂` is inlined in `rshriek_stalk_exact`. -/

end ExtGen

section HGen

end HGen

section Closed

open ZeroObject

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] {Y : Scheme.{u}}
  (gY : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gY]

include gY

/-- Monomorphisms are detected at closed points. -/
theorem mono_of_closed {F G : EtSh Λ Y} (φ : F ⟶ G)
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → Mono (((geomPtAt y).stalkF Λ).map φ)) : Mono φ := by
  have := exact_of_closed gY (ShortComplex.mk (0 : 0 ⟶ F) φ zero_comp) fun y hy => by
    rw [ShortComplex.exact_iff_mono _
      ((((geomPtAt y).stalkF Λ).map_isZero (isZero_zero _)).eq_of_src _ _)]
    exact h y hy
  exact (ShortComplex.exact_iff_mono _ rfl).1 this

/-- Epimorphisms are detected at closed points. -/
theorem epi_of_closed {F G : EtSh Λ Y} (φ : F ⟶ G)
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → Epi (((geomPtAt y).stalkF Λ).map φ)) : Epi φ := by
  have := exact_of_closed gY (ShortComplex.mk φ (0 : G ⟶ 0) comp_zero) fun y hy => by
    rw [ShortComplex.exact_iff_epi _
      ((((geomPtAt y).stalkF Λ).map_isZero (isZero_zero _)).eq_of_tgt _ _)]
    exact h y hy
  exact (ShortComplex.exact_iff_epi _ rfl).1 this

end Closed

section RC

end RC

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtFinite_LC =====
section

/-!
# S4-EtFinite, part LC: a lisse criterion from closed points and purity (D1 step T1a)

For a sheaf `G` on a scheme `Y` and a global section `z`, `gsupp G z` is the set of points `y` at which the germ of `z`
at `geomPtAt y` is nonzero. Its complement is always open (`isOpen_compl_gsupp`). `G` is **pure** (`GPure G`) if
every `gsupp G z` is open as well.

* `stalk_constMap`: the stalk of `φ : M_Y ⟶ G` at `t` sends `m` to the germ of the section `secOf φ m`;
* `injective_stalk_iff`: that stalk map is injective at `geomPtAt y` iff `y ∈ gsupp G (secOf φ m)` for `m ≠ 0`;
* `exists_open_injective`: for pure `G` and finite `M`, injectivity at one point spreads to an open neighbourhood;
* **`isIso_of_pure`**: on a connected `Y` locally of finite type over a field, if `G` is pure, `M` is finite,
  the stalk of `φ` is injective at one point and every closed stalk of `G` is finite with at most `|M|` elements,
  then `φ` is an isomorphism.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

section Supp

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- The germ of a global section at `geomPtAt y`. -/
abbrev ggerm (G : EtSh Λ Y) (y : Y) (z : G.obj.obj (op (etId Y))) :=
  ((geomPtAt y).point.toPresheafFiber (etId Y) (geomPtAt y).top G.obj).hom z

/-- The support of a global section: the points where its germ is nonzero. -/
def gsupp (G : EtSh Λ Y) (z : G.obj.obj (op (etId Y))) : Set Y := {y | ggerm G y z ≠ 0}

variable {M : ModuleCat.{u} Λ} {G : EtSh Λ Y}

/-- The global section of `G` defined by `m ∈ M` through `φ : M_Y ⟶ G`. -/
abbrev secOf (φ : constSh Λ Y M ⟶ G) (m : M) : G.obj.obj (op (etId Y)) :=
  (φ.hom.app (op (etId Y))).hom ((constUnit M (etId Y)).hom m)

/-- The stalk of `φ : M_Y ⟶ G` sends `m` to the germ of `secOf φ m`. -/
theorem stalk_constMap (φ : constSh Λ Y M ⟶ G) (t : GeomPt Y) (m : M) :
    ((t.stalkF Λ).map φ).hom ((constStalkIso Λ t M).inv.hom m) =
      (t.point.toPresheafFiber (etId Y) t.top G.obj).hom (secOf φ m) := by
  rw [← constUnit_germ t M (etId Y) t.top]
  change (constUnit M (etId Y) ≫ t.point.toPresheafFiber (etId Y) t.top (constSh Λ Y M).obj ≫
    t.point.presheafFiber.map φ.hom).hom m = _
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality]
  rfl

/-- An injective stalk map into a finite stalk with at most `|M|` elements is bijective. -/
theorem bijective_stalk_of_card (φ : constSh Λ Y M ⟶ G) (t : GeomPt Y)
    (hinj : Function.Injective ((t.stalkF Λ).map φ).hom) [Finite ((t.stalkF Λ).obj G)]
    (hc : Nat.card ((t.stalkF Λ).obj G) ≤ Nat.card M) :
    Function.Bijective ((t.stalkF Λ).map φ).hom :=
  hinj.bijective_of_nat_card_le
    (by rw [Nat.card_congr (constStalkIso Λ t M).toLinearEquiv.toEquiv]; exact hc)

end Supp

section Closed

end Closed

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LLift =====
section

/-!
# S4-EtFinite, part LLift: finitely many stalk elements are germs over one etale neighbourhood (D1 step T1b (i))

* `exists_nbhd_germs`: for a geometric point `s` of `Y` and a finite family `x` of elements of the stalk of `G` at `s`,
  there are one etale neighbourhood `j = (V, v)` of `s` and sections `w i ∈ G(V)` with germ `x i` at `v`
  (category of elements of the fibre functor is cofiltered);
* `exists_nbhd_basis`: the same for the vectors of a finite basis of the stalk.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- **Finitely many stalk elements are germs of sections over one etale neighbourhood.** -/
theorem exists_nbhd_germs (G : EtSh Λ Y) (s : GeomPt Y) {ι : Type} [Finite ι]
    (x : ι → (s.stalkF Λ).obj G) :
    ∃ (j : s.point.fiber.Elements) (w : ι → G.obj.obj (op j.1)),
      ∀ i, (s.point.toPresheafFiber j.1 j.2 G.obj).hom (w i) = x i := by
  classical
  have := Fintype.ofFinite ι
  choose X v z hz using fun i => s.point.toPresheafFiber_jointly_surjective (x i)
  let e : ι → s.point.fiber.Elements := fun i => s.point.fiber.elementsMk (X i) (v i)
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image e)
  have f : ∀ i, S ⟶ e i := fun i => (hS (Finset.mem_image_of_mem e (Finset.mem_univ i))).some
  refine ⟨S, fun i => (G.obj.map (f i).1.op).hom (z i), fun i => ?_⟩
  rw [← ModuleCat.comp_apply, s.point.toPresheafFiber_w]
  have h2 : s.point.fiber.map (f i).1 S.2 = v i := (f i).2
  rw [h2]
  exact hz i

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LGerm =====
section

/-!
# S4-EtFinite, part LGerm: germs of restricted sections at closed points (D1 step T1b (ii))

For an etale `V → Y` and a section `w ∈ G(V)`, `resSec G V w` is the corresponding global section of
`res V.hom G` on `V.left`. Over an algebraically closed field `K` (`Y` locally of finite type):
* `germ_ptHom`: morphisms of points act on germs;
* `ratIso`, `ratStalkIso`: two `K`-rational geometric points with the same centre are isomorphic, so are their stalks;
* `resStalkIsoClosed`: at a closed point `v` of `V.left`, the stalk of `res V.hom G` is the stalk of `G` at `V.hom v`;
* `mem_supp_map`: supports pull back along maps of etale `Y`-schemes;
* **`ggerm_resSec_ne_zero`**: at a closed `v ∈ supp G w`, the germ of `resSec G V w` at `geomPtAt v` is nonzero.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

section Pt

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- Morphisms of points act on germs. -/
theorem germ_ptHom {t₁ t₂ : GeomPt Y} (f : t₁.point ⟶ t₂.point) (F : EtSh Λ Y) (W : Y.Etale)
    (b : t₂.point.fiber.obj W) (z : F.obj.obj (op W)) :
    ((GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{u} Λ) f).app F).hom
      ((t₂.point.toPresheafFiber W b F.obj).hom z) =
      (t₁.point.toPresheafFiber W (f.hom.app W b) F.obj).hom z := by
  have e1 : t₂.point.toPresheafFiber W b F.obj ≫
      (GrothendieckTopology.Point.Hom.presheafFiber (A := ModuleCat.{u} Λ) f).app F.obj =
      t₁.point.toPresheafFiber W (f.hom.app W b) F.obj := by
    simp only [GrothendieckTopology.Point.Hom.presheafFiber_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ z) e1

/-- Supports pull back along maps of etale `Y`-schemes. -/
theorem mem_supp_map (G : EtSh Λ Y) {V' V : Y.Etale} (g : V' ⟶ V) (w : G.obj.obj (op V)) (v : V'.left)
    (h : g.left v ∈ Cech.supp G w) : v ∈ Cech.supp G ((G.obj.map g.op).hom w) := by
  obtain ⟨y, a, ha, hne⟩ := h
  obtain ⟨b, hb, hbv⟩ := Cech.exists_lift_fib g y a v ha.symm
  refine ⟨y, b, hbv, ?_⟩
  rw [← ModuleCat.comp_apply, GrothendieckTopology.Point.toPresheafFiber_w, hb]
  exact hne

/-- The global section of `res V.hom G` defined by a section over `V`. -/
def resSec (G : EtSh Λ Y) (V : Y.Etale) (w : G.obj.obj (op V)) :
    ((res V.hom Λ).obj G).obj.obj (op (etId V.left)) :=
  (G.obj.map (EtPBC.EtMV.etCompTop V).hom.op).hom w

end Pt

section Rat

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} {K : Type u} [Field K] [IsAlgClosed K]
  (gY : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gY]

/-- Two `K`-rational geometric points with the same centre are isomorphic. -/
def ratIso (t s : GeomPt Y) [IsIso (t.pt ≫ gY)] [IsIso (s.pt ≫ gY)] (h : t.center = s.center) :
    CategoryTheory.Over.mk t.pt ≅ CategoryTheory.Over.mk s.pt :=
  haveI : IsIso (t.pt ≫ gY ≫ inv (s.pt ≫ gY)) := by
    rw [← Category.assoc]; infer_instance
  Over.isoMk (asIso (t.pt ≫ gY ≫ inv (s.pt ≫ gY))) (EtPBC.pt_factor_of_center gY s t h).symm

/-- Stalks at two `K`-rational geometric points with the same centre. -/
def ratStalkIso (t s : GeomPt Y) [IsIso (t.pt ≫ gY)] [IsIso (s.pt ≫ gY)] (h : t.center = s.center)
    (F : EtSh Λ Y) : (t.stalkF Λ).obj F ≅ (s.stalkF Λ).obj F :=
  ((ptIsoSheafFiber Λ (GPtIso.ptIso (ratIso gY t s h))).app F).symm

include gY in
theorem isIso_map_geomPtAt (V : Y.Etale) (v : V.left) (hv : IsClosed ({v} : Set V.left)) :
    IsIso (((geomPtAt v).map V.hom).pt ≫ gY) := by
  have h := EtPBC.isIso_geomPtAt (V.hom ≫ gY) v hv
  rw [← Category.assoc] at h
  exact h

theorem center_map_geomPtAt (V : Y.Etale) (v : V.left) :
    ((geomPtAt v).map V.hom).center = (geomPtAt (V.hom v)).center := by
  rw [center_geomPtAt]
  show V.hom (geomPtAt v).center = V.hom v
  rw [center_geomPtAt]

/-- At a closed point `v` of `V.left`, the stalk of `res V.hom G` is the stalk of `G` at `V.hom v`. -/
def resStalkIsoClosed (G : EtSh Λ Y) (V : Y.Etale) (v : V.left) (hv : IsClosed ({v} : Set V.left)) :
    ((geomPtAt v).stalkF Λ).obj ((res V.hom Λ).obj G) ≅ ((geomPtAt (V.hom v)).stalkF Λ).obj G :=
  haveI := isIso_map_geomPtAt gY V v hv
  haveI := EtPBC.isIso_geomPtAt gY (V.hom v) (EtPBC.isClosed_hom_of_isClosed gY V hv)
  resFibIso V.hom (geomPtAt v) Λ G ≪≫ ratStalkIso gY _ _ (center_map_geomPtAt V v) G

end Rat

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LAsm =====
section

/-!
# S4-EtFinite, part LAsm: the lisse criterion from purity and closed stalks (D1 step T1b)

`EPure G`: the support `Cech.supp G w` of every section `w` of `G` over every etale `V → Y` is open.
Over an algebraically closed field `K`, `Y` locally of finite type over `K` and `Λ` finite:
* `constOfSec`, `secOf_constOfSec`: the map `M_X ⟶ F` defined by a linear map `M → F(X)`;
* **`exists_iso_of_pure`**: if `G` is pure, its stalk at a point `y0` is free of finite rank, and every
  closed stalk is finite with at most as many elements, then on an etale neighbourhood `U` of `y0` the pullback of
  `G` is isomorphic to the constant sheaf with value the stalk at `y0`;
* **`isLisse_of_pure`**: pure with free finite closed stalks of one cardinality `N` ⇒ `IsLisse`;
* **`exists_isLisseOn_of_pure`**: pure with free finite closed stalks of bounded cardinality ⇒ lisse along a
  nonempty open subset.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- **Purity**: every section over every etale `V → Y` has open support. -/
def EPure (G : EtSh Λ Y) : Prop := ∀ (V : Y.Etale) (w : G.obj.obj (op V)), IsOpen (Cech.supp G w)

section Lift

variable {M : ModuleCat.{u} Λ}

/-- The map `M_X ⟶ F` defined by a linear map `M → F(X)`. -/
def constOfSec {X : Scheme.{u}} {F : EtSh Λ X} (ζ : M →ₗ[Λ] F.obj.obj (op (etId X))) : constSh Λ X M ⟶ F :=
  ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ) (PtSec.etId_isTerminal X)).homEquiv _ _).symm
    (ModuleCat.ofHom ζ)

theorem secOf_constOfSec {X : Scheme.{u}} {F : EtSh Λ X} (ζ : M →ₗ[Λ] F.obj.obj (op (etId X))) (m : M) :
    secOf (constOfSec ζ) m = ζ m := by
  change ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} Λ) (PtSec.etId_isTerminal X)).homEquiv _ _
    (constOfSec ζ)).hom m = ζ m
  rw [constOfSec, Equiv.apply_symm_apply]
  rfl

end Lift

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LRel =====
section

/-!
# S4-EtFinite, part LRel: stalks along a locally closed subset are detected at its closed points

`Y` locally of finite type over a field `K`, `W ⊆ Y` locally closed:
* `mem_supp_of_map`: supports of restrictions lie over supports;
* `supp_inter_eq_empty`: a sheaf with zero stalks at the closed points of `W` has sections whose supports avoid the
  preimage of `W` (a nonempty locally closed subset of a Jacobson space has a closed point);
* `germ_eq_zero_of_not_mem_supp'`: germs at an arbitrary geometric point vanish off the support;
* `isZero_stalk_of_closed_on`: such a sheaf has zero stalks at all geometric points over `W`;
* **`bijective_stalk_of_closed_on`**: a map of sheaves bijective on the stalks at the closed points of `W` is
  bijective on the stalks at all geometric points over `W`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact
open ZeroObject

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

section Gen

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- Supports of restrictions lie over supports. -/
theorem mem_supp_of_map (G : EtSh Λ Y) {V' V : Y.Etale} (g : V' ⟶ V) (w : G.obj.obj (op V)) (v : V'.left)
    (h : v ∈ Cech.supp G ((G.obj.map g.op).hom w)) : g.left v ∈ Cech.supp G w := by
  obtain ⟨y, b, hb, hne⟩ := h
  refine ⟨y, (geomPtAt y).point.fiber.map g b, by rw [Cech.fib_left_map, hb], ?_⟩
  rw [← GrothendieckTopology.Point.toPresheafFiber_w, ModuleCat.comp_apply]
  exact hne

end Gen

section Closed

end Closed

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_PurN =====
section

/-!
# S4-EtFinite, part PurN: purity from the absence of thin sections (D1 step T2, formal part)

* `isOpen_of_subset_closure_interior`: in a space where every point has a preirreducible open neighbourhood, a
  closed set contained in the closure of its interior is open;
* `NoThinSec G`: a section of `G` over an etale `V → Y` whose support has empty interior is zero;
* `EtLocIrr Y`: every point of every etale `Y`-scheme has a preirreducible open neighbourhood;
* **`ePure_of_noThinSec`**: `NoThinSec G` and `EtLocIrr Y` give `EPure G` (so `isLisse_of_pure` and
  `exists_isLisseOn_of_pure` apply).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

/-- A closed set inside the closure of its interior is open when points have preirreducible open
neighbourhoods. -/
theorem isOpen_of_subset_closure_interior {X : Type*} [TopologicalSpace X]
    (hX : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPreirreducible U)
    {Z : Set X} (hZ : IsClosed Z) (hZi : Z ⊆ closure (interior Z)) : IsOpen Z := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨U, hU, hxU, hirr⟩ := hX x
  refine ⟨U, fun u hu => ?_, hU, hxU⟩
  obtain ⟨z, hzU, hzI⟩ : (U ∩ interior Z).Nonempty := mem_closure_iff.1 (hZi hx) U hU hxU
  by_contra hnu
  obtain ⟨w, -, hw1, hw2⟩ := hirr (interior Z) Zᶜ isOpen_interior hZ.isOpen_compl ⟨z, hzU, hzI⟩ ⟨u, hu, hnu⟩
  exact hw2 (interior_subset hw1)

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- No nonzero section of `G` has support with empty interior. -/
def NoThinSec (G : EtSh Λ Y) : Prop :=
  ∀ (V : Y.Etale) (w : G.obj.obj (op V)), interior (Cech.supp G w) = ∅ → w = 0

/-- Every point of every etale `Y`-scheme has a preirreducible open neighbourhood. -/
def EtLocIrr (Y : Scheme.{u}) : Prop :=
  ∀ (V : Y.Etale) (v : V.left), ∃ U : Set V.left, IsOpen U ∧ v ∈ U ∧ IsPreirreducible U

theorem supp_zero (G : EtSh Λ Y) (V : Y.Etale) : Cech.supp G (0 : G.obj.obj (op V)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun v hv => by
    obtain ⟨y, a, -, h⟩ := hv
    exact h (map_zero _)

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LocIrr =====
section

/-!
# S4-EtFinite, part LocIrr: smooth schemes over a field are etale-locally irreducible (R27 item (1))

* `exists_preirreducible_nbhd_of_noetherian`: in a noetherian quasi-sober space, a point whose
  generalizations form an irreducible set has a preirreducible open neighbourhood;
* `exists_preirreducible_nbhd`: a point of a locally noetherian scheme with a domain as local ring has a
  preirreducible open neighbourhood;
* **`etLocIrr_of_smooth`**: `EtLocIrr Y` for every `Y` smooth over a field (so for `A^n_K` and its opens).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

/-- In a noetherian quasi-sober space, a point whose set of generalizations is irreducible has a
preirreducible open neighbourhood. -/
theorem exists_preirreducible_nbhd_of_noetherian {W : Type*} [TopologicalSpace W] [NoetherianSpace W]
    [QuasiSober W] (x : W) (hx : IsIrreducible {y : W | y ⤳ x}) :
    ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ IsPreirreducible U := by
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hx
  have hCcl : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  have hCirr : IsIrreducible C := hC.1
  have key : ∀ C' ∈ irreducibleComponents W, x ∈ C' → C' = C := by
    intro C' hC' hxC'
    obtain ⟨η, hη⟩ := QuasiSober.sober hC'.1
      (isClosed_of_mem_irreducibleComponents C' hC')
    have hηC : η ∈ C := hsub (show η ∈ {y : W | y ⤳ x} from hη.specializes hxC')
    have hle : C' ⊆ C := by
      rw [← hη.def]
      exact hCcl.closure_subset_iff.2 (Set.singleton_subset_iff.2 hηC)
    exact le_antisymm hle (hC'.2 hCirr hle)
  let S : Set (Set W) := {C' | C' ∈ irreducibleComponents W ∧ C' ≠ C}
  have hSfin : S.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  have hScl : IsClosed (⋃₀ S) := by
    rw [Set.sUnion_eq_biUnion]
    exact Set.Finite.isClosed_biUnion hSfin fun C' h => isClosed_of_mem_irreducibleComponents C' h.1
  refine ⟨(⋃₀ S)ᶜ, hScl.isOpen_compl, ?_, ?_⟩
  · rintro ⟨C', hC'S, hxC'⟩
    exact hC'S.2 (key C' hC'S.1 hxC')
  · refine hCirr.isPreirreducible.open_subset hScl.isOpen_compl fun u hu => ?_
    by_contra huC
    refine hu ⟨irreducibleComponent u, ⟨irreducibleComponent_mem_irreducibleComponents u, fun h => ?_⟩,
      mem_irreducibleComponent⟩
    exact huC (h ▸ mem_irreducibleComponent)

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_LocIrrA1 =====
section

/-!
# S4-EtFinite, part LocIrrA1: `EtLocIrr` for `A^n_K`, `A^1_K`, `P^1_K` and their etale schemes (R27 item (1))

* `etLocIrr_of_etale`: `EtLocIrr` passes along etale maps (so to opens);
* `smooth_A1_toSpecK`, `chartA1'_toSpecK`, `smooth_P1_toSpecK`;
* **`etLocIrr_A1`, `etLocIrr_P1`, `etLocIrr_mvPolynomial`** (`A^n_K = Spec K[X_1..X_n]`, e.g. `A^2_K`),
  `etLocIrr_of_isOpenImmersion_P1`, `etLocIrr_of_isOpenImmersion_A1` (opens of `A^1_K`, `P^1_K`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace RamanujanPetersson.EtFinite

open RamanujanPetersson.EtCompact

universe u

/-- `EtLocIrr` passes along etale morphisms. -/
theorem etLocIrr_of_etale {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) [Etale g] (h : EtLocIrr Y) : EtLocIrr Y' :=
  fun V v => h (Scheme.Etale.mk (V.hom ≫ g)) v

variable {K : Type u} [Field K]

instance smooth_A1_toSpecK : Smooth (A1.toSpecK K) := by
  rw [A1.toSpecK, HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
    ← Polynomial.algebraMap_eq, RingHom.smooth_algebraMap]
  have : Algebra.Smooth K (MvPolynomial Unit K) := {}
  exact Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv K Unit)

theorem smooth_mvPolynomial_toSpecK (n : ℕ) :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  exact {}

variable (K) in
theorem chartA1'_toSpecK : chartA1' K ≫ P1.toSpecK K = A1.toSpecK K := by
  rw [chartA1', P1.toSpecK, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
    ← Spec.map_comp, A1.toSpecK]
  congr 1
  ext c : 2
  change awayDehom' (fromZeroRingHom _ _ (algebraMap K (homogeneousSubmodule (Fin 2) K 0) c)) =
    Polynomial.C c
  set y := algebraMap K (homogeneousSubmodule (Fin 2) K 0) c with hydef
  have hy : (y.1 : MvPolynomial (Fin 2) K) ∈ homogeneousSubmodule (Fin 2) K (0 • 1) := by
    rw [zero_smul]
    exact y.2
  have he : fromZeroRingHom (homogeneousSubmodule (Fin 2) K)
      (Submonoid.powers (X 1 : MvPolynomial (Fin 2) K)) y =
      Away.mk (homogeneousSubmodule (Fin 2) K) (P1.X_mem K 1) 0 y.1 hy := by
    ext
    simp [fromZeroRingHom]
    rfl
  rw [he, awayDehom'_mk, hydef]
  simp [dehom']

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_PtGen =====
section

/-!
# S4-EtFinite, part PtGen: thin supports lie over closed points (R27 item (2), topological part)

* `eq_of_specializes_of_eq`: along a locally quasi-finite morphism, a specialization inside a fibre is an
  equality;
* `interior_supp_nonempty`: on an etale-locally irreducible base, a point of `supp w` over a point without
  proper generalizations forces `supp w` to have interior;
* `isClosed_hom_of_mem_supp`: so a thin support lies over closed points when every non-closed point of the
  base has no proper generalization (curves);
* `exists_nbhd_isolating`: a neighbourhood of a support point over a closed point meeting the support and
  the fibre only in that point.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

/-- Along a locally quasi-finite morphism, a specialization between points of one fibre is an equality. -/
theorem eq_of_specializes_of_eq {X Z : Scheme.{u}} (f : X ⟶ Z) [LocallyQuasiFinite f] {a b : X}
    (hab : a ⤳ b) (he : f a = f b) : a = b := by
  have hd := f.isDiscrete_preimage_singleton (f b)
  have : DiscreteTopology (f ⁻¹' {f b}) := hd.to_subtype
  have h : (⟨a, he⟩ : f ⁻¹' {f b}) ⤳ ⟨b, rfl⟩ := IsInducing.subtypeVal.specializes_iff.1 hab
  exact congrArg Subtype.val (specializes_iff_eq.1 h)

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- A neighbourhood of a support point (over a closed point, all support points over closed points)
meeting the support and the fibre only in that point. -/
theorem exists_nbhd_isolating [IsLocallyNoetherian Y] (G : EtSh Λ Y) {V : Y.Etale}
    (w : G.obj.obj (op V)) {v : V.left}
    (hcl : ∀ v' ∈ Cech.supp G w, IsClosed ({V.hom v'} : Set Y)) :
    ∃ O : V.left.Opens, v ∈ O ∧ (∀ p ∈ O, p ∈ Cech.supp G w → p = v) ∧
      (∀ p ∈ O, V.hom p = V.hom v → p = v) := by
  have : IsLocallyNoetherian V.left :=
    @LocallyOfFiniteType.isLocallyNoetherian V.left Y V.hom inferInstance inferInstance
  have hd := V.hom.isDiscrete_preimage_singleton (V.hom v)
  have : DiscreteTopology (V.hom ⁻¹' {V.hom v}) := hd.to_subtype
  obtain ⟨O1, hO1, hO1e⟩ := isOpen_induced_iff.1
    (isOpen_discrete ({⟨v, rfl⟩} : Set (V.hom ⁻¹' {V.hom v})))
  have hvO1 : v ∈ O1 := by
    have h : (⟨v, rfl⟩ : V.hom ⁻¹' {V.hom v}) ∈ Subtype.val ⁻¹' O1 := by
      rw [hO1e]
      rfl
    exact h
  obtain ⟨W, hW, hvW, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
  have : IsNoetherianRing Γ(V.left, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let T : Set V.left := (W : Set V.left)
  have : NoetherianSpace T := noetherianSpace_of_isAffineOpen W hW
  have hemb : IsOpenEmbedding (Subtype.val : T → V.left) := W.isOpen.isOpenEmbedding_subtypeVal
  have : QuasiSober T := hemb.quasiSober
  have hptcl : ∀ p ∈ Cech.supp G w, IsClosed ({p} : Set V.left) := fun p hp =>
    Cech.isClosed_pt p (hcl p hp)
  have hfin : (Subtype.val ⁻¹' Cech.supp G w : Set T).Finite := by
    refine Cech.finite_of_isClosed_pts ((Cech.isClosed_supp G w).preimage continuous_subtype_val)
      fun z hz => ?_
    have h : IsClosed ((Subtype.val : T → V.left) ⁻¹' {z.1}) :=
      (hptcl z.1 hz).preimage continuous_subtype_val
    have he : (Subtype.val : T → V.left) ⁻¹' {z.1} = {z} := Set.ext fun t => Subtype.ext_iff.symm
    rw [← he]
    exact h
  let E : Set V.left := Subtype.val '' (Subtype.val ⁻¹' Cech.supp G w : Set T) \ {v}
  have hEfin : E.Finite := (hfin.image _).sdiff
  have hEcl : IsClosed E := by
    rw [← Set.biUnion_of_singleton E]
    refine Set.Finite.isClosed_biUnion hEfin fun p hp => hptcl p ?_
    obtain ⟨⟨z, hz, rfl⟩, -⟩ := hp
    exact hz
  refine ⟨⟨O1 ∩ (T ∩ Eᶜ), hO1.inter (W.isOpen.inter hEcl.isOpen_compl)⟩,
    ⟨hvO1, hvW, fun h => h.2 rfl⟩, ?_, ?_⟩
  · rintro p ⟨-, hpT, hpE⟩ hps
    by_contra hpv
    exact hpE ⟨⟨⟨p, hpT⟩, hps, rfl⟩, hpv⟩
  · rintro p ⟨hpO1, -, -⟩ hpx
    have h : (⟨p, hpx⟩ : V.hom ⁻¹' {V.hom v}) ∈ Subtype.val ⁻¹' O1 := hpO1
    rw [hO1e] at h
    exact congrArg Subtype.val h

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_PtDesc =====
section

/-!
# S4-EtFinite, part PtDesc: thin sections descend to point sections (R27 item (2), descent)

* `NoPtSec G`: a global section of `G` supported at one closed point is zero;
* `germ_map`: germs of restrictions;
* **`noThinSec_of_noPtSec`**: on a locally noetherian, etale-locally irreducible base whose non-closed points
  have no proper generalization and whose closed points have trivial `Gal`, `NoPtSec G` gives
  `NoThinSec G` (a thin section is isolated at one point of its support, then glued with `0` on the
  complement of the image point, `glue2`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}}

/-- A global section supported at one closed point is zero. -/
def NoPtSec (G : EtSh Λ Y) : Prop :=
  ∀ (x : Y), IsClosed ({x} : Set Y) → ∀ s : G.obj.obj (op (etId Y)),
    Cech.supp G s ⊆ ({x} : Set Y) → s = 0

/-- Germs of a restriction. -/
theorem germ_map (G : EtSh Λ Y) {Z W : Y.Etale} (u : Z ⟶ W) (z : G.obj.obj (op W)) (y : Y)
    (a : (geomPtAt y).point.fiber.obj Z) :
    ((geomPtAt y).point.toPresheafFiber Z a G.obj).hom ((G.obj.map u.op).hom z) =
      ((geomPtAt y).point.toPresheafFiber W ((geomPtAt y).point.fiber.map u a) G.obj).hom z := by
  rw [← GrothendieckTopology.Point.toPresheafFiber_w, ModuleCat.comp_apply]

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_PtHc0 =====
section

/-!
# S4-EtFinite, part PtHc0: the predicate `HcZero` and point sections in the boundary sequence

* **`HcZero c G`**: `H^0_c(X, G) = 0` for the compactification `c`, as `Subsingleton` (the form of
  `EtPD2A.P1.subsingleton_hc_zero_lisse`; a `∀ z, z = 0` form costs the kernel ~15 s per use);
* `app_ofSec_eq_zero`: `ofSec s` vanishes over every etale `W` whose image avoids the support of `s`;
* `comp_bdQ_eq_zero`: a section supported at one point `x` with `j x` closed maps to `0` in the boundary
  sheaf `Q = coker (j_! G ⟶ j_* G)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Topology
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Cech
open RamanujanPetersson.EtCompact.BdSeq RamanujanPetersson.EtCompact.Supp RamanujanPetersson.EtCompact.PtSec
open RamanujanPetersson.EtCompact.StkTr

noncomputable section

namespace RamanujanPetersson.EtFinite

universe u

variable {Λ : Type u} [CommRing Λ]

/-- **`H^0_c(X, G) = 0`** for the compactification `c` of `f : X ⟶ B` (as `Subsingleton`). -/
def HcZero {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (G : EtSh Λ X) : Prop :=
  Subsingleton (c.Hc Λ Set.univ G 0)

/-- `ofSec s` vanishes over every etale `W` whose image avoids the support of `s`. -/
theorem app_ofSec_eq_zero {Y : Scheme.{u}} (G : EtSh Λ Y) (s : G.obj.obj (op (etId Y))) {W : Y.Etale}
    (hW : ∀ w : W.left, W.hom w ∉ Cech.supp G s) (c : (unitSh Λ Y).obj.obj (op W)) :
    ((ofSec s).hom.app (op W)).hom c = 0 := by
  refine Cech.eq_zero_of_germs G _ fun y a => ?_
  have hy : y ∉ Cech.supp G s := by
    have h := hW (Cech.fpt y a)
    rwa [Cech.fib_over] at h
  have ht := Cech.fib_over y (geomPtAt y).top
  have hst : ((geomPtAt y).stalkF Λ).map (ofSec s) = 0 := by
    refine stalk_unitSh_hom_ext Λ y ?_
    rw [stalk_sc (ofSec s) y (etId Y) (geomPtAt y).top, sc_ofSec,
      Cech.germ_eq_zero_of_not_mem_supp G s y _ fun hm => hy (by rw [← ht]; exact hm)]
    rfl
  have h1 := congrArg (fun φ => φ.hom c)
    ((geomPtAt y).point.toPresheafFiber_naturality (ofSec s).hom W a)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at h1
  rw [← h1]
  change (((geomPtAt y).stalkF Λ).map (ofSec s)).hom _ = 0
  rw [hst]
  rfl

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_SlLine =====
section

/-!
# S4-EtFinite, part SlLine: parametrised lines in `A^n` (R27 (3) SLICE-SURF, algebra half)

`AnP K n = Spec K[X_0, …, X_(n-1)]` with `AnP.toSpecK`; the line `t ↦ z + t • d` is
`line K n z d : A¹ ⟶ AnP K n` (`Spec` of `lineHom K n z d`).
* `eval_lineHom`: `(lineHom z d f)(c) = f(z + c • d)`; `line_toSpecK`: lines are `K`-morphisms;
* `exists_dir`: for `f ≠ 0` (`K` infinite, `n > 0`) some direction `d ≠ 0` has `f ∘ line ≠ 0`;
* points: the generic point of `A¹` goes to `ker (lineHom z d)`, the origin `A1o K` to the closed point `z`,
  and every closed point of `AnP K n` is some `z` (`K = K̄`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Polynomial
open RamanujanPetersson.EtCompact

noncomputable section

namespace RamanujanPetersson.EtFinite

variable (K : Type) [Field K] (n : ℕ)

/-- Affine `n`-space `Spec K[X_0, …, X_(n-1)]`. -/
abbrev AnP : Scheme.{0} := Spec (CommRingCat.of (MvPolynomial (Fin n) K))

/-- Its structure map to `Spec K`. -/
abbrev AnP.toSpecK : AnP K n ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin n) K)))

/-- The ring map of the parametrised line `t ↦ z + t • d`. -/
def lineHom (z d : Fin n → K) : MvPolynomial (Fin n) K →+* K[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (z i) + C (d i) * X)

/-- **The parametrised line `A¹ ⟶ A^n`, `t ↦ z + t • d`.** -/
def line (z d : Fin n → K) : A1 K ⟶ AnP K n :=
  Spec.map (CommRingCat.ofHom (lineHom K n z d))

/-- The origin of `A¹`. -/
def A1o : A1 K := ⟨Ideal.span {X}, (Ideal.span_singleton_prime X_ne_zero).2 prime_X⟩

variable {K n}

theorem eval_lineHom (z d : Fin n → K) (c : K) (f : MvPolynomial (Fin n) K) :
    (lineHom K n z d f).eval c = MvPolynomial.eval (z + c • d) f := by
  have h : (Polynomial.evalRingHom c).comp (lineHom K n z d) = MvPolynomial.eval (z + c • d) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [lineHom]
    · simp [lineHom]
      ring
  exact RingHom.congr_fun h f

theorem line_toSpecK (z d : Fin n → K) : line K n z d ≫ AnP.toSpecK K n = A1.toSpecK K := by
  rw [line, AnP.toSpecK, A1.toSpecK, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  refine RingHom.ext fun a => ?_
  simp [lineHom]

/-- Points over the generic point of `A¹`: their image has prime `ker (lineHom z d)`. -/
theorem mem_line_of_bot_iff (z d : Fin n → K) (p : A1 K) (hp : p.asIdeal = ⊥) (f : MvPolynomial (Fin n) K) :
    f ∈ (line K n z d p).asIdeal ↔ lineHom K n z d f = 0 := by
  rw [line, Spec.map_apply]
  show f ∈ Ideal.comap (CommRingCat.ofHom (lineHom K n z d)).hom p.asIdeal ↔ _
  rw [hp, CommRingCat.hom_ofHom, Ideal.mem_comap, Ideal.mem_bot]

theorem isClosed_A1o : IsClosed ({A1o K} : Set (A1 K)) := by
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2
    (PrincipalIdealRing.isMaximal_of_irreducible irreducible_X)

/-- Closed points of `AnP K n` are `K`-points (`K = K̄`, Nullstellensatz). -/
theorem exists_eval_of_isClosed [IsAlgClosed K] (x : AnP K n) (hx : IsClosed ({x} : Set (AnP K n))) :
    ∃ z : Fin n → K, ∀ f : MvPolynomial (Fin n) K, f ∈ x.asIdeal ↔ MvPolynomial.eval z f = 0 := by
  have hm : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx
  obtain ⟨z, hz⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton (K := K)).1 hm
  refine ⟨z, fun f => ?_⟩
  rw [hz, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  exact Iff.rfl

end RamanujanPetersson.EtFinite

end

end

-- ===== S4.Def_RP_EtFinite_Slice =====
section

/-!
# S4-EtFinite, part Slice: R27 (3) SLICE-SURF and (4) LISSE-SURF

**`noThinSec_of_lines`**: over `K = K̄`, a sheaf `G` on `A^n_K = Spec K[X_0, …, X_(n-1)]` (`n > 0`; `n = 2` is
SLICE-SURF) with `H^0_c(A¹, φ^* G) = 0` on every parametrised line `φ(t) = z + t • d` (`d ≠ 0`) has no
nonzero section with nowhere dense support.

Proof: a thin support has a closed point `v` over `z ∈ K^n`; on an affine neighbourhood it lies over a
hypersurface `V(f)` (`exists_hyp`); a line through `z` with `f ∘ line ≠ 0` (`exists_dir`) meets that support in a
thin set, so the pulled-back section dies (`noThinSec_of_hc`), hence `v` is not in the support
(`not_mem_supp_of_pbSec`).

**`isLisse_of_lines`** (LISSE-SURF for `n = 2`): the same line hypothesis plus free finite closed stalks of one
cardinality give `IsLisse` (`ePure_of_noThinSec`, `etLocIrr_mvPolynomial`, `isLisse_of_pure`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

noncomputable section

namespace RamanujanPetersson.EtFinite

variable {K : Type} [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] {n : ℕ}

instance smooth_AnP_toSpecK : Smooth (AnP.toSpecK K n) := smooth_mvPolynomial_toSpecK n

end RamanujanPetersson.EtFinite

end

end


