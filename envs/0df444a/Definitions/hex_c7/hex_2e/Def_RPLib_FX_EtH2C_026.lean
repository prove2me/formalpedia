-- Prove2me | Definitions.hex_c7.hex_2e.Def_RPLib_FX_EtH2C_026
-- name    : RPLib_FX_EtH2C_026
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:25:44.444325+00:00
-- url     : https://prove2.me/theorems/c72ecae0-a78c-564f-81d0-9681ea0461ee
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 026
-- statement:
--   File 026 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
--   * `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
--   * `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
--   * `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_db.hex_4d.Def_RPLib_FX_EtH2C_023

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 026

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Exc`: S4-EtCompact, part 5: the excision sequence (compact supports, subset model)
* `S4.Def_RP_EtCompact_A1Kum`: S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)
* `S4.Def_RP_EtPi1Geo_ChB`: S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point
* `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Exc =====
section

/-!
# S4-EtCompact, part 5: the excision sequence (compact supports, subset model)

On an ambient scheme `P` (the compactification), cohomology with compact supports of the
locally closed set `W ∩ Vᶜ` (`W, V` open) is `HcWV W V F n := H^n(P, cutWV W V F)`.
For opens `V ≤ V'` the set `S = W ∩ Vᶜ` splits into the relatively open `U = (W ⊓ V') ∩ Vᶜ`
and the relatively closed `Z = W ∩ V'ᶜ`, and
`0 ⟶ cutWV (W ⊓ V') V F ⟶ cutWV W V F ⟶ cutWV W V' F ⟶ 0`
is short exact (checked on stalks). Hence the **excision long exact sequence**
`… ⟶ H^n_c(U) ⟶ H^n_c(S) ⟶ H^n_c(Z) ⟶ H^(n+1)_c(U) ⟶ …` (E0Probe P2a).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

variable {Λ} (W : X.Opens) {V V' : X.Opens} (h : V ≤ V') (F : EtSh Λ X)

/-- **Excision, exactness at `H^n_c(S)`**: `H^n_c(U) → H^n_c(S) → H^n_c(Z)`. -/
theorem exc_exact₂ (n : ℕ) :
    Function.Exact (Hmap Λ (excComplex W h F).f n) (Hmap Λ (excComplex W h F).g n) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₂' (unitSh Λ X) (excComplex_shortExact W h F) n)

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_A1Kum =====
section

/-!
# S4-EtCompact, part 34: `H^1(A^1_k, Λ) = 0` for `k` algebraically closed (O8b, file 4)

`A = k[X]`, `K = Frac A`, `K_U = maxUnram A K`, `π₁ = Pi1 A K`, `N` invertible in `k`.

* `dvd_ord_of_unram0`: for a UFD `R` and `L ∈ unramSet R K`, an `N`-th root `α ∈ L` of `a ∈ Kˣ` forces
  `N ∣ ord_π(den a) - ord_π(num a)` at every prime `π` (level-`0` form of `EtPi1.dvd_ord_of_unram`).
* `fixed_of_pow_fixed`: if `α ∈ K_U` and `α ^ N ∈ K`, then `α ∈ K` (units of `k[X]` are `N`-th powers, roots of unity
  lie in `k`).
* `hom_eq_zero_A1`, `hom_eq_zero_A1_tors`: every locally constant homomorphism `π₁ → V`, `N • V = 0`, vanishes
  (Kummer: `exists_kchar_eq`; finite image + characters).
* **`A1.subsingleton_h1`**: `H^1(A^1_k, Λ) = 0` when `N • Λ = 0`, `(N : k) ≠ 0` (`h1Equiv`).
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Ord0

end Ord0

section Kum

variable {k : Type} [Field k] [IsAlgClosed k] {K : Type} [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]

/-- **`α ∈ K_U` with `α ^ N ∈ K` lies in `K`** (`k` algebraically closed, `N` invertible). -/
theorem fixed_of_pow_fixed {N : ℕ} [NeZero N] (hN : (N : k) ≠ 0) (α : maxUnram k[X] K) (hα0 : α ≠ 0)
    (hα : ∀ σ : Pi1 k[X] K, σ (α ^ N) = α ^ N) (σ : Pi1 k[X] K) : σ α = α := by
  obtain ⟨a, ha'⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := K) (K := maxUnram k[X] K) (α ^ N)).2 hα
  have ha : algebraMap K (maxUnram k[X] K) a = α ^ N := ha'
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact hα0 ((pow_eq_zero_iff (NeZero.ne N)).1 ha.symm)
  obtain ⟨L, hL, hle⟩ := exists_unramSet_of_finite (A := k[X]) (K := K) {(α : AlgebraicClosure K)}
    (fun x hx => by rw [Finset.mem_singleton] at hx; exact hx ▸ α.2)
  have hαL : (α : AlgebraicClosure K) ∈ L :=
    hle (IntermediateField.subset_adjoin K _ (Finset.mem_coe.2 (Finset.mem_singleton_self _)))
  have haN : (α : AlgebraicClosure K) ^ N = algebraMap K (AlgebraicClosure K) a := by
    rw [← IntermediateField.coe_pow, ← ha]
    rfl
  have hdvd := fun π hπ => dvd_ord_of_unram0 hL hαL haN ha0 π hπ
  obtain ⟨u, b, hab⟩ := exists_eq_unit_mul_pow (R := k[X]) K ha0 hdvd
  obtain ⟨c, -, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (NeZero.pos N)
  have hβN : a = (algebraMap k[X] K (C d) * b) ^ N := by
    rw [hab, mul_pow, ← map_pow, ← C_pow, hd, hcu]
  have hβ0 : algebraMap k[X] K (C d) * b ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne N)] at hβN
    exact ha0 hβN
  have hβ0' : algebraMap K (maxUnram k[X] K) (algebraMap k[X] K (C d) * b) ≠ 0 := (_root_.map_ne_zero _).2 hβ0
  have hγ : (α / algebraMap K (maxUnram k[X] K) (algebraMap k[X] K (C d) * b)) ^ N = 1 := by
    rw [div_pow, ← ha, hβN, map_pow, div_self (pow_ne_zero N hβ0')]
  obtain ⟨ζ, hζ⟩ := exists_primitiveRoot_of_ne hN
  obtain ⟨i, -, hi⟩ := (isPrimitiveRoot_image K hζ).eq_pow_of_pow_eq_one hγ
  have hαe : α = algebraMap K (maxUnram k[X] K)
      ((algebraMap k[X] K (C ζ)) ^ i * (algebraMap k[X] K (C d) * b)) := by
    rw [map_mul, map_pow, hi, div_mul_cancel₀ _ hβ0']
  rw [hαe, AlgEquiv.commutes]

end Kum

section H1

end H1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPi1Geo_ChB =====
section

/-!
# S4-EtPi1Geo, part (2): the point at `∞` in its chart, and `trSep` through a test point

* `p1Chart_infPt`: the chart at `∞` is `chartA1'`; **`X_mem_p1Pt_infPt`**: `X ∈ p1Pt ∞` (else `p1Pt ∞` lies in
  `D(X) = range Spec(K[X] → K[X][1/X])`, and `chart_square` puts `∞` in the range of `chartA1`).
* `resA R x a`: the residue of `a : R` at a point `x` of `Spec R`; `resA_congr` (moving the point).
* **`trSep_resA`**: if `ψ : W ⟶ U'` hits `η` at `w`, a relation `a · b = b'` between residues read in `κ(w)` through
  `ψ ≫ j'` and `ψ ≫ i` holds for `trSep` (`subst`, `residueFieldMap_comp`, `sepO_algebraMap`).
* `sepE_symm_algebraMap`: `sepE⁻¹ (algebraMap A Ω a) = algebraMap (resA A η a)` at the generic point.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GalTr
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GenPt

section ChB

variable (K : Type) [Field K]

/-- **`X` vanishes at the point of the chart at `∞` over `∞`.** -/
theorem X_mem_p1Pt_infPt : (Polynomial.X : Polynomial K) ∈ (p1Pt K (P1.infPt K)).asIdeal := by
  by_contra h
  obtain ⟨u, hu⟩ : p1Pt K (P1.infPt K) ∈
      Set.range (PrimeSpectrum.comap (algebraMap (Polynomial K) (Lx K))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Lx K) (Polynomial.X : Polynomial K)]
    exact h
  have h1 := p1Chart_p1Pt K (P1.infPt K)
  rw [p1Chart_infPt] at h1
  have h2 : (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) ≫ chartA1' K) u =
      (Spec.map (CommRingCat.ofHom (betaA1 K)) ≫ chartA1 K) u := by rw [chart_square]
  have h3 : chartA1' K (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) u) =
      chartA1 K (Spec.map (CommRingCat.ofHom (betaA1 K)) u) := h2
  exact P1.infPt_not_mem_range K (Scheme.Hom.mem_opensRange.2
    ⟨Spec.map (CommRingCat.ofHom (betaA1 K)) u, h3.symm.trans ((congrArg (fun x => chartA1' K x) hu).trans h1)⟩)

end ChB

section Res

end Res

section TS

end TS

section SpE

end SpE

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_ChC =====
section

/-!
# S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`

`psiInf K : Spec K[X][1/X] ⟶ pullback (p1Chart ∞) chartA1` (from `chart_square`) hits `genEta` at the generic
point (`psiInf_w`); reading residues there (`psi_res_fst`, `psi_res_snd`) and `trSep_resA` give
**`iotaP1_inf_mul`**: `α(a) β(b) = β(b')` in `K[X][1/X]` ⇒ `ι(a) · b = b'` in `κ(η_{K[T]})`; hence
**`iotaP1_inf_X`** (`ι(X) · T = 1`), **`iotaP1_inf_C`** (`ι(c) = c`) and their `fracIso` forms
**`fracIso_symm_iotaP1_X`** (`ι(X) = 1/T` in `FK`) and **`fracIso_symm_iotaP1_C`**.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenTr

section ChC

variable (K : Type) [Field K]

theorem chart_w : Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) ≫ p1Chart K (P1.infPt K) =
    Spec.map (CommRingCat.ofHom (betaA1 K)) ≫ chartA1 K := by
  rw [p1Chart_infPt]
  exact chart_square K

/-- The overlap `Spec K[X][1/X]` in the pullback of the chart at `∞` and `chartA1`. -/
def psiInf : Spec (CommRingCat.of (Lx K)) ⟶ pullback (p1Chart K (P1.infPt K)) (chartA1 K) :=
  pullback.lift _ _ (chart_w K)

theorem psiInf_fst : psiInf K ≫ pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K) =
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) :=
  pullback.lift_fst _ _ _

theorem psiInf_snd : psiInf K ≫ pullback.snd (p1Chart K (P1.infPt K)) (chartA1 K) =
    Spec.map (CommRingCat.ofHom (betaA1 K)) :=
  pullback.lift_snd _ _ _

theorem psiInf_w {η : _}
    (hη : pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K) η = GenBr.genPt (Polynomial K)) :
    psiInf K (GenBr.genPt (Lx K)) = η :=
  (pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K)).isOpenEmbedding.injective (by
    rw [hη]
    show (psiInf K ≫ pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K)) (GenBr.genPt (Lx K)) = _
    rw [psiInf_fst]
    exact specMap_genPt K)

theorem psi_res_fst (a : Polynomial K) :
    ((psiInf K ≫ pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K)).residueFieldMap (GenBr.genPt (Lx K))).hom
      (resA (Polynomial K) ((psiInf K ≫ pullback.fst (p1Chart K (P1.infPt K)) (chartA1 K))
        (GenBr.genPt (Lx K))) a) = resA (Lx K) (GenBr.genPt (Lx K)) (algebraMap _ _ a) := by
  rw [Scheme.Hom.residueFieldMap_congr (psiInf_fst K), CommRingCat.hom_comp, RingHom.comp_apply, resA_congr]
  exact resA_specMap _ _ _

theorem psi_res_snd (b : Polynomial K) :
    ((psiInf K ≫ pullback.snd (p1Chart K (P1.infPt K)) (chartA1 K)).residueFieldMap (GenBr.genPt (Lx K))).hom
      (resA (Polynomial K) ((psiInf K ≫ pullback.snd (p1Chart K (P1.infPt K)) (chartA1 K))
        (GenBr.genPt (Lx K))) b) = resA (Lx K) (GenBr.genPt (Lx K)) (betaA1 K b) := by
  rw [Scheme.Hom.residueFieldMap_congr (psiInf_snd K), CommRingCat.hom_comp, RingHom.comp_apply, resA_congr]
  exact resA_specMap _ _ _

end ChC

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_InfC1 =====
section

/-!
# S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`

`∞`-chart, `Q := PP k[X] t∞`, finite Galois levels `L` of `Ω / κ0`:
* `fL L = rst_L ∘ conjK` and `fL_mem_inertia` (`II` lands in the inertia group of `Q_L`);
* `phiL L : II →* inertia(Q_L)`, `KL L := ker(II → inertia(Q_L) ⧸ G_1)`, **`isCyclic_KL`** (`II ⧸ KL L` cyclic),
  `mem_KL_iff`, **`KL_mono`** (`L₁ ≤ L₂ → KL L₂ ≤ KL L₁`);
* `pw_le_II`, `exists_pw_of_mem_W` (wild decomposition) and **`exists_level`** (open `V` contains `ker fL` for some `L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W Polynomial

variable (k : Type) [Field k] [IsAlgClosed k]

variable {p : ℕ} [Fact p.Prime] [CharP k p]

include p in
theorem exists_pw_of_mem_W (L : FL k) {σ : Gal (GenBr.genPt k[X])}
    (hσ : fL k L σ ∈ AbsWild.W k (h0I k) (hkI k) L) :
    ∃ π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k), fL k L π = fL k L σ := by
  have : CharP (GenFrac.κ0 k[X]) p := AbsWild.charP_κ0 k[X] k p
  exact AbsWild.exists_pw_restr k[X] k (h0I k) (hkI k) (p := p) L hσ

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_H2KCj =====
section

/-!
# S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family

* For `γ : S → Γ` and families with `g ∈ J s ↔ γ_s⁻¹ g γ_s ∈ I s` on `Γ`: `cnjS` (`Γ ⊓ J s → Γ ⊓ I s`),
  `z1Cnj` (`c ↦ (h ↦ ρ γ_s (c (γ_s⁻¹ h γ_s)))`), `cnjP` (`(c, b) ↦ (c, ρ γ_s b_s - c γ_s)`), `piCnj_cx1` and
  **`h2KCnj : H2K ρ Γ I →ₗ H2K ρ Γ J`**, **`h2KCnj_bijective`**.
* For `σ : S' ≃ S`: **`h2KRe : H2K ρ Γ (I ∘ σ) ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

section Cnj

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}

variable (γ : S → Γ) (I J : S → Subgroup G)
  (hJ : ∀ (s : S) (g : Γ), (g : G) ∈ J s ↔ (((γ s)⁻¹ * g * γ s : Γ) : G) ∈ I s)

/-- Conjugation of cocycles: `c ↦ (h ↦ ρ γ_s (c (γ_s⁻¹ h γ_s)))`. -/
def z1Cnj (s : S) : Z1 ρ (Γ ⊓ I s) →ₗ[k] Z1 ρ (Γ ⊓ J s) where
  toFun c := ⟨fun h => ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s h)), (mem_Z1 ρ _ _).2
    ⟨(((mem_Z1 ρ _ _).1 c.2).1.comp_continuous (continuous_cnjS Γ γ I J hJ s)).comp (ρ (γ s)),
      fun a b => by
        show ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s (a * b))) =
          ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s a)) +
            ρ a (ρ (γ s) ((c : (Γ ⊓ I s : Subgroup G) → M) (cnjS Γ γ I J hJ s b)))
        rw [map_mul, ((mem_Z1 ρ _ _).1 c.2).2, map_add, rho_cnjS]⟩⟩
  map_add' c d := Subtype.ext (funext fun h => map_add (ρ (γ s)) _ _)
  map_smul' r c := Subtype.ext (funext fun h => map_smul (ρ (γ s)) r _)

/-- Conjugation on the boundary terms. -/
def piCnj : ((s : S) → Z1 ρ (Γ ⊓ I s)) →ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ J s)) :=
  LinearMap.pi fun s => z1Cnj ρ Γ γ I J hJ s ∘ₗ LinearMap.proj s

theorem piCnj_apply (x : (s : S) → Z1 ρ (Γ ⊓ I s)) (s : S) :
    piCnj ρ Γ γ I J hJ x s = z1Cnj ρ Γ γ I J hJ s (x s) := rfl

end Cnj

section Re

end Re

end RamanujanPetersson.EtH2C

end

end


