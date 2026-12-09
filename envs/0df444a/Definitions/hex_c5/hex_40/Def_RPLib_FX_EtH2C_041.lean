-- Prove2me | Definitions.hex_c5.hex_40.Def_RPLib_FX_EtH2C_041
-- name    : RPLib_FX_EtH2C_041
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:35:07.305659+00:00
-- url     : https://prove2.me/theorems/c540a113-0ba3-54ea-9f1f-cd4b5c6f0a64
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 041
-- statement:
--   File 041 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtPi1Geo_FmP`: S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_2f.hex_38.Def_RPLib_FX_EtH2C_034
import Definitions.hex_3b.hex_9f.Def_RPLib_FX_EtH2C_036

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 041

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
* `S4.Def_RP_EtPi1Geo_FmP`: S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`
* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
* `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPi1Geo_Fm =====
section

/-!
# S4-EtPi1Geo, part (2): the prime matching at `∞`

Given a ring isomorphism `ι : K_U ≃ K_U^{F_q}` (`maxUnram A K ≃+* maxUnram R_fin 𝔽_q(T)`) carrying the chart
algebra at `∞` into `R_∞`-integral elements (`hgen`) and `s ↦ s(1/T)` on `𝔽_q[u]` (`hev`), `fMap` maps the
`K`-pro-chart `proChart A K k[X]` into the `𝔽_q`-pro-chart at `∞`; **`primeInf`** (`locIdeal` of the chart
prime `P_∞`) is a boundary prime of `𝔽_q(T)` and, for `r` compatible with `ι`, **`mem_inertia_primeInf_iff`**:
`r σ ∈ I(primeInf) ↔ σ ∈ I(P_∞)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  Polynomial CurveCoh Places

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j (P1.infPt k) (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]
  (ι : maxUnram A K ≃+* MF Fq)
  (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (algebraMap (Polynomial k) (maxUnram A K) a)))
  (hev : ∀ s : Fq[X], ι (algebraMap (Polynomial k) (maxUnram A K) (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s))

/-- **The boundary prime of `𝔽_q(T)` over the chart prime `P_∞`.** -/
def primeInf : Ideal (BInf Fq) :=
  locIdealP (fMap K Fq ι hgen) (SmInf K) (chartPrime K j (P1.infPt k) hΦ) (hloc_fMap K Fq ι hgen hev)

theorem isBdryPrime_primeInf : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))
    (primeInf K j hΦ Fq ι hgen hev) := by
  haveI := chartPrime_isPrime K j (P1.infPt k) hΦ
  refine ⟨locIdealP_isPrime _ (fMap_injective K Fq ι hgen) (hS_inf K j hΦ), fun h => ?_⟩
  have hmem : fMap K Fq ι hgen (algebraMap (Polynomial k) _ X) ∈ primeInf K j hΦ Fq ι hgen hev :=
    ⟨1, (SmInf K).one_mem, _, algebraMap_mem_chartPrime K j (P1.infPt k) hΦ X (X_mem_p1Pt_infPt k),
      by rw [map_one, one_mul]⟩
  rw [h, Ideal.mem_bot] at hmem
  have h1 : (((fMap K Fq ι hgen (algebraMap (Polynomial k) _ X) : BInf Fq) : MF Fq) :
      AlgebraicClosure (RatFunc Fq)) = 0 := by
    rw [hmem]
    rfl
  have h2 := hev X
  rw [Polynomial.map_X] at h2
  rw [coe_fMap] at h1
  change ((ι (algebraMap (Polynomial k) (maxUnram A K) X) : MF Fq) : AlgebraicClosure (RatFunc Fq)) = 0 at h1
  rw [h2, coe_algebraMap_phiR, evI_apply, eval₂_X] at h1
  exact (_root_.map_ne_zero _).2 (inv_ne_zero RatFunc.X_ne_zero) h1

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_FmP =====
section

/-!
# S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`

`Fm` with the chart algebra at `∞` of `Inert.inertP1` (the base map `iotaP1 j ∞`, as `chartM`) in place of
instance variables: **`isBdryPrime_primeP1`** and **`mem_inertP1_inf_iff`**:
`σ ∈ inertP1 K j ∞ ↔ r σ ∈ I(primeP1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.GenPt
  Polynomial CurveCoh Places

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j]
  (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]

variable (ι : maxUnram A K ≃+* MF Fq)
  (hgen : ∀ a : Polynomial k, IsIntegral (Rinf Fq (RatFunc Fq)) (ι (chartM K j a)))
  (hev : ∀ s : Fq[X], ι (chartM K j (s.map (algebraMap Fq k))) =
    algebraMap (Rinf Fq (RatFunc Fq)) (MF Fq) (phiR Fq s))

/-- The boundary prime of `𝔽_q(T)` over the chart prime `P_∞` of `j`. -/
def primeP1 : Ideal (BInf Fq) :=
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j (P1.infPt k)).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j (P1.infPt k))).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j (P1.infPt k))).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j (P1.infPt k) a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  primeInf K j (fun a => (iotaP1_spec j (P1.infPt k) a).symm) Fq ι hgen hev

theorem isBdryPrime_primeP1 : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))
    (primeP1 K j Fq ι hgen hev) := by
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j (P1.infPt k)).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j (P1.infPt k))).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j (P1.infPt k))).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j (P1.infPt k) a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isBdryPrime_primeInf K j (fun a => (iotaP1_spec j (P1.infPt k) a).symm) Fq ι hgen hev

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

theorem isCyclic_KL (L : FL k) : IsCyclic (GenPt.II k[X] (tInf k) ⧸ KL k L) := by
  have hinj := QuotientGroup.kerLift_injective ((QuotientGroup.mk' (WL k L)).comp (phiL k L))
  have := isCyclic_inertia_quot k (h0I k) (hkI k) L
  exact (MonoidHom.ofInjective hinj).isCyclic.2 inferInstance

theorem mem_KL_iff (L : FL k) (σ : GenPt.II k[X] (tInf k)) :
    σ ∈ KL k L ↔ fL k L σ ∈ AbsWild.W k (h0I k) (hkI k) L := by
  rw [KL, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact (AbsWild.mem_W_iff k (h0I k) (hkI k) L (phiL k L σ)).symm

theorem KL_le_comap (L : FL k) : KL k L ≤ (WL k L).comap (phiL k L) := fun σ hσ => by
  rw [Subgroup.mem_comap]
  rw [KL, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hσ
  exact hσ

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin2 =====
section

/-!
# S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`

`II = GenPt.II k[X] t∞` (absolute inertia at `∞`), `ρ` a representation of `Gal(genPt k[X])` with open kernel on a
finite `M`, `Λ` killed by `l ^ m` (`l ≠ p`).
* `exists_level_z1`: a cocycle vanishes on `ker f_L` for some level `L`;
* `z1_KL_eq_zero`: a cocycle vanishing on `Pw` vanishes on `K_{L'}` for all large `L'`;
* `exists_rep_pw`: every class has a representative vanishing on `Pw` (`exists_cobdry_pro`, `proUnit_pw`);
* **`finite_H1II`** / **`card_H1II_le`** (pigeonhole: on a common level `L`, `c ↦ c(g_L)` is injective, `g_L`
  a generator of the cyclic `II ⧸ K_L`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.CurveCoh Polynomial

variable (k : Type) [Field k] [IsAlgClosed k] {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ (Gal (GenBr.genPt k[X])) M)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

include p in
theorem z1_KL_eq_zero {c : GenPt.II k[X] (tInf k) → M} (hc : c ∈ Z1 ρ (GenPt.II k[X] (tInf k)))
    (hPw : ∀ (π : Gal (GenBr.genPt k[X])) (hπ : π ∈ AbsWild.Pw k[X] k (h0I k) (hkI k)),
      c ⟨π, pw_le_II k hπ⟩ = 0) :
    ∃ L : FL k, ∀ L' : FL k, L ≤ L' → ∀ x ∈ KL k L', c x = 0 := by
  obtain ⟨L, hL⟩ := exists_level_z1 k ρ hc
  refine ⟨L, fun L' hLL' x hx => ?_⟩
  obtain ⟨π, hπ, hπx⟩ := exists_pw_of_mem_W k (p := p) L' ((mem_KL_iff k L' x).1 hx)
  have hy : fL k L (((⟨π, pw_le_II k hπ⟩ : GenPt.II k[X] (tInf k))⁻¹ * x : GenPt.II k[X] (tInf k)) :
      Gal (GenBr.genPt k[X])) = 1 := by
    show fL k L (π⁻¹ * (x : Gal (GenBr.genPt k[X]))) = 1
    rw [map_mul, map_inv, fL_eq_of_le hLL' hπx, inv_mul_cancel]
  have hcy := hL _ hy
  have hxe : x = (⟨π, pw_le_II k hπ⟩ : GenPt.II k[X] (tInf k)) *
      ((⟨π, pw_le_II k hπ⟩ : GenPt.II k[X] (tInf k))⁻¹ * x) := (mul_inv_cancel_left _ _).symm
  rw [hxe, ((mem_Z1 ρ _ c).1 hc).2, hPw π hπ, hcy, map_zero, add_zero]

end RamanujanPetersson.EtH2C

end

end


