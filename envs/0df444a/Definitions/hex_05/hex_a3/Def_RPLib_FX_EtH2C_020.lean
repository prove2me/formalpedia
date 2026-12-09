-- Prove2me | Definitions.hex_05.hex_a3.Def_RPLib_FX_EtH2C_020
-- name    : RPLib_FX_EtH2C_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:18:06.75037+00:00
-- url     : https://prove2.me/theorems/05a39dfe-d2dd-5281-8df1-a4d2214dfefc
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 020
-- statement:
--   File 020 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_GmRoot`: S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
--   * `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
--   * `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_81.hex_e3.Def_RPLib_FX_EtH2C_018

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 020

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_GmRoot`: S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtPi1Geo_Ker`: S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`
* `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
* `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_SheafExt =====
section

/-!
# S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`

* `isRepExt_stalk`: the stalk at `x̄` of a short exact `0 → G → P → Λ_X → 0` is an extension of Galois
  representations (`unitCoord : (Λ_X)_x̄ ≅ Λ`);
* `extMap` (algebra): the map of extensions over `u : M₁ → M₂` in the coordinates `extIso`, with
  `extMap_equivariant`, `extMap_i`, `extMap_w`;
* `Realizes c f g w`: `w` lifts `1` and `σ w - w = f (c σ)` at the generic stalk;
* **`extClass_comp_eq`**: if `S₁` realizes `c₁`, `S₂` realizes `c₂` (`S₂` lisse in the middle) and `u_η̄ ∘ c₁ = c₂`,
  then `[S₁] ∘ u = [S₂]` in `Ext¹(Λ_X, G₂)`;
* `exists_iso_of_stalk`: lisse sheaves with equivariantly isomorphic generic stalks are isomorphic, with the given
  stalk map.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec

universe u

section Alg

end Alg

section General

end General

section Spec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

/-- **Comparison of extensions realizing cocycles** (`S₁` arbitrary, `S₂` with lisse middle term). -/
theorem extClass_comp_eq {G₁ G₂ P₁ P₂ : EtSh Λ (Spec (CommRingCat.of A))} (hG₁ : IsLisse Λ G₁)
    (hP₂ : IsLisse Λ P₂) {f₁ : G₁ ⟶ P₁} {g₁ : P₁ ⟶ unitSh Λ (Spec (CommRingCat.of A))} {hfg₁ : f₁ ≫ g₁ = 0}
    {f₂ : G₂ ⟶ P₂} {g₂ : P₂ ⟶ unitSh Λ (Spec (CommRingCat.of A))} {hfg₂ : f₂ ≫ g₂ = 0}
    (hS₁ : (ShortComplex.mk f₁ g₁ hfg₁).ShortExact) (hS₂ : (ShortComplex.mk f₂ g₂ hfg₂).ShortExact)
    {c₁ : Pi1 A K → stalk Λ G₁ (genPt A)} {c₂ : Pi1 A K → stalk Λ G₂ (genPt A)}
    {w₁ : stalk Λ P₁ (genPt A)} {w₂ : stalk Λ P₂ (genPt A)}
    (h₁ : Realizes A K c₁ f₁ g₁ w₁) (h₂ : Realizes A K c₂ f₂ g₂ w₂) (u : G₁ ⟶ G₂)
    (hu : ∀ τ, gs A u (c₁ τ) = c₂ τ) :
    (hS₁.extClass.comp (Abelian.Ext.mk₀ u) (add_zero 1) : H Λ G₂ 1) = hS₂.extClass := by
  have hR₁ := isRepExt_stalk (genPt A) hS₁
  have hR₂ := isRepExt_stalk (genPt A) hS₂
  have hw₁ : (unitCoord Λ (genPt A) ∘ₗ gs A g₁) w₁ = 1 := by
    rw [LinearMap.comp_apply, h₁.one, unitCoord_oneStalk]
  have hw₂ : (unitCoord Λ (genPt A) ∘ₗ gs A g₂) w₂ = 1 := by
    rw [LinearMap.comp_apply, h₂.one, unitCoord_oneStalk]
  have hc₁ : ∀ σ, extCocycle hR₁ w₁ σ = c₁ (genToPi1 A K σ) := fun σ =>
    hR₁.inj ((i_extCocycle hR₁ w₁ σ).trans (h₁.coc σ))
  have hc₂ : ∀ σ, extCocycle hR₂ w₂ σ = c₂ (genToPi1 A K σ) := fun σ =>
    hR₂.inj ((i_extCocycle hR₂ w₂ σ).trans (h₂.coc σ))
  have hT := extMap_equivariant hR₁ w₁ hw₁ hR₂ w₂ hw₂ (gs A u) (fun σ => galRep_natural Λ u (genPt A) σ)
    (fun σ => by rw [hc₁, hc₂, hu])
  obtain ⟨τ₂, hτ₂⟩ := EssSurj.full A hP₂ _ hT
  have hτ₂' : gs A τ₂ = extMap hR₁ w₁ hw₁ hR₂ w₂ hw₂ (gs A u) := hτ₂
  have h12 : f₁ ≫ τ₂ = u ≫ f₂ := stalk_faithful hG₁ hP₂.isLocConst (geomPtAt (genPt A)) (by
    rw [Functor.map_comp, Functor.map_comp]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, hτ₂]
    exact extMap_i hR₁ w₁ hw₁ hR₂ w₂ hw₂ (gs A u) m)
  have := hS₁.epi_g
  have hd : f₁ ≫ (τ₂ ≫ g₂ - g₁) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, h12, Category.assoc, hfg₂, comp_zero, hfg₁, sub_zero]
  have hz : hS₁.exact.desc (τ₂ ≫ g₂ - g₁) hd = 0 := by
    refine stalk_faithful (isLisse_unitSh (Λ := Λ) (X := Spec (CommRingCat.of A)))
      (isLisse_unitSh (Λ := Λ) (X := Spec (CommRingCat.of A))).isLocConst (geomPtAt (genPt A)) ?_
    rw [Functor.map_zero]
    refine stalk_unitSh_hom_ext Λ (genPt A) ?_
    rw [ModuleCat.hom_zero, LinearMap.zero_apply, ← h₁.one]
    show gs A (hS₁.exact.desc (τ₂ ≫ g₂ - g₁) hd) (gs A g₁ w₁) = 0
    rw [← gs_comp_apply, hS₁.exact.g_desc, gs_sub_apply, gs_comp_apply, hτ₂', extMap_w, h₂.one, h₁.one, sub_self]
  have h23 : τ₂ ≫ g₂ = g₁ := by
    have h := hS₁.exact.g_desc (τ₂ ≫ g₂ - g₁) hd
    rw [hz, comp_zero] at h
    exact sub_eq_zero.1 h.symm
  let φ : ShortComplex.mk f₁ g₁ hfg₁ ⟶ ShortComplex.mk f₂ g₂ hfg₂ :=
    { τ₁ := u, τ₂ := τ₂, τ₃ := 𝟙 _, comm₁₂ := h12.symm, comm₂₃ := h23.trans (Category.comp_id _).symm }
  exact (hS₁.extClass_naturality hS₂ φ).trans (Abelian.Ext.mk₀_id_comp _)

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GmRoot =====
section

/-!
# S4-EtCompact: Kummer theory of `G_m` (O8c, file M4a)

`R = k[X]_X`, `K = k(X)`, `E = K_U = maxUnram R K`, `Γ = π₁(G_m) = Gal(E/K)`.

* `LX.exists_root_X`: **`X^{1/N}` lies in `E`** (`N` invertible in `k`; `root_mem_maxUnram_of_dvd` with `M = K`,
  `X` a unit of `R`).
* `kchar_pow_left'`: `kchar (γ ^ j) = j • kchar γ`.
* **`LX.exists_kchar_eq_nsmul`**: for `k` algebraically closed, every Kummer character on `π₁(G_m)` is a multiple of
  the character of `X^{1/N}` (`α ^ N = c X^m b^N` by `dvd_ord_of_unram0` + units of `R`).
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr Kummer EtPi1

section Root

variable (k : Type) [Field k]

/-- **`X^{1/N}` is unramified over `k[X]_X`.** -/
theorem LX.exists_root_X {N : ℕ} [NeZero N] (hN : (N : k) ≠ 0) :
    ∃ γ : maxUnram (LX k) (RatFunc k),
      γ ^ N = algebraMap (RatFunc k) (maxUnram (LX k) (RatFunc k)) RatFunc.X := by
  have : IsDedekindDomain (integralClosure (LX k)
      (⊥ : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k)))) :=
    integralClosure.isDedekindDomain (A := LX k) (K := RatFunc k)
      (L := (⊥ : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))))
  have : IsFractionRing (integralClosure (LX k)
      (⊥ : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))))
      (⊥ : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))) :=
    integralClosure.isFractionRing_of_finite_extension (A := LX k) (RatFunc k) _
  obtain ⟨b, hb⟩ : ∃ b : integralClosure (LX k) (⊥ : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))),
      b = algebraMap (LX k) _ (algebraMap k[X] (LX k) X) := ⟨_, rfl⟩
  have hbu : IsUnit b := hb ▸ (LX.isUnit_algebraMap_X k).map _
  obtain ⟨a, ha⟩ : ∃ a : (⊥ : IntermediateField (RatFunc k) (AlgebraicClosure (RatFunc k))),
      a = algebraMap (integralClosure (LX k) _) _ b := ⟨_, rfl⟩
  have ha' : (a : AlgebraicClosure (RatFunc k)) = algebraMap (RatFunc k) _ RatFunc.X := by
    rw [ha, hb]
    show algebraMap (LX k) (AlgebraicClosure (RatFunc k)) (algebraMap k[X] (LX k) X) = _
    rw [IsScalarTower.algebraMap_apply (LX k) (RatFunc k) (AlgebraicClosure (RatFunc k)), LX.algebraMap_X]
  have ha0 : a ≠ 0 := by
    intro h
    have h2 : (a : AlgebraicClosure (RatFunc k)) = 0 := by rw [h]; rfl
    rw [ha', map_eq_zero_iff _ (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))).injective] at h2
    exact RatFunc.X_ne_zero h2
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (a : AlgebraicClosure (RatFunc k)) (NeZero.pos N)
  have hU : γ ∈ maxUnram (LX k) (RatFunc k) := by
    refine root_mem_maxUnram_of_dvd (LX k) (bot_mem_unramSet _ _) (LX.isUnit_natCast k hN) ha0 (fun v => ?_) hγ
    have hv : b ∉ v.asIdeal := fun hm => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hbu)
    rw [ha, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
      IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.2 hv, WithZero.log_one]
    exact dvd_zero _
  refine ⟨⟨γ, hU⟩, Subtype.ext ?_⟩
  rw [IntermediateField.coe_pow]
  exact hγ.trans ha'

end Root

section KPow

end KPow

section Kum

end Kum

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_InGal =====
section

/-!
# S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart

Abstract setting of `GenBr.toPi1`: `Ω` separably closed over `κ`, `K → κ` onto, `emb : K_U → Ω`. For a base ring
`R0 → K` let `B = integralClosure R0 Ω` and `C = proChart A K R0 = integralClosure R0 K_U` (so `emb : C → B`).
For a prime `𝔓` of `B` with `P' = 𝔓 ∩ C`:

* `toPi1_mem_inertia`: if `σ ∈ Gal(Ω/κ)` stabilizes `𝔓` and `B/𝔓` is the image of `R0`, then `toPi1 σ ∈ I(P')`;
* **`exists_lift_stab`**: every `g ∈ π₁` fixing `P'` lifts to `σ ∈ Gal(Ω/κ)` stabilizing `𝔓` (transitivity of the
  profinite group `Gal(Ω/E_κ)` on the primes of `B` over `P'`, `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`).
-/

set_option autoImplicit false

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtCompact.InGal

open RamanujanPetersson RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.CurveCoh

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]
variable (Ω : Type) [Field Ω] [Algebra K Ω] [IsSepClosed Ω]
variable (κ : Type) [Field κ] [Algebra K κ] [Algebra κ Ω] [IsScalarTower K κ Ω]
variable (R0 : Type) [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [Algebra R0 κ] [Algebra R0 Ω] [IsScalarTower R0 K Ω] [IsScalarTower R0 κ Ω]

/-- **Stabilizers of `𝔓` restrict into the inertia of `P' = 𝔓 ∩ C`** when `B/𝔓` is the image of `R0`. -/
theorem toPi1_mem_inertia (PP : Ideal (integralClosure R0 Ω)) (σ : Ω ≃ₐ[κ] Ω) (hσ : σ • PP = PP)
    (hres : ∀ b : integralClosure R0 Ω, ∃ r : R0, b - algebraMap R0 (integralClosure R0 Ω) r ∈ PP) :
    toPi1 A K Ω κ σ ∈ (PP.comap (embC A K Ω R0)).inertia (Pi1 A K) := by
  refine AddSubgroup.mem_inertia.2 fun c => ?_
  show embC A K Ω R0 (toPi1 A K Ω κ σ • c - c) ∈ PP
  rw [map_sub, embC_toPi1]
  obtain ⟨r, hr⟩ := hres (embC A K Ω R0 c)
  have hfix : σ • algebraMap R0 (integralClosure R0 Ω) r = algebraMap R0 (integralClosure R0 Ω) r :=
    Subtype.ext (fix_R0 Ω κ R0 σ r)
  have h1 : σ • (embC A K Ω R0 c - algebraMap R0 (integralClosure R0 Ω) r) ∈ PP := by
    rw [← hσ]
    exact Ideal.smul_mem_pointwise_smul σ _ PP hr
  rw [smul_sub, hfix] at h1
  have := PP.sub_mem h1 hr
  rwa [sub_sub_sub_cancel_right] at this

section Lift

variable (h : Function.Surjective (algebraMap K κ))

attribute [local instance high] algCB

attribute [local instance high] smulCB

variable [IsGalois κ Ω]

attribute [local instance] isInvariant_CB

attribute [local instance] topB

omit [IsGalois κ Ω] in
theorem comap_smul (σ : Ω ≃ₐ[κ] Ω) (PP : Ideal (integralClosure R0 Ω)) :
    (σ • PP).comap (embC A K Ω R0) = toPi1 A K Ω κ σ • PP.comap (embC A K Ω R0) := by
  ext c
  rw [Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Ideal.mem_comap, ← map_inv, embC_toPi1]

end Lift

end RamanujanPetersson.EtCompact.InGal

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

/-- The prime `𝔓' = Φ(𝔓)` of `integralClosure k[X] Ω_η` over `s`. -/
def PPq : Ideal (integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :=
  (PP (Polynomial k) (p1Pt k s)).comap (phiB j s hΦ).symm

instance PPq_isPrime : (PPq j s hΦ).IsPrime := by
  unfold PPq
  infer_instance

theorem mem_PPq (b : integralClosure (Polynomial k) (SeparableClosure (GenBr.genField A))) :
    b ∈ PPq j s hΦ ↔ (phiB j s hΦ).symm b ∈ PP (Polynomial k) (p1Pt k s) := Iff.rfl

/-- The prime `P_s = 𝔓' ∩ C` of the pro-chart `C = proChart A K k[X]`. -/
def chartPrime : Ideal (CurveCoh.proChart A K (Polynomial k)) :=
  (PPq j s hΦ).comap (InGal.embC A K (SeparableClosure (GenBr.genField A)) (Polynomial k))

end Gen

section Rep

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtPi1Geo_Ker =====
section

/-!
# S4-EtPi1Geo, part (2): the chart prime at `∞` lies over `(X)`

* `chi_eq_zero_iff`: the ring map `chi t : R → Ω_t` of the geometric point at `t` has kernel `t`.
* `algebraMap_mem_chartPrime`: `a ∈ p1Pt s ⟹ a ∈ P_s` (`Inert.chartPrime`, the prime of the pro-chart).
* `algebraMap_notMem_chartPrime_inf`: at `s = ∞`, a polynomial with `P(0) ≠ 0` is not in `P_∞`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.Inert RamanujanPetersson.EtCompact.PushBC
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.EtCompact.InGal Polynomial

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

section Rho

end Rho

section Chart

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)
  [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)]
  [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))]
  [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))]
  (hΦ : ∀ a : Polynomial k, phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) =
    algebraMap (Polynomial k) (SeparableClosure (GenBr.genField A)) a)

theorem chartPrime_isPrime : (chartPrime K j s hΦ).IsPrime := by
  unfold chartPrime
  infer_instance

end Chart

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_PhiB =====
section

/-!
# S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart

* `cocOf`: for `f : M₁ ↪ M₂` equivariant and `y ∈ M₂` with `σy - y ∈ f(M₁)`, the cocycle `σ ↦ f⁻¹(σy - y)` on `Γ`
  (`cocOf_mem_Z1`: locally constant once `y` has an open stabiliser), `cocOf_sub`, `fixed_of_cob`;
* `stalk_push_inj/_exact/_surj`: the generic stalk of `j_*` of a short exact sequence on `U` is short exact;
* **`exists_phiB`**: on a chart `(A, t)`, for `Γ ⊇ II A t`, a map `Φ : Hom(Λ, j_* Q) → H¹(Γ, (j_* G)_η̄)` with
  `Φ c = Φ c' → (c - c')_t̄ (1)` lifts through `(j_* I)_t̄` (LOC1, `exists_lift_of_gen'`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Topology

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Coc

end Coc

section Gen

end Gen

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]
  {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]
  [IsIntegrallyClosed A] [IsNoetherianRing A] [Nonempty U]

include k ht in
/-- **FL (d)** on a chart: for any `Γ ⊇ II A t`, a map `Φ` to `H¹(Γ, (j_* G)_η̄)` whose fibres consist of
sections with liftable difference germs at `t̄`. -/
theorem exists_phiB (S : ShortComplex (EtSh Λ U)) (hS : S.ShortExact) (hG : IsLisse Λ S.X₁)
    (Γ : Subgroup (Gal (GenBr.genPt A))) (hΓ : II A t ≤ Γ) :
    ∃ Φ : (unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push j Λ).obj S.X₃) →
        H1 (galRep Λ ((push j Λ).obj S.X₁) (GenBr.genPt A)) Γ,
      ∀ c c', Φ c = Φ c' → ∃ y, (((geomPtAt t).stalkF Λ).map ((push j Λ).map S.g)).hom y =
        (((geomPtAt t).stalkF Λ).map (c - c')).hom (oneStalk Λ t) := by
  obtain ⟨u0, hu0⟩ : GenBr.genPt A ∈ Set.range j :=
    GenTr.genPt_mem A _ j.isOpenEmbedding.isOpen_range (Set.range_nonempty _)
  set f := (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.f)).hom
  set g := (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.g)).hom
  have hf : Function.Injective f := stalk_push_inj j u0 _ hu0 hS
  have hex : ∀ y, g y = 0 → ∃ m, f m = y := stalk_push_exact j u0 _ hu0 hS
  have hsurj : Function.Surjective g := stalk_push_surj j u0 _ hu0 hS
  have hequiv : ∀ (σ : Gal (GenBr.genPt A)) (m : stalk Λ ((push j Λ).obj S.X₁) (GenBr.genPt A)),
      f (galRep Λ _ (GenBr.genPt A) σ m) = galRep Λ _ (GenBr.genPt A) σ (f m) := fun σ m =>
    LinearMap.congr_fun (galRep_natural Λ ((push j Λ).map S.f) (GenBr.genPt A) σ) m
  have hequiv2 : ∀ (σ : Gal (GenBr.genPt A)) (m : stalk Λ ((push j Λ).obj S.X₂) (GenBr.genPt A)),
      g (galRep Λ _ (GenBr.genPt A) σ m) = galRep Λ _ (GenBr.genPt A) σ (g m) := fun σ m =>
    LinearMap.congr_fun (galRep_natural Λ ((push j Λ).map S.g) (GenBr.genPt A) σ) m
  have hgf : ∀ m, g (f m) = 0 := fun m => by
    change (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.f) ≫
      ((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map S.g)).hom m = 0
    rw [← Functor.map_comp, ← Functor.map_comp, S.zero, Functor.map_zero, Functor.map_zero]
    rfl
  -- the generic germ of `c` and a chosen lift
  let q : (unitSh Λ (Spec (CommRingCat.of A)) ⟶ (push j Λ).obj S.X₃) → stalk Λ ((push j Λ).obj S.X₃) (GenBr.genPt A) :=
    fun c => (((geomPtAt (GenBr.genPt A)).stalkF Λ).map c).hom (oneStalk Λ (GenBr.genPt A))
  have hq : ∀ c (σ : Gal (GenBr.genPt A)), galRep Λ _ (GenBr.genPt A) σ (q c) = q c := fun c σ => by
    have e := LinearMap.congr_fun (galRep_natural Λ c (GenBr.genPt A) σ) (oneStalk Λ (GenBr.genPt A))
    simp only [LinearMap.comp_apply, galRep_unitSh, LinearMap.id_apply] at e
    exact e.symm
  choose yh hyh using fun c => hsurj (q c)
  have hrange : ∀ c (σ : Γ), galRep Λ _ (GenBr.genPt A) σ (yh c) - yh c ∈ LinearMap.range f := fun c σ => by
    obtain ⟨m, hm⟩ := hex (galRep Λ _ (GenBr.genPt A) σ (yh c) - yh c) (by rw [map_sub, hequiv2, hyh, hq, sub_self])
    exact ⟨m, hm⟩
  have hZ : ∀ c, cocOf (galRep Λ _ (GenBr.genPt A)) Γ f hf (yh c) (hrange c) ∈
      Z1 (galRep Λ ((push j Λ).obj S.X₁) (GenBr.genPt A)) Γ := fun c => by
    obtain ⟨H, hH, hHy⟩ := exists_open_fix Λ _ (GenBr.genPt A) (yh c)
    exact cocOf_mem_Z1 _ _ _ f hf hequiv _ _ H hH hHy
  refine ⟨fun c => H1.mk (galRep Λ ((push j Λ).obj S.X₁) (GenBr.genPt A)) Γ ⟨_, hZ c⟩,
    fun c c' hcc => ?_⟩
  have hd := (Submodule.Quotient.eq _).1 hcc
  obtain ⟨-, m, hm0⟩ := (mem_B1 _ _ _).1 hd
  have hyy : ∀ σ : Γ, galRep Λ _ (GenBr.genPt A) σ (yh c - yh c') - (yh c - yh c') ∈ LinearMap.range f := fun σ => by
    rw [map_sub, sub_sub_sub_comm]
    exact Submodule.sub_mem _ (hrange c σ) (hrange c' σ)
  have hm : ∀ σ : Γ, cocOf (galRep Λ _ (GenBr.genPt A)) Γ f hf (yh c - yh c') hyy σ =
      galRep Λ ((push j Λ).obj S.X₁) (GenBr.genPt A) σ m - m := fun σ => by
    rw [cocOf_sub _ _ f hf _ _ (hrange c) (hrange c') hyy]
    exact hm0 σ
  have hfix := fixed_of_cob _ _ _ f hf hequiv _ hyy m hm
  refine exists_lift_of_gen' k A t ht j S hS hG (c - c') (yh c - yh c' - f m) ?_ ?_
  · rw [mem_invII]
    intro σ hσ
    exact hfix ⟨σ, hΓ hσ⟩
  · change g (yh c - yh c' - f m) = _
    rw [map_sub, map_sub, hyh, hyh, hgf, sub_zero, Functor.map_sub, ModuleCat.hom_sub, LinearMap.sub_apply]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Tm =====
section

/-!
# S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic

Generic `Swan.LocData G L` (valuation `v`, uniformizer `ϖ`) with a field of constants `k → L` that approximates every
integral element mod `𝔭` (`hres`) and has nonnegative valuation (`hv0`):
* `uT σ = σ ϖ · ϖ⁻¹` (a unit), `tameC σ ∈ k` the constant with `v(uT σ - tameC σ) ≥ 1`;
* **`tameChar : G →* kˣ`** with **`ker_tameChar : ker = G_1`** (`G_1 = ramFn.lower 1`);
* **`isCyclic_quot_lower`**: `G ⧸ G_1` is cyclic (`[Finite G]`).
Group theory used by the inflation argument (phase T, INF):
* **`exists_pow_mul_mem`**: `D ⧸ W` cyclic, `χ : D ↠ ℤ/N` trivial on `W`, `χ d = 0` ⇒ `d = y ^ N * w`, `w ∈ W`;
* `cocycle_pow`: `c (y ^ n) = Σ_{i<n} ρ(y)^i (c y)`; `sum_range_mul_eq_zero`: geometric sums collapse.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.AbsWild

section Gen

variable {G L k : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : Swan.LocData G L)
  [Field k] [Algebra k L]

variable (hres : ∀ x : L, 0 ≤ D.v x → ∃ c : k, 1 ≤ D.v (x - algebraMap k L c))

variable (hv0 : ∀ c : k, 0 ≤ D.v (algebraMap k L c))

include hres hv0

theorem tameC_eq_of (σ : G) {c : k} (hc : 1 ≤ D.v (uT D σ - algebraMap k L c)) : tameC D hres σ = c := by
  apply const_eq_of_close hv0
  have e : algebraMap k L (tameC D hres σ) - algebraMap k L c =
      (uT D σ - algebraMap k L c) - (uT D σ - algebraMap k L (tameC D hres σ)) := by ring
  rw [e]
  exact le_trans (le_min hc (tameC_spec D hres σ)) (D.v.map_sub _ _)

theorem tameC_one : tameC D hres (1 : G) = 1 :=
  tameC_eq_of D hres hv0 1 (by rw [uT_one, map_one, sub_self, AddValuation.map_zero]; exact le_top)

theorem tameC_eq_one_iff (σ : G) : tameC D hres σ = 1 ↔ σ ∈ D.ramFn.lower 1 := by
  rw [mem_lower_one_iff]
  constructor
  · intro h
    have := tameC_spec D hres σ
    rwa [h, map_one] at this
  · intro h
    exact tameC_eq_of D hres hv0 σ (by rwa [map_one])

end Gen

section Grp

end Grp

end RamanujanPetersson.EtH2C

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

/-- The inertia group of `Q_L`. -/
abbrev DL (L : FL k) : Subgroup (L ≃ₐ[GenFrac.κ0 k[X]] L) :=
  (AbsWild.QL (GenPt.PP k[X] (tInf k)) L).inertia (L ≃ₐ[GenFrac.κ0 k[X]] L)

variable {k} in
theorem fL_eq_of_le {L₁ L₂ : FL k} (h : L₁ ≤ L₂) {σ σ' : Gal (GenBr.genPt k[X])}
    (he : fL k L₂ σ = fL k L₂ σ') : fL k L₁ σ = fL k L₁ σ' :=
  AbsWild.rst_eq_of_le h he

variable {p : ℕ} [Fact p.Prime] [CharP k p]

/-- **Level of an open subgroup.** -/
theorem exists_level (V : Subgroup (Gal (GenBr.genPt k[X]))) (hV : IsOpen (V : Set (Gal (GenBr.genPt k[X])))) :
    ∃ L : FL k, ∀ x, fL k L x = 1 → x ∈ V := by
  obtain ⟨L, hL⟩ := @EtH2W.PiA.exists_fgal_of_open _ _ (GenFrac.κ0 k[X]) (GenPt.genS k[X]).Ω _ _ _ _ _
    (AbsWild.algKS k[X]) (AbsWild.isGalois_KS k[X]) V hV (GenPt.sepE k[X])
  exact ⟨L, fun x hx => hL x (AbsWild.conjK k[X] x)
    (fun z => by
      rw [AbsWild.conjK_apply]
      exact congrArg (fun w => GenPt.sepE k[X] (x w)) ((GenPt.sepE k[X]).symm_apply_apply z)) hx⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin3 =====
section

/-!
# S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite

* `h1KFun : H1K → Π_s H¹(Γ ⊓ I s)` is injective (`h1KFun_injective`), so `H1K` is finite when `S` and the local
  `H¹` are (`finite_H1K_of`);
* `h1Pull`: along a continuous surjective compatible `f : A₁ →* A₂`, `H¹(A₂) ↪ H¹(A₁)` (`finite_H1_of_pull`);
* **`finite_H1K_A1`**: for `ρ` of `π₁(A¹)` with open kernel on a finite `M` (`Λ` killed by `l ^ m`, `l ≠ p`),
  `H1K ρ ⊤ (I∞)` is finite (pull back to `II` along `ψ∞`, `finite_H1II`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx Polynomial

section Gen

end Gen

section Pull

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  (ρ₁ : Representation k G₁ M) (ρ₂ : Representation k G₂ M) {A₁ : Subgroup G₁} {A₂ : Subgroup G₂}
  (f : A₁ →* A₂) (hf : Continuous f) (hρf : ∀ a : A₁, ρ₂ (f a) = ρ₁ a)

theorem h1Pull_injective (hs : Function.Surjective f) : Function.Injective (h1Pull ρ₁ ρ₂ f hf hρf) := by
  rw [← LinearMap.ker_eq_bot, h1Pull, Submodule.ker_liftQ_eq_bot]
  intro c hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply] at hc
  change Submodule.Quotient.mk _ = 0 at hc
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_B1] at hc
  obtain ⟨-, m, hm⟩ := hc
  rw [Submodule.mem_comap, mem_B1]
  refine ⟨c.2, m, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := hs b
  show (c : A₂ → M) (f a) = ρ₂ (f a) m - m
  rw [hρf]
  exact hm a

include hf hρf in
theorem finite_H1_of_pull (hs : Function.Surjective f) [Finite (H1 ρ₁ A₁)] : Finite (H1 ρ₂ A₂) :=
  Finite.of_injective _ (h1Pull_injective ρ₁ ρ₂ f hf hρf hs)

end Pull

section A1

end A1

end RamanujanPetersson.EtH2C

end

end


