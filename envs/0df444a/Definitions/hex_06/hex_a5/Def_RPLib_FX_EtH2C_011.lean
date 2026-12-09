-- Prove2me | Definitions.hex_06.hex_a5.Def_RPLib_FX_EtH2C_011
-- name    : RPLib_FX_EtH2C_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:07:03.82516+00:00
-- url     : https://prove2.me/theorems/06a5ed57-b2a6-5378-ba58-f0dcaf3e28fc
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 011
-- statement:
--   File 011 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtSheaves_Cut`: S4-EtSheaves, part 19: `i_*` for closed immersions and the cut sequence
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_LFq`: S4-EtCompact, part 57: local factorisation through a point (F7e2 of plan v5)
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
--   * `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
--   * `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
--   * `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
--   * `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
--   * `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
--   * `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_72.hex_32.Def_RPLib_FX_EtH2C_008
import Definitions.hex_7a.hex_f5.Def_RPLib_FX_EtH2C_009

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 011

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtSheaves_Cut`: S4-EtSheaves, part 19: `i_*` for closed immersions and the cut sequence
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_LFq`: S4-EtCompact, part 57: local factorisation through a point (F7e2 of plan v5)
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_AbsWild_PEl`: S4-AbsWild, part 4 (PEl): `W L Q` is the set of `p`-elements of the inertia group of `Q_L`
* `S4.Def_RP_AbsWild_Rst`: S4-AbsWild, part 5 (Rst): restriction from `Gal(Ω/K)` to the finite levels
* `S4.Def_RP_EtPi1Geo_ChA`: S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap
* `S4.Def_RP_EtH2C_Loc1`: S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift
* `S4.Def_RP_EtH2C_TrB`: S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base
* `S4.Def_RP_EtH2C_Tm`: S4-EtH2-C phase T (Tm): the tame character of local data, and `G / G_1` is cyclic
* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
* `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
* `S4.Def_RP_EtH2C_Up`: S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtSheaves_Cut =====
section

/-!
# S4-EtSheaves, part 19: `i_*` for closed immersions and the cut sequence

For a closed immersion `i : Z ⟶ X`, base change `etPull i` is locally full (part 16) and cover
dense (part 18). Hence `i_*` is fully faithful, `i^* i_* ≅ 𝟭`, the stalks of `F ⟶ i_* i^* F` at
the points of `Z` are isomorphisms, and `0 → j_! j^* F → F → i_* i^* F → 0` is exact for the
open complement `j` of `i`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtSheaves

universe u

variable (Λ : Type u) [CommRing Λ] {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- **The cut sequence** `0 → j_! j^* F → F → i_* i^* F → 0` for a closed immersion `i` with
open complement `j`. -/
theorem cut_exact (F : EtSh Λ X) :
    (cutComplex Λ i (complOpens i).ι (disjoint_complOpens i) F).ShortExact :=
  cut_shortExact Λ i F

end RamanujanPetersson.EtSheaves

end

end

-- ===== S4.Def_RP_EtCompact_P1Exc =====
section

/-!
# S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)

General facts:
* `Hmap_zero_injective`: `H^0(X, -)` sends monomorphisms to injections; so `extO` is injective in degree 0.
* `cutUnivIso : cut univ F ≅ F`; `cutRangeIso i F : cut (range i) F ≅ i_* i^* F` for a closed immersion `i`
  (from the EtSheaves cut sequence), hence `hcRangeEquiv : H^n_c(range i, F) ≃+ H^n(Z, i^* F)`.
* The point scheme `Spec κ(y)` of a point `y`: `Spec κ(y) ⟶ Spec κ(y)`'s residue map is an isomorphism and
  `κ(pt) ≅ κ(y)`; for `κ(y)` algebraically closed, `H^(n+1)(Spec κ(y), -) = 0` (`H_ptOf_eq_zero`), so
  `H^(n+1)_c({y}, F) = 0` for every closed point `y` with algebraically closed residue field (`hc_closedPt_eq_zero`).

On `P^1_K` (`K` algebraically closed), with `S = univ` and `O = A^1 = D₊(X₀)` (`S \ O = {∞}`), the excision sequence
gives: `extO : H^m_c(A^1 ⊆ P^1, F) → H^m(P^1, cut univ F)` is bijective for `m ≥ 2`, surjective for `m = 1` and
injective for `m = 0` (`P1.extO_bijective`, `P1.extO_one_surjective`, `extO_zero_injective`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

section General

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Closed

variable {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- **`cut (range i) F ≅ i_* i^* F`** for a closed immersion `i`. -/
def cutRangeIso (F : EtSh Λ X) : cut Λ (Set.range i) F ≅ (push i Λ).obj ((pull i Λ).obj F) :=
  haveI := (cut_exact Λ i F).epi_g
  cutClosedIso i.isClosedEmbedding.isClosed_range F ≪≫ eqToIso (congrArg (fun V => quotCut Λ V F) (cutCompl_range i)) ≪≫
    IsColimit.coconePointUniqueUpToIso
      (cokernelIsCokernel (cutComplex Λ i (complOpens i).ι (disjoint_complOpens i) F).f)
      (cut_exact Λ i F).exact.gIsCokernel

end Closed

end General

section Point

end Point

section P1

end P1

end RamanujanPetersson.EtCompact

end

end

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

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M₁ M₂ E₁ E₂ : Type*} [AddCommGroup M₁] [Module Λ M₁]
  [AddCommGroup M₂] [Module Λ M₂] [AddCommGroup E₁] [Module Λ E₁] [AddCommGroup E₂] [Module Λ E₂]
  {ρ₁ : Representation Λ G M₁} {ρ₂ : Representation Λ G M₂} {ρE₁ : Representation Λ G E₁}
  {ρE₂ : Representation Λ G E₂} {i₁ : M₁ →ₗ[Λ] E₁} {i₂ : M₂ →ₗ[Λ] E₂} {p₁ : E₁ →ₗ[Λ] Λ} {p₂ : E₂ →ₗ[Λ] Λ}

variable (h₁ : IsRepExt ρ₁ ρE₁ i₁ p₁) (w₁ : E₁) (hw₁ : p₁ w₁ = 1) (h₂ : IsRepExt ρ₂ ρE₂ i₂ p₂) (w₂ : E₂)
  (hw₂ : p₂ w₂ = 1) (u : M₁ →ₗ[Λ] M₂)

theorem extIso_extMap (v : E₁) :
    extIso h₂ w₂ hw₂ (extMap h₁ w₁ hw₁ h₂ w₂ hw₂ u v) = LinearMap.prodMap u LinearMap.id (extIso h₁ w₁ hw₁ v) := by
  simp only [extMap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

theorem extMap_i (m : M₁) : extMap h₁ w₁ hw₁ h₂ w₂ hw₂ u (i₁ m) = i₂ (u m) := by
  apply (extIso h₂ w₂ hw₂).injective
  rw [extIso_extMap, extIso_apply h₁ w₁ hw₁, extIsoFun_i, extIso_apply h₂ w₂ hw₂, extIsoFun_i]
  rfl

end Alg

section General

end General

section Spec

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ]

variable [IsNoetherianRing A]

/-- **Lisse sheaves with equivariantly isomorphic generic stalks are isomorphic**, with the given stalk map. -/
theorem exists_iso_of_stalk {F G : EtSh Λ (Spec (CommRingCat.of A))} (hF : IsLisse Λ F) (hG : IsLisse Λ G)
    (e : stalk Λ F (genPt A) ≅ stalk Λ G (genPt A))
    (he : ∀ (σ : Gal (genPt A)) (v : stalk Λ F (genPt A)),
      e.hom.hom (galRep Λ F (genPt A) σ v) = galRep Λ G (genPt A) σ (e.hom.hom v)) :
    ∃ E : F ≅ G, gs A E.hom = e.hom.hom := by
  have hinv : ∀ (σ : Gal (genPt A)) (w : stalk Λ G (genPt A)),
      e.inv.hom (galRep Λ G (genPt A) σ w) = galRep Λ F (genPt A) σ (e.inv.hom w) := by
    intro σ w
    have h := he σ (e.inv.hom w)
    rw [iso_inv_hom_apply] at h
    rw [← h, iso_hom_inv_apply]
  obtain ⟨φ, hφ⟩ := EssSurj.full A hG e.hom.hom he
  obtain ⟨ψ, hψ⟩ := EssSurj.full A hF e.inv.hom hinv
  let s := geomPtAt (genPt A)
  have h1 : φ ≫ ψ = 𝟙 F := stalk_faithful hF hF.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    show ((s.stalkF Λ).map ψ).hom (((s.stalkF Λ).map φ).hom v) = v
    rw [hφ, hψ]
    exact iso_hom_inv_apply Λ e v)
  have h2 : ψ ≫ φ = 𝟙 G := stalk_faithful hG hG.isLocConst s (by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun w => ?_)
    show ((s.stalkF Λ).map φ).hom (((s.stalkF Λ).map ψ).hom w) = w
    rw [hφ, hψ]
    exact iso_inv_hom_apply Λ e w)
  exact ⟨⟨φ, ψ, h1, h2⟩, hφ⟩

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_LFq =====
section

/-!
# S4-EtCompact, part 57: local factorisation through a point (F7e2 of plan v5)

`B` étale over a noetherian domain `A`, `φ : B →ₐ[A] Ω` into a field, `P₀ ⊇ ker φ` a prime of `B` over `(π)`.
**`exists_lf`**: for `φ c ≠ 0` there are `v, s ∉ P₀` and `n` with `φ s * φ c = φ v * π^n`
(`KumEt.exists_mul_eq_unit_mul_pow` on the domain `B ⧸ ker φ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtCompact.LFq

variable {A B Ω : Type} [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
  [Field Ω] [Algebra A Ω]

/-- **Local factorisation after `φ`.** -/
theorem exists_lf (φ : B →ₐ[A] Ω) (P₀ : Ideal B) [P₀.IsPrime] (hker : RingHom.ker φ ≤ P₀) (π : A)
    (hP₀ : P₀.comap (algebraMap A B) = Ideal.span {π}) (hπ : algebraMap A Ω π ≠ 0) {c : B} (hc : φ c ≠ 0) :
    ∃ (n : ℕ) (v s : B), v ∉ P₀ ∧ s ∉ P₀ ∧ φ s * φ c = φ v * algebraMap A Ω π ^ n := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  have hJ : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hmk : RingHom.ker (Ideal.Quotient.mk (RingHom.ker φ)) ≤ P₀ := by rw [Ideal.mk_ker]; exact hker
  have hw : (P₀.map (Ideal.Quotient.mk (RingHom.ker φ))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hmk
  have hcm : (P₀.map (Ideal.Quotient.mk (RingHom.ker φ))).comap (Ideal.Quotient.mk (RingHom.ker φ)) = P₀ := by
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
    exact sup_eq_left.2 hmk
  have hwA : (P₀.map (Ideal.Quotient.mk (RingHom.ker φ))).comap (algebraMap A (B ⧸ RingHom.ker φ)) =
      Ideal.span {π} := by
    rw [IsScalarTower.algebraMap_eq A B (B ⧸ RingHom.ker φ), ← Ideal.comap_comap, Ideal.Quotient.algebraMap_eq,
      hcm, hP₀]
  have hmem : ∀ z : B, Ideal.Quotient.mk (RingHom.ker φ) z = 0 ↔ φ z = 0 := fun z => by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact RingHom.mem_ker
  have hπ' : algebraMap A (B ⧸ RingHom.ker φ) π ≠ 0 := by
    rw [← Ideal.Quotient.mk_algebraMap]
    intro h
    rw [hmem, AlgHom.commutes] at h
    exact hπ h
  have hc' : Ideal.Quotient.mk (RingHom.ker φ) c ≠ 0 := fun h => hc ((hmem c).1 h)
  obtain ⟨n, v', s', hv, hs, heq⟩ := KumEt.exists_mul_eq_unit_mul_pow π _ hwA hπ' hc'
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
  refine ⟨n, v, s, fun h => hv (Ideal.mem_map_of_mem _ h), fun h => hs (Ideal.mem_map_of_mem _ h), ?_⟩
  rw [← Ideal.Quotient.mk_algebraMap, ← map_mul, ← map_pow, ← map_mul, Ideal.Quotient.eq, RingHom.mem_ker,
    map_sub, sub_eq_zero, map_mul, map_mul, map_pow, AlgHom.commutes] at heq
  exact heq

end RamanujanPetersson.EtCompact.LFq

end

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

theorem thetaP1_apply (σ : Gal (GenBr.genPt (Polynomial k))) (x : SeparableClosure (GenBr.genField A)) :
    thetaP1 j s σ x = sepP1 j s (σ ((sepP1 j s).symm x)) :=
  haveI : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  trGal_apply (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)
    (genEta (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_fst (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j))
    (genEta_snd (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j)) σ x

/-- `Φ : Ω_genS(A¹) ≃ Ω_{η, A}`: `sepE` (SpInv) followed by `sepP1`. -/
def phiP1 : (genS (Polynomial k)).Ω ≃+* SeparableClosure (GenBr.genField A) :=
  (sepE (Polynomial k)).symm.trans (sepP1 j s)

/-- `Φ ∘ algebraMap : k[X] → Ω_{η, A}`. -/
def iotaF : Polynomial k →+* SeparableClosure (GenBr.genField A) :=
  (phiP1 j s : (genS (Polynomial k)).Ω →+* SeparableClosure (GenBr.genField A)).comp
    (algebraMap (Polynomial k) (genS (Polynomial k)).Ω)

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

/-- `Φ` as a `k[X]`-algebra isomorphism. -/
def phiA : (genS (Polynomial k)).Ω ≃ₐ[Polynomial k] SeparableClosure (GenBr.genField A) :=
  AlgEquiv.ofRingEquiv (f := phiP1 j s) hΦ

end Gen

section Rep

end Rep

section P1

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtCompact_SpPr =====
section

/-!
# S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`

`SpNat.spHom` restricts along the chart with `StkTr.resStkIso` (built from `pullIsoRes`, a `leftAdjointUniq`, with no
germ formula). **`spHom' j s hs G`** does that step with `GalTr.resTrIso` (germ formulas in `GGerm`) instead:
* `thetaIso j s G` (an automorphism-type iso of `(j_* G)_s̄`) and **`spHom'_eq : spHom' G = θ.hom ≫ spHom G`**;
* `paste5`, **`spHom'_natural`**;
* **`stalkEquivInert' K j s G hG hs : (j_* G)_s̄ ≃ₗ M^{I_s}`** with `stalkEquivInert'_val` (underlying map `spHom'`);
* `eqToHom_gg` (transport of global germs along an equality of points).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.SpPr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenTr
  RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.RelFull
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpNat RamanujanPetersson.EtCompact.GGerm

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k) (hs : IsClosed ({s} : Set (P1 k)))

/-- **Naturality of `spHom'`** in the sheaf. -/
theorem spHom'_natural {G G' : EtSh Λ (Spec (CommRingCat.of A))} (φ : G ⟶ G') :
    ((geomPtAt s).stalkF Λ).map ((push j Λ).map φ) ≫ spHom' j s hs G' =
      spHom' j s hs G ≫ ((geomPtAt (GenBr.genPt A)).stalkF Λ).map φ := by
  have : Nonempty (Spec (CommRingCat.of A)) := ⟨GenBr.genPt A⟩
  have n1 := eqToHom_stalk_natural Λ ((push j Λ).map φ) (p1Chart_p1Pt k s).symm
  have n2 := resTrIso_inv_natural (p1Chart k s) (p1Pt k s) ((push j Λ).map φ)
  have n3 : ((geomPtAt (p1Pt k s)).stalkF Λ).map ((res (p1Chart k s) Λ).map ((push j Λ).map φ)) ≫
      ((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app G') =
      ((geomPtAt (p1Pt k s)).stalkF Λ).map ((pushResBC (p1Chart k s) j Λ).hom.app G) ≫
        ((geomPtAt (p1Pt k s)).stalkF Λ).map ((push (pullback.fst (p1Chart k s) j) Λ).map
          ((res (pullback.snd (p1Chart k s) j) Λ).map φ)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ ((pushResBC (p1Chart k s) j Λ).hom.naturality φ)
  have n4 : ((geomPtAt (p1Pt k s)).stalkF Λ).map
        ((push (pullback.fst (p1Chart k s) j) Λ).map ((res (pullback.snd (p1Chart k s) j) Λ).map φ)) ≫
      (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
        (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
          ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G')) =
      (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
        (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).app
          ((push (pullback.fst (p1Chart k s) j) Λ).obj ((res (pullback.snd (p1Chart k s) j) Λ).obj G)) ≫
        ((geomPtAt (GenBr.genPt (Polynomial k))).stalkF Λ).map
          ((push (pullback.fst (p1Chart k s) j) Λ).map ((res (pullback.snd (p1Chart k s) j) Λ).map φ)) :=
    (GrothendieckTopology.Point.Hom.sheafFiber (A := ModuleCat.{0} Λ)
      (spEta k (Polynomial k) (p1Pt k s) (isClosed_p1Pt k s hs))).naturality
    ((push (pullback.fst (p1Chart k s) j) Λ).map ((res (pullback.snd (p1Chart k s) j) Λ).map φ))
  have n5 := genIso_natural (Polynomial k) A (pullback.fst (p1Chart k s) j) (pullback.snd (p1Chart k s) j) Λ φ
  unfold spHom'
  exact paste5 n1.symm n2 n3 n4 n5

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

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

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] (D : Swan.LocData G L)

/-- **`p`-elements are wild**: `σ ^ (p ^ a) = 1` ⇒ `σ ∈ G_1`. -/
theorem mem_lower_one_of_pow_eq_one {p : ℕ} [Fact p.Prime] [CharP L p] {σ : G} {a : ℕ}
    (hσ : σ ^ (p ^ a) = 1) : σ ∈ D.ramFn.lower 1 := by
  have h1 := v_pow_smul_sub_unit D σ (p ^ a)
  have hu0 : 0 ≤ D.v (σ • D.ϖ * D.ϖ⁻¹) := v_unit_nonneg D σ
  set u := σ • D.ϖ * D.ϖ⁻¹ with hu
  have huϖ : σ • D.ϖ = u * D.ϖ := by rw [hu, inv_mul_cancel_right₀ D.ϖ_ne_zero]
  rw [hσ, one_smul] at h1
  have e1 : D.ϖ - u ^ (p ^ a) * D.ϖ = (1 - u) ^ (p ^ a) * D.ϖ := by
    rw [sub_pow_char_pow, one_pow]; ring
  rw [e1, D.v.map_mul, D.v.map_pow, D.v_ϖ] at h1
  have h2 : 1 ≤ (p ^ a) • D.v (1 - u) := (WithTop.add_le_add_iff_right WithTop.one_ne_top).1 h1
  have h3 : 0 ≤ D.v (1 - u) := le_trans (le_min (by rw [D.v.map_one]) hu0) (D.v.map_sub _ _)
  have h4 : 1 ≤ D.v (1 - u) := by
    by_contra hlt0
    have hlt := not_le.mp hlt0
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
    rw [← hz] at hlt h3 h2
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast h3
    have hz1 : z < 1 := by exact_mod_cast hlt
    have hz : z = 0 := by omega
    rw [hz, WithTop.coe_zero, smul_zero] at h2
    have h5 : ((1 : ℤ) : WithTop ℤ) ≤ ((0 : ℤ) : WithTop ℤ) := by exact_mod_cast h2
    have := WithTop.coe_le_coe.1 h5
    omega
  have h5 : 1 + 1 ≤ D.v (σ • D.ϖ - D.ϖ) := by
    rw [huϖ, show u * D.ϖ - D.ϖ = (u - 1) * D.ϖ by ring, D.v.map_mul, D.v_ϖ, D.v.map_sub_swap]
    exact add_le_add h4 le_rfl
  rw [Swan.RamFn.mem_lower, D.ramFn_i]
  exact Swan.LocData.natCast_le_toENat (n := 1 + 1) (by rw [Nat.cast_add, Nat.cast_one]; exact h5)

end GenPEl

section Spec

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω) {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **`p`-elements of the inertia group lie in `W L Q`.** -/
theorem mem_W_of_pow {σ : L ≃ₐ[K] L} (hσ : σ ∈ (QL Q L).inertia (L ≃ₐ[K] L)) {a : ℕ}
    (hpa : σ ^ (p ^ a) = 1) : σ ∈ W k h0 hk L := by
  have : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have h1 : (⟨σ, hσ⟩ : (QL Q L).inertia (L ≃ₐ[K] L)) ^ (p ^ a) = 1 := Subtype.ext (by simpa using hpa)
  exact (mem_W_iff k h0 hk L ⟨σ, hσ⟩).2 (mem_lower_one_of_pow_eq_one (locData k h0 hk L) h1)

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

theorem rst_mem_inertia_of_le {L1 L2 : FiniteGaloisIntermediateField K Ω} (h : L1 ≤ L2) {σ : Ω ≃ₐ[K] Ω}
    (hσ : rst L2 σ ∈ (QL Q L2).inertia (L2 ≃ₐ[K] L2)) : rst L1 σ ∈ (QL Q L1).inertia (L1 ≃ₐ[K] L1) := by
  rw [rst_mem_inertia_iff] at hσ ⊢
  intro s
  have := hσ (inclS h s)
  rwa [iota_inclS] at this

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

-- ===== S4.Def_RP_EtPi1Geo_ChA =====
section

/-!
# S4-EtPi1Geo, part (2): the transition between the two charts of `P¹` on the overlap

`Lx K = K[X][1/X]`. The chart `chartA1'` (coordinate `X = X₀/X₁`, the chart at `∞`) restricted to the overlap is
`Spec` of `algebraMap K[X] → K[X][1/X]`; the chart `chartA1` (coordinate `T = X₁/X₀`) restricted to the overlap is
`Spec` of **`betaA1 : T ↦ 1/X`**. **`chart_square`**: these two maps `Spec K[X][1/X] ⟶ P¹` agree (both are
`Spec (gammaA1) ≫ awayι (X₀X₁)`, Mathlib's `Proj.SpecMap_awayMap_awayι`).
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry MvPolynomial CategoryTheory HomogeneousLocalization

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtCompact

attribute [local instance] MvPolynomial.gradedAlgebra

section ChA

variable (K : Type) [Field K]

theorem gammaA1_mk {d : ℕ} (hf : x01 K ∈ homogeneousSubmodule (Fin 2) K d) (n : ℕ) (a : MvPolynomial (Fin 2) K)
    (ha : a ∈ homogeneousSubmodule (Fin 2) K (n • d)) (v : Lx K)
    (hv : algebraMap (Polynomial K) (Lx K) (dehom' a) =
      algebraMap (Polynomial K) (Lx K) Polynomial.X ^ n * v) :
    gammaA1 K (Away.mk _ hf n a ha) = v := by
  rw [gammaA1, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk']
  refine (IsLocalization.lift_mk'_spec _ _ _ _).2 ?_
  simpa [map_pow, dehom'_X0, dehom'_X1] using hv

theorem alpha_awayDehom' (z : Away (homogeneousSubmodule (Fin 2) K) (X 1)) :
    algebraMap (Polynomial K) (Lx K) (awayDehom' z) =
      gammaA1 K (awayMap _ (P1.X_mem K 0) (mul_comm (X 0) (X 1) : x01 K = X 1 * X 0) z) := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (P1.X_mem K 1) z
  rw [awayDehom'_mk, awayMap_mk]
  symm
  apply gammaA1_mk
  rw [map_mul, map_pow, dehom'_X0, map_mul, map_pow, mul_comm]

theorem beta_awayDehom (z : Away (homogeneousSubmodule (Fin 2) K) (X 0)) :
    betaA1 K (awayDehom z) = gammaA1 K (awayMap _ (P1.X_mem K 1) (rfl : x01 K = X 0 * X 1) z) := by
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective _ (P1.X_mem K 0) z
  rw [awayDehom_mk, awayMap_mk]
  symm
  apply gammaA1_mk
  rw [map_mul, map_pow, dehom'_X1, one_pow, mul_one]
  refine dehom'_eq K ?_
  have h := (mem_homogeneousSubmodule _ _).1 ha
  rwa [smul_eq_mul, mul_one] at h

/-- **The chart transition on the overlap**: `Spec(K[X] → K[X][1/X]) ≫ chartA1' = Spec(betaA1) ≫ chartA1`. -/
theorem chart_square :
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K))) ≫ chartA1' K =
      Spec.map (CommRingCat.ofHom (betaA1 K)) ≫ chartA1 K := by
  have h1 : CommRingCat.ofHom (awayDehom' (K := K)) ≫ CommRingCat.ofHom (algebraMap (Polynomial K) (Lx K)) =
      CommRingCat.ofHom (awayMap _ (P1.X_mem K 0) (mul_comm (X 0) (X 1) : x01 K = X 1 * X 0)) ≫
        CommRingCat.ofHom (gammaA1 K) :=
    CommRingCat.hom_ext (RingHom.ext fun z => alpha_awayDehom' K z)
  have h2 : CommRingCat.ofHom (awayDehom (K := K)) ≫ CommRingCat.ofHom (betaA1 K) =
      CommRingCat.ofHom (awayMap _ (P1.X_mem K 1) (rfl : x01 K = X 0 * X 1)) ≫
        CommRingCat.ofHom (gammaA1 K) :=
    CommRingCat.hom_ext (RingHom.ext fun z => beta_awayDehom K z)
  rw [chartA1', chartA1, P1.chart0, ← Category.assoc, ← Spec.map_comp, h1, ← Category.assoc, ← Spec.map_comp,
    h2, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, Proj.SpecMap_awayMap_awayι,
    Proj.SpecMap_awayMap_awayι]

end ChA

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_Loc1 =====
section

/-!
# S4-EtH2-C FL (c) LOC1: lifting a germ through `j_*` from ONE fixed generic lift

`A` a normal noetherian finite type `k`-domain, `t` a closed point, `j : U ⟶ Spec A` an open immersion, `U ≠ ∅`.
For `0 → G → I → Q → 0` on `U` with `G` lisse and `s : Λ_U ⟶ Q`: if the generic stalk of `j_* I` has an
`II A t`-fixed vector `ŷ` over the generic germ of `s`, the germ of `s` at `t̄` lifts through `(j_* I)_t̄`.
* `stalk_pb_exists`: elements of the generic stalk of `j_*` of a pullback (stalks of `j_*` preserve pullbacks);
* `fixLift_pb`: the pullback `P = I ×_Q Λ_U` then has a fixed lift of `1`;
* **`exists_lift_of_gen`**, `exists_lift_of_gen'` (for `c : Λ_{Spec A} ⟶ j_* Q`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtH2W

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))
  {Λ : Type} [CommRing Λ]

variable {U : Scheme.{0}} (j : U ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion j]

/-- A fixed generic vector over the generic germ of `s` gives a fixed lift of `1` on `I ×_Q Λ_U`. -/
theorem fixLift_pb {I Q : EtSh Λ U} (g : I ⟶ Q) (s : unitSh Λ U ⟶ Q)
    (y : stalk Λ ((push j Λ).obj I) (GenBr.genPt A)) (hy : y ∈ invII A t ((push j Λ).obj I))
    (h1 : (((geomPtAt (GenBr.genPt A)).stalkF Λ).map ((push j Λ).map g)).hom y =
      (((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j ≫ (push j Λ).map s)).hom
        (oneStalk Λ (GenBr.genPt A))) :
    FixLift A t j (pullback.snd g s) := by
  set o := (((geomPtAt (GenBr.genPt A)).stalkF Λ).map (ParExt.unitPush j)).hom (oneStalk Λ (GenBr.genPt A))
  obtain ⟨w, hw1, hw2⟩ := stalk_pb_exists A j g s (GenBr.genPt A) y o (by
    rw [h1, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply])
  refine ⟨w, ?_, hw2⟩
  rw [mem_invII]
  intro σ hσ
  apply stalk_pb_ext A j g s (GenBr.genPt A)
  · have e := LinearMap.congr_fun (galRep_natural Λ ((push j Λ).map (pullback.fst g s)) (GenBr.genPt A) σ) w
    simp only [LinearMap.comp_apply] at e
    rw [e, hw1]
    exact (mem_invII A t _ y).1 hy σ hσ
  · have e := LinearMap.congr_fun (galRep_natural Λ ((push j Λ).map (pullback.snd g s)) (GenBr.genPt A) σ) w
    simp only [LinearMap.comp_apply] at e
    rw [e, hw2]
    exact galRep_unitPush_one A j σ

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TrB =====
section

/-!
# S4-EtH2-C FL (e), chart part: `H¹` on an etale chart injects into `H¹(stab QA)` on the base

`B` etale over `A` (domains, `A → B` injective), `v` a point of `Spec B` with trivial residue extension.
* `continuous_phi`: `phi : Gal(η̄_B) →* Gal(η̄_A)` is continuous;
* `GamB := (stabQ A QA).comap phi ⊇ II B v` (`II_le_GamB`), `phiE : GamB ≃* stabQ A QA`, continuous inverse;
* **`exists_inj_chart`**: `H¹(GamB, (j_B* G'_B)_η̄) ↪ H¹(stabQ A QA, (j* G')_η̄)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W
  RamanujanPetersson.EtH2W.IPl RamanujanPetersson.CurveCoh

variable (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
  (hAB : Function.Injective (algebraMap A B)) [Etale (gM A B)]

theorem continuous_phi : Continuous (phi A B hAB) :=
  continuous_of_intertwine (phi A B hAB) (IPro.TT A B hAB).toRingHom (IPro.TT A B hAB).injective
    fun σ x => by
      show IPro.TT A B hAB (phi A B hAB σ x) = σ (IPro.TT A B hAB x)
      rw [IPro.phi_apply, RingEquiv.apply_symm_apply]

theorem continuous_phiE_symm [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal) :
    Continuous (phiE A B hAB v hPP hresB).symm := by
  have hcl : IsClosed (GamB A B hAB v : Set (Gal (GenBr.genPt B))) :=
    (isClosed_stabQ A _).preimage (continuous_phi A B hAB)
  have : CompactSpace (GamB A B hAB v) := isCompact_iff_compactSpace.1 hcl.isCompact
  have hc : Continuous (phiE A B hAB v hPP hresB).toEquiv :=
    continuous_induced_rng.2 ((continuous_phi A B hAB).comp continuous_subtype_val)
  exact (hc.homeoOfEquivCompactToT2).symm.continuous

/-- **FL (e), chart step**: `H¹(GamB, (j_B* G'_B)_η̄) ↪ H¹(stab QA, (j* G')_η̄)`. -/
theorem exists_inj_chart [Algebra.Etale A B] (v : Spec (CommRingCat.of B))
    (hPP : ∀ b : integralClosure B (GenPt.genS B).Ω, ∃ c : B,
      b - algebraMap B (integralClosure B (GenPt.genS B).Ω) c ∈ GenPt.PP B v)
    (hresB : ∀ c : B, ∃ a : A, c - algebraMap A B a ∈ v.asIdeal)
    {Λ : Type} [CommRing Λ] {U : Scheme.{0}} (jI : U ⟶ Spec (CommRingCat.of A)) (G' : EtSh Λ U) :
    ∃ F : H1 (galRep Λ ((push (pullback.fst (gM A B) jI) Λ).obj ((res (pullback.snd (gM A B) jI) Λ).obj G'))
        (GenBr.genPt B)) (GamB A B hAB v) →
      H1 (galRep Λ ((push jI Λ).obj G') (GenBr.genPt A)) (stabQ A (IStab.QA A B hAB v)),
      Function.Injective F := by
  obtain ⟨T, hT⟩ := IStk.exists_stalkTr A B hAB jI G'
  have hT' : ∀ (σ : GamB A B hAB v) m, T (galRep Λ _ (GenBr.genPt B) σ m) =
      galRep Λ _ (GenBr.genPt A) (phiE A B hAB v hPP hresB σ) (T m) := fun σ m => hT σ m
  exact exists_inj_H1 _ _ _ _ (phiE A B hAB v hPP hresB) T hT'
    (exists_z1_of_equiv _ _ _ _ (phiE A B hAB v hPP hresB) (continuous_phiE_symm A B hAB v hPP hresB) T hT')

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

variable {D} in
theorem const_eq_of_close (hv0 : ∀ c : k, 0 ≤ D.v (algebraMap k L c)) {c c' : k}
    (h : 1 ≤ D.v (algebraMap k L c - algebraMap k L c')) : c = c' := by
  by_contra hne
  have h0 := v_alg_eq_zero hv0 (sub_ne_zero.2 hne)
  have e : algebraMap k L c - algebraMap k L c' = algebraMap k L (c - c') := (map_sub _ _ _).symm
  rw [e, h0] at h
  exact not_one_le_zero h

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

/-- The level map `fL L = rst_L ∘ conjK`. -/
abbrev fL (L : FL k) : Gal (GenBr.genPt k[X]) →* (L ≃ₐ[GenFrac.κ0 k[X]] L) :=
  (AbsWild.rst L).comp (AbsWild.conjK k[X]).toMonoidHom

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtLin_ExtL =====
section

/-!
# S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps

Generic (any `Λ`-linear abelian category, `HasExt` implicit): `extIsoLeftL`, `extIsoRightL`, `extAdjMap_smul`,
`extAdjEquivL` (for `L ⊣ R` with `R` linear). Étale: `HmapL`, `HisoL`. Each `…L` has `…L_apply` (`rfl`) to the
additive original.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe w v u v' u'

section Gen

end Gen

section Adj

end Adj

section Et

variable (Λ : Type u) [CommRing Λ] {X : AlgebraicGeometry.Scheme.{u}}

/-- `H^n(X, -)` on isomorphisms, `Λ`-linearly. -/
def HisoL {F G : EtSh Λ X} (e : F ≅ G) (n : ℕ) : H Λ F n ≃ₗ[Λ] H Λ G n :=
  (Hiso Λ e n).toLinearEquiv (fun r x => Ext.smul_comp x _ (add_zero n) r)

end Et

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtH2C_Up =====
section

/-!
# S4-EtH2-C (I): `|H²_c(A¹, G)| ≤ |(G_η̄)_π₁|` for arithmetic lisse `G`

`G` lisse on `A¹_k` (`k` algebraically closed over `𝔽_q`) with `fibRep G = ρ ∘ φ` for a representation `ρ` of
`π₁(R_fin, 𝔽_q(T))` on the stalk with open kernel. **`card_hc2_le_coinv`**: `|H²_c(A¹, G)| ≤ |Coinvariants ρ_G|`.
Chain: `card_hc2_le_H2K` (E2 + count), `card_H2K_congr`, `card_h2K_A1_le` (K3), `card_coinv_top`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.RelDat RamanujanPetersson.EtPi1Geo RamanujanPetersson.PerfectCx CurveCoh
  RamanujanPetersson.Places

theorem card_coinv_top {Λ G V : Type} [CommRing Λ] [Group G] [AddCommGroup V] [Module Λ V]
    (ρ : Representation Λ G V) :
    Nat.card (Representation.Coinvariants (ρ.comp (⊤ : Subgroup G).subtype)) =
      Nat.card (Representation.Coinvariants ρ) :=
  Nat.card_congr (Submodule.quotEquivOfEq _ _ (coinv_ker_top ρ)).toEquiv

end RamanujanPetersson.EtH2C

end

end


