-- Prove2me | Definitions.hex_97.hex_98.Def_RPLib_FX_EtH2C_012
-- name    : RPLib_FX_EtH2C_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:05:27.81793+00:00
-- url     : https://prove2.me/theorems/9798fe76-cf23-5b8e-a53e-2ba5aae4886f
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 012
-- statement:
--   File 012 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
--   * `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
--   * `S4.Def_RP_EtPi1Geo_IC`: S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map
--   * `S4.Def_RP_EtPi1Geo_ICP`: S4-EtPi1Geo, part (2): `locIdeal` on a pro-chart
--   * `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
--   * `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
--   * `S4.Def_RP_EtLin_HLa`: S4-EtLin, HLa: `closedH` commutes with scalars
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_72.hex_32.Def_RPLib_FX_EtH2C_008

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 012

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_PhiB`: S4-EtH2-C FL (d): the class `Φ(c) = [σ ↦ σŷ - ŷ]` on a chart
* `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
* `S4.Def_RP_EtPi1Geo_IC`: S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map
* `S4.Def_RP_EtPi1Geo_ICP`: S4-EtPi1Geo, part (2): `locIdeal` on a pro-chart
* `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
* `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
* `S4.Def_RP_EtLin_HLa`: S4-EtLin, HLa: `closedH` commutes with scalars
-/

set_option autoImplicit false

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

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G]
  {M₁ M₂ : Type} [AddCommGroup M₁] [Module Λ M₁] [AddCommGroup M₂] [Module Λ M₂]
  (ρ₁ : Representation Λ G M₁) (ρ₂ : Representation Λ G M₂) (Γ : Subgroup G)
  (f : M₁ →ₗ[Λ] M₂) (hf : Function.Injective f)

theorem cocOf_mem_Z1 [TopologicalSpace G] [IsTopologicalGroup G] (hequiv : ∀ (g : G) (m : M₁), f (ρ₁ g m) = ρ₂ g (f m)) (y : M₂)
    (hy : ∀ σ : Γ, ρ₂ σ y - y ∈ LinearMap.range f) (H : Subgroup G) (hH : IsOpen (H : Set G))
    (hHy : ∀ h ∈ H, ρ₂ h y = y) : cocOf ρ₂ Γ f hf y hy ∈ Z1 ρ₁ Γ := by
  rw [mem_Z1]
  refine ⟨?_, fun g h => hf ?_⟩
  · have hW : IsOpen ((H.comap Γ.subtype : Subgroup Γ) : Set Γ) := hH.preimage continuous_subtype_val
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have h1 : ((H.comap Γ.subtype : Subgroup Γ) : Set Γ) ∈ 𝓝 (1 : Γ) := hW.mem_nhds (Subgroup.one_mem _)
    have h2 : Filter.Tendsto (fun x : Γ => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
      have := (continuous_const_mul g⁻¹).tendsto g
      rwa [inv_mul_cancel] at this
    filter_upwards [h2 h1] with x hx
    apply hf
    rw [f_cocOf, f_cocOf]
    have e : (x : G) = (g : G) * ((g⁻¹ * x : Γ) : G) := by simp
    have hx' : ((g⁻¹ * x : Γ) : G) ∈ H := hx
    rw [e, map_mul, Module.End.mul_apply, hHy _ hx']
  · rw [map_add, hequiv, f_cocOf, f_cocOf, f_cocOf, Subgroup.coe_mul, map_mul, Module.End.mul_apply, map_sub]
    abel

theorem cocOf_sub (y y' : M₂) (hy : ∀ σ : Γ, ρ₂ σ y - y ∈ LinearMap.range f)
    (hy' : ∀ σ : Γ, ρ₂ σ y' - y' ∈ LinearMap.range f)
    (hyy : ∀ σ : Γ, ρ₂ σ (y - y') - (y - y') ∈ LinearMap.range f) :
    cocOf ρ₂ Γ f hf (y - y') hyy = cocOf ρ₂ Γ f hf y hy - cocOf ρ₂ Γ f hf y' hy' := by
  funext σ
  apply hf
  rw [Pi.sub_apply, map_sub, f_cocOf, f_cocOf, f_cocOf, map_sub]
  abel

theorem fixed_of_cob (hequiv : ∀ (g : G) (m : M₁), f (ρ₁ g m) = ρ₂ g (f m)) (y : M₂)
    (hy : ∀ σ : Γ, ρ₂ σ y - y ∈ LinearMap.range f) (m : M₁)
    (hm : ∀ σ : Γ, cocOf ρ₂ Γ f hf y hy σ = ρ₁ σ m - m) (σ : Γ) : ρ₂ σ (y - f m) = y - f m := by
  have e := congrArg f (hm σ)
  rw [f_cocOf, map_sub, hequiv] at e
  rw [map_sub]
  exact sub_eq_sub_iff_sub_eq_sub.1 e

end Coc

section Gen

end Gen

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_KAr =====
section

/-!
# S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`

For the cone complex of `S4-PD` (`cx1 (c, b) = (c|_{Γ ⊓ I s} - d b_s)_s`, `H2K = Π_s Z¹(Γ ⊓ I s) / range cx1`):
* `bdB`: the coboundaries `Π_s B¹(Γ ⊓ I s)`; `H1K := Π_s Z¹(Γ ⊓ I s) / bdB` (local `H¹`'s);
* `resK : Z¹(Γ) → H1K`, with kernel the parabolic cocycles (`ker_resK`);
* **`card_H1K`**: `Nat.card H1K = Nat.card H2K * Nat.card (H¹ / H¹_par)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx

noncomputable section

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S : Type}
  (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

theorem range_cx1 :
    LinearMap.range (cx1 ρ Γ I hρ) = bdB ρ Γ I hρ ⊔ LinearMap.range (resAll ρ Γ I) := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    rw [cx1_eq, Submodule.mem_sup]
    refine ⟨cobAll ρ Γ I hρ (-p.2), ⟨-p.2, rfl⟩, resAll ρ Γ I p.1, ⟨p.1, rfl⟩, ?_⟩
    rw [map_neg]
    abel
  · refine sup_le ?_ ?_
    · rintro _ ⟨b, rfl⟩
      refine ⟨(0, -b), ?_⟩
      rw [cx1_eq, map_zero, map_neg, zero_sub, neg_neg]
    · rintro _ ⟨c, rfl⟩
      refine ⟨(c, 0), ?_⟩
      rw [cx1_eq, map_zero, sub_zero]

theorem mem_ker_resK (c : Z1 ρ Γ) :
    c ∈ LinearMap.ker (resK ρ Γ I hρ) ↔ (c : Γ → M) ∈ Z1par ρ Γ I := by
  rw [LinearMap.mem_ker, resK, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_Z1par_iff]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨c.2, fun s => ⟨b s, fun g hg => ?_⟩⟩
    have h := congrArg (fun z : (s : S) → Z1 ρ (Γ ⊓ I s) =>
      ((z s : Z1 ρ (Γ ⊓ I s)) : (Γ ⊓ I s : Subgroup G) → M) ⟨g.1, Subgroup.mem_inf.2 ⟨g.2, hg⟩⟩) hb
    exact h.symm
  · rintro ⟨-, hc⟩
    choose b hb using hc
    refine ⟨b, funext fun s => Subtype.ext (funext fun g => ?_)⟩
    exact (hb s ⟨g.1, (Subgroup.mem_inf.1 g.2).1⟩ (Subgroup.mem_inf.1 g.2).2).symm

end

end RamanujanPetersson.EtH2C


end

-- ===== S4.Def_RP_EtPi1Geo_IC =====
section

/-!
# S4-EtPi1Geo, part (2): inertia along a "localization-like" ring map

Generic algebra for the prime matching at `∞`. Let `f : C →+* B` be injective, `S ≤ C` a submonoid missing the
prime `𝔭`, and assume every `b : B` has a denominator `s ∈ S` with `f s * b ∈ f(C)` (`hloc`). Then
`locIdeal = {b | ∃ s ∈ S, ∃ x ∈ 𝔭, f s * b = f x}` is a prime of `B` with `locIdeal.comap f = 𝔭`, and for a
compatible group map `r` fixing `f(S)`, `r σ` lies in the inertia of `locIdeal` iff `σ` lies in the inertia of
`𝔭` (**`mem_inertia_locIdeal_iff`**).
-/

set_option autoImplicit false

namespace RamanujanPetersson.EtPi1Geo

section LocIdeal

variable {C B : Type} [CommRing C] [CommRing B] (f : C →+* B) (Sm : Submonoid C) (𝔭 : Ideal C)
  (hloc : ∀ b : B, ∃ s ∈ Sm, ∃ y : C, f s * b = f y)

variable {f Sm 𝔭} (hf : Function.Injective f) [h𝔭 : 𝔭.IsPrime] (hS : ∀ s ∈ Sm, s ∉ 𝔭)

include hf hS in
theorem locIdeal_isPrime : (locIdeal f Sm 𝔭 hloc).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    rintro ⟨s, hs, x, hx, h⟩
    rw [mul_one] at h
    exact hS s hs ((hf h) ▸ hx)
  · rintro a b ⟨s, hs, x, hx, h⟩
    obtain ⟨t, ht, y, hy⟩ := hloc a
    obtain ⟨u, hu, z, hz⟩ := hloc b
    have e : s * (y * z) = t * u * x := hf (by
      rw [map_mul, map_mul, map_mul, map_mul, ← hy, ← hz, ← h]
      ring)
    have hm : s * (y * z) ∈ 𝔭 := e ▸ 𝔭.mul_mem_left _ hx
    rcases h𝔭.mem_or_mem hm with h1 | h1
    · exact absurd h1 (hS s hs)
    rcases h𝔭.mem_or_mem h1 with h2 | h2
    · exact Or.inl ⟨t, ht, y, h2, hy⟩
    · exact Or.inr ⟨u, hu, z, h2, hz⟩

variable {G G' : Type} [Group G] [Group G'] [MulSemiringAction G B] [MulSemiringAction G' C]
  {r : G' → G} (hr : ∀ (σ : G') (x : C), f (σ • x) = r σ • f x) (hfix : ∀ (σ : G'), ∀ s ∈ Sm, r σ • f s = f s)

include hf hS hr hfix in
/-- **Inertia comparison**: `r σ ∈ I(locIdeal)` iff `σ ∈ I(𝔭)`. -/
theorem mem_inertia_locIdeal_iff (σ : G') :
    r σ ∈ (locIdeal f Sm 𝔭 hloc).inertia G ↔ σ ∈ 𝔭.inertia G' := by
  constructor
  · intro h x
    have h2 : f (σ • x - x) ∈ locIdeal f Sm 𝔭 hloc := by
      rw [map_sub, hr]
      exact h (f x)
    rw [← comap_locIdeal hloc hf hS]
    exact h2
  · intro h b
    obtain ⟨s, hs, y, hy⟩ := hloc b
    refine ⟨s, hs, σ • y - y, h y, ?_⟩
    rw [map_sub, hr, ← hy, smul_mul', hfix σ s hs, mul_sub]

end LocIdeal

end RamanujanPetersson.EtPi1Geo


end

-- ===== S4.Def_RP_EtPi1Geo_ICP =====
section

/-!
# S4-EtPi1Geo, part (2): `locIdeal` on a pro-chart

`IC`'s `locIdeal` restated with target the generic pro-chart `proChart A K R0`, so that concrete instances
(`𝔽_q(T)`) unify first-order with the pro-chart's own `Semiring`/`Mul` paths (`locIdeal`'s `CommRing`-derived
`Ideal` type does not unify with them at instance transparency).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open CurveCoh

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  {C : Type} [CommRing C] (f : C →+* proChart A K R0) (Sm : Submonoid C) (𝔭 : Ideal C)
  (hloc : ∀ b : proChart A K R0, ∃ s ∈ Sm, ∃ y : C, f s * b = f y)

/-- `locIdeal` as an ideal of the pro-chart. -/
def locIdealP : Ideal (proChart A K R0) := locIdeal f Sm 𝔭 hloc

theorem mem_locIdealP {b : proChart A K R0} :
    b ∈ locIdealP f Sm 𝔭 hloc ↔ ∃ s ∈ Sm, ∃ x ∈ 𝔭, f s * b = f x := Iff.rfl

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Ev =====
section

/-!
# S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`

`phiR : 𝔽_q[u] → R_∞`, `u ↦ 1/T`, is injective and every element of `R_∞` has a denominator `s(1/T)` with
`s(0) ≠ 0` (`M0`); so (**`exists_den_mul`**) every `b` of the pro-chart `proChart R_fin 𝔽_q(T) R_∞` has
`s ∈ M0` with `s(1/T) · b` integral over `𝔽_q[u]`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial Places CurveCoh

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)]

/-- **Denominators at `∞`**: `s(1/T) · b` is integral over `𝔽_q[u]` for some `s` with `s(0) ≠ 0`. -/
theorem exists_den_mul (b : proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))) :
    ∃ s ∈ M0 Fq, ((algebraMap (Rinf Fq (RatFunc Fq)) (maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))).comp
      (phiR Fq)).IsIntegralElem (algebraMap (Rinf Fq (RatFunc Fq)) (maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
        (phiR Fq s) * (b : maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))) :=
  exists_isIntegralElem_mul (phiR Fq) (M0 Fq) (hsurj_phiR Fq) (phiR_injective Fq) (by simp [mem_M0]) _ b.2

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Disc =====
section

/-!
# S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures

`ζ` with `ζ ^ p ^ n = ζ` (a "constant") over a field `L'` of characteristic `p`, `R ⊆ L'` integrally closed with
fraction field `L'`: every `x ∈ L'⟮ζ⟯` integral over `R` lies in `R[ζ]` (**`mem_adjoin_of_pow_eq_self`**).
The discriminant of the power basis of `ζ` is a nonzero constant (`discr_pow_eq_self`), hence a unit of `R`, and
`Algebra.discr_mul_isIntegral_mem_adjoin` applies.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField

noncomputable section

section Disc

variable {L' Ω : Type} [Field L'] [Field Ω] [Algebra L' Ω] (p : ℕ) [hp : Fact p.Prime] [CharP L' p]

variable {R : Type} [CommRing R] [Algebra R L'] [Algebra R Ω] [IsScalarTower R L' Ω]
  [IsIntegrallyClosed R] [IsFractionRing R L']

/-- **Adjoining a constant**: an element of `L'⟮ζ⟯` integral over `R` lies in `R[ζ]`. -/
theorem mem_adjoin_of_pow_eq_self {ζ : Ω} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ p ^ n = ζ) {x : Ω} (hx : x ∈ L'⟮ζ⟯)
    (hxi : IsIntegral R x) : x ∈ Algebra.adjoin R {ζ} := by
  have hi : IsIntegral L' ζ := isIntegral_of_pow_eq_self p hn hζ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap L' Ω).injective p
  have hsep : IsSeparable L' ζ := by
    have h1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
    refine Polynomial.Separable.of_dvd (galois_poly_separable p (p ^ n) (dvd_pow_self p hn.ne')) ?_
    exact minpoly.dvd L' ζ (by rw [map_sub, map_pow, aeval_X, hζ, sub_self])
  have : Algebra.IsSeparable L' L'⟮ζ⟯ := (isSeparable_adjoin_simple_iff_isSeparable L' Ω).2 hsep
  have : FiniteDimensional L' L'⟮ζ⟯ := adjoin.finiteDimensional hi
  set pb := adjoin.powerBasis hi with hpb
  set d := Algebra.discr L' pb.basis
  have hgen : pb.gen = AdjoinSimple.gen L' ζ := adjoin.powerBasis_gen hi
  let f : L'⟮ζ⟯ →ₐ[R] Ω := (L'⟮ζ⟯).val.restrictScalars R
  have hf : Function.Injective f := (L'⟮ζ⟯).val.toRingHom.injective
  have hgi : IsIntegral R pb.gen := by
    rw [← isIntegral_algHom_iff f hf, hgen]
    exact isIntegral_of_pow_eq_self p hn hζ
  have hzi : IsIntegral R (⟨x, hx⟩ : L'⟮ζ⟯) := by
    rw [← isIntegral_algHom_iff f hf]
    exact hxi
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin L' (B := pb) hgi hzi
  -- `d` is a unit of `R`
  have hd0 : d ≠ 0 := Algebra.discr_not_zero_of_basis L' pb.basis
  have hdi : IsIntegral R d := Algebra.discr_isIntegral L' fun i => by
    rw [PowerBasis.coe_basis]
    exact hgi.pow _
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hdi
  have hdp : d ^ p ^ n = d := discr_pow_eq_self p hζ hi
  have h2 : 2 ≤ p ^ n := (Nat.one_lt_pow hn.ne' hp.out.one_lt)
  have hinv : algebraMap R L' (r ^ (p ^ n - 2)) * d = 1 := by
    rw [map_pow, hr, ← pow_succ]
    have : p ^ n - 2 + 1 = p ^ n - 1 := by omega
    rw [this]
    have h3 : d ^ (p ^ n - 1) * d = d * 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hdp, mul_one]
    exact mul_right_cancel₀ hd0 (by rw [h3, mul_comm, one_mul])
  have hx' : (⟨x, hx⟩ : L'⟮ζ⟯) ∈ Algebra.adjoin R {pb.gen} := by
    have := Subalgebra.smul_mem _ hmem (r ^ (p ^ n - 2))
    rwa [← algebraMap_smul L', smul_smul, hinv, one_smul] at this
  have hmap : x ∈ (Algebra.adjoin R {pb.gen}).map f := Subalgebra.mem_map.2 ⟨_, hx', rfl⟩
  rw [AlgHom.map_adjoin, Set.image_singleton, hgen] at hmap
  exact hmap

end Disc

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtLin_HLa =====
section

/-!
# S4-EtLin, HLa: `closedH` commutes with scalars

`closedH_smul` (an instance of the generic `adjIso_smul`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable (Λ : Type u) [CommRing Λ]

section Adj

variable {Z X : Scheme.{u}}

theorem closedH_smul (i : Z ⟶ X) [IsClosedImmersion i] (G : EtSh Λ Z) (n : ℕ) (r : Λ)
    (x : H Λ ((push i Λ).obj G) n) : closedH Λ i G n (r • x) = r • closedH Λ i G n x :=
  adjIso_smul (pullAdj i Λ) (unitSh Λ X) (pullConst Λ i (ModuleCat.of Λ Λ)).symm G n r x

end Adj

end RamanujanPetersson.EtLin

end

end


