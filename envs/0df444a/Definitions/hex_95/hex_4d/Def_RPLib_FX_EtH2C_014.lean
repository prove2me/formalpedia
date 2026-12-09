-- Prove2me | Definitions.hex_95.hex_4d.Def_RPLib_FX_EtH2C_014
-- name    : RPLib_FX_EtH2C_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:09:28.530672+00:00
-- url     : https://prove2.me/theorems/954d1208-3f1f-5142-bee4-e7840618153c
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 014
-- statement:
--   File 014 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
--   * `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
--   * `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
--   * `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
--   * `S4.Def_RP_EtPi1Geo_ICP`: S4-EtPi1Geo, part (2): `locIdeal` on a pro-chart
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--   * `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_52.hex_d7.Def_RPLib_FX_EtH2C_010
import Definitions.hex_06.hex_a5.Def_RPLib_FX_EtH2C_011
import Definitions.hex_97.hex_98.Def_RPLib_FX_EtH2C_012

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 014

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_SheafExt`: S4-EtCompact, O9b part 4: comparing extensions of `Λ_X` by lisse sheaves on `Spec A`
* `S4.Def_RP_EtCompact_GenTr`: S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point
* `S4.Def_RP_EtCompact_InGal`: S4-EtCompact (b3d): stabilizers of primes upstairs map onto inertia groups of the pro-chart
* `S4.Def_RP_EtH2C_KAr`: S4-EtH2-C (K arithmetic): `|Π_s Z¹/Π_s B¹| = |H2K| · |H¹ / H¹_par|`
* `S4.Def_RP_EtPi1Geo_ICP`: S4-EtPi1Geo, part (2): `locIdeal` on a pro-chart
* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
* `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
* `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
* `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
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

variable {Λ : Type*} [CommRing Λ] {G : Type*} [Group G] {M₁ M₂ E₁ E₂ : Type*} [AddCommGroup M₁] [Module Λ M₁]
  [AddCommGroup M₂] [Module Λ M₂] [AddCommGroup E₁] [Module Λ E₁] [AddCommGroup E₂] [Module Λ E₂]
  {ρ₁ : Representation Λ G M₁} {ρ₂ : Representation Λ G M₂} {ρE₁ : Representation Λ G E₁}
  {ρE₂ : Representation Λ G E₂} {i₁ : M₁ →ₗ[Λ] E₁} {i₂ : M₂ →ₗ[Λ] E₂} {p₁ : E₁ →ₗ[Λ] Λ} {p₂ : E₂ →ₗ[Λ] Λ}

variable (h₁ : IsRepExt ρ₁ ρE₁ i₁ p₁) (w₁ : E₁) (hw₁ : p₁ w₁ = 1) (h₂ : IsRepExt ρ₂ ρE₂ i₂ p₂) (w₂ : E₂)
  (hw₂ : p₂ w₂ = 1) (u : M₁ →ₗ[Λ] M₂)

theorem extMap_equivariant (hu : ∀ g, u ∘ₗ ρ₁ g = ρ₂ g ∘ₗ u)
    (huc : ∀ g, u (extCocycle h₁ w₁ g) = extCocycle h₂ w₂ g) (g : G) (v : E₁) :
    extMap h₁ w₁ hw₁ h₂ w₂ hw₂ u (ρE₁ g v) = ρE₂ g (extMap h₁ w₁ hw₁ h₂ w₂ hw₂ u v) := by
  apply (extIso h₂ w₂ hw₂).injective
  rw [extIso_extMap, extIso_apply h₂ w₂ hw₂ (ρE₂ g _), extIsoFun_equivariant h₂ w₂ hw₂ g,
    ← extIso_apply h₂ w₂ hw₂, extIso_extMap, extIso_apply h₁ w₁ hw₁ (ρE₁ g v), extIsoFun_equivariant h₁ w₁ hw₁ g,
    ← extIso_apply h₁ w₁ hw₁]
  exact extRep_prodMap _ _ u hu huc g _

theorem extMap_w : extMap h₁ w₁ hw₁ h₂ w₂ hw₂ u w₁ = w₂ := by
  apply (extIso h₂ w₂ hw₂).injective
  rw [extIso_extMap, extIso_apply h₁ w₁ hw₁, extIsoFun_self, extIso_apply h₂ w₂ hw₂, extIsoFun_self]
  simp

end Alg

section General

end General

section Spec

end Spec

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_GenTr =====
section

/-!
# S4-EtCompact (b3b): the generic stalk of `j'_* i^* G` on the chart of `P¹` at a boundary point

* `galTrEquiv g y : Gal (g y) ≃* Gal y`: the Galois transport `GalTr.galTr` along an open immersion is bijective;
* `chainIso j' i Λ G η : (j'_* i^* G)_{j' η} ≅ G_{i η}` for open immersions `j' : U' ⟶ X`, `i : U' ⟶ Y` and `η : U'`,
  with **`chainIso_stalkAut`** (Galois equivariance);
* `exists_gen`: for open immersions of a nonempty `U'` into spectra of domains there is `η` mapping to both generic
  points; `genIso`, `genGal` and **`genIso_galRep`**: the generic stalks are equivariantly isomorphic;
* `invH ρ H` (invariants under a subgroup), `invEquiv` (transport along an equivariant isomorphism) and
  **`stalkEquivGen j G hG s hs`**: for `j : Spec A ⟶ P¹` an open immersion and `s` a closed point,
  `(j_* G)_s̄ ≃ (G_η̄)^{θ(II)}` with `II` the inertia subgroup of `Gal(η̄_{A¹})` at the point `p1Pt k s` of the chart.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtCompact.GenTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.GalTr

universe u

section Equiv

end Equiv

section Chain

end Chain

section Gen

end Gen

section Inv

variable {Λ : Type*} [CommRing Λ] {Γ Γ' V W : Type*} [Group Γ] [Group Γ'] [AddCommGroup V] [Module Λ V]
  [AddCommGroup W] [Module Λ W]

/-- **Invariants transported along an equivariant isomorphism.** -/
def invEquiv (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ' W) (θ : Γ ≃* Γ') (e : V ≃ₗ[Λ] W)
    (he : ∀ σ v, e (ρ σ v) = ρ' (θ σ) (e v)) (H : Subgroup Γ) :
    invH ρ H ≃ₗ[Λ] invH ρ' (H.map (θ : Γ →* Γ')) :=
  e.ofSubmodules _ _ (map_invH ρ ρ' θ e he H)

end Inv

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt

end P1

end RamanujanPetersson.EtCompact.GenTr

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

section Lift

variable (h : Function.Surjective (algebraMap K κ))

variable [IsGalois κ Ω]

attribute [local instance] topB

theorem smul_resκ (τ : Ω ≃ₐ[Eκ A K Ω κ h] Ω) (J : Ideal (integralClosure R0 Ω)) : resκ A K Ω κ h τ • J = τ • J := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  exact Iff.rfl

end Lift

end RamanujanPetersson.EtCompact.InGal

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

theorem ker_resK : LinearMap.ker (resK ρ Γ I hρ) = (Z1par ρ Γ I).comap (Z1 ρ Γ).subtype := by
  ext c
  exact (mem_ker_resK ρ Γ I hρ c).trans Iff.rfl

end

end RamanujanPetersson.EtH2C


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

variable {f Sm 𝔭} (hf : Function.Injective f) [𝔭.IsPrime] (hS : ∀ s ∈ Sm, s ∉ 𝔭)

include hf hS in
theorem locIdealP_isPrime : (locIdealP f Sm 𝔭 hloc).IsPrime := locIdeal_isPrime hloc hf hS

variable {G' : Type} [Group G'] [MulSemiringAction G' C] {r : G' → Pi1 A K}
  (hr : ∀ (σ : G') (x : C), f (σ • x) = r σ • f x) (hfix : ∀ (σ : G'), ∀ s ∈ Sm, r σ • f s = f s)

include hf hS hr hfix in
theorem mem_inertia_locIdealP_iff (σ : G') :
    r σ ∈ inertiaP (locIdealP f Sm 𝔭 hloc) ↔ σ ∈ 𝔭.inertia G' :=
  mem_inertia_locIdeal_iff hloc hf hS hr hfix σ

end RamanujanPetersson.EtPi1Geo

end


end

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

/-- `K_U` of `𝔽_q(T)`. -/
abbrev MF (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] : Type :=
  maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq)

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

set_option synthInstance.maxHeartbeats 400000 in
include hgen in
theorem isIntegral_iota (c : proChart A K (Polynomial k)) : IsIntegral (Rinf Fq (RatFunc Fq)) (ι c) := by
  let g : Polynomial k →+* BInf Fq := ((ι.toRingHom).comp (algebraMap (Polynomial k) (maxUnram A K))).codRestrict
    (integralClosure (Rinf Fq (RatFunc Fq)) (MF Fq)) hgen
  have hx : IsIntegral (BInf Fq) (ι.toRingHom (c : maxUnram A K)) :=
    IsIntegral.map_of_comp_eq (R := Polynomial k) (S := maxUnram A K) (T := BInf Fq) (U := MF Fq) g ι.toRingHom
      (RingHom.ext fun _ => rfl) c.2
  exact isIntegral_trans (R := Rinf Fq (RatFunc Fq)) (A := BInf Fq) _ hx

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_DescM =====
section

/-!
# S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension

`F = Frac A'` of characteristic `p`, `FK ⊇ F` generated by constants, `FK` acting on `F̄ = AlgebraicClosure F`.
**`mem_maxUnram_of_unrIn_const`**: every finite Galois `L/FK` inside `F̄`, unramified over `A'`, lies in
`maxUnram A' F`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Descent

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra FK (AlgebraicClosure F)] [IsScalarTower F FK (AlgebraicClosure F)]

set_option maxHeartbeats 1000000 in
/-- **Descent**: a finite Galois extension of `FK` unramified over `A'` lies in `maxUnram A' F`. -/
theorem mem_maxUnram_of_unrIn_const (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x})
    (L : IntermediateField FK (AlgebraicClosure F)) (hL : UnrIn A' FK (AlgebraicClosure F) L)
    {z : AlgebraicClosure F} (hz : z ∈ L) : z ∈ maxUnram A' F := by
  classical
  have hcF : CharP FK p := charP_of_injective_algebraMap (algebraMap F FK).injective p
  have hcW : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap (algebraMap F _).injective p
  obtain ⟨hfd, hgal, hunr⟩ := hL
  obtain ⟨α, rfl⟩ := exists_eq_adjoin_simple L
  have hαi : IsIntegral FK α :=
    (isIntegral_iff (S := FK⟮α⟯) (x := AdjoinSimple.gen FK α)).1 (Algebra.IsIntegral.isIntegral _)
  -- roots of the minimal polynomial lie in `FK⟮α⟯`
  have hroots : ∀ β, β ∈ (minpoly FK α).aroots (AlgebraicClosure F) → β ∈ FK⟮α⟯ := fun β hβ => by
    let τ0 := (algHomAdjoinIntegralEquiv FK hαi).symm ⟨β, hβ⟩
    have h1 : τ0 (AdjoinSimple.gen FK α) = β := algHomAdjoinIntegralEquiv_symm_apply_gen FK hαi _
    have h2 : τ0.fieldRange = FK⟮α⟯ := AlgHom.fieldRange_of_normal τ0
    have h3 : β ∈ τ0.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, h1⟩
    rwa [h2] at h3
  have hrep : ∀ y, y ∈ FK⟮α⟯ → ∃ h : FK[X], aeval α h = y := fun y hy => exists_aeval_eq hαi hy
  choose! hpol hhpol using hrep
  set R0 := ((minpoly FK α).aroots (AlgebraicClosure F)).toFinset with hR0
  set T : Finset FK := (minpoly FK α).coeffs ∪ (hpol z).coeffs ∪ R0.biUnion (fun β => (hpol β).coeffs) with hT
  obtain ⟨ζ, hζ, hTζ⟩ := exists_const_of_finset p hgen T
  set E : IntermediateField F (AlgebraicClosure F) := F⟮algebraMap FK (AlgebraicClosure F) ζ⟯ with hE
  obtain ⟨n, hn, hpow⟩ := hζ.map (algebraMap FK (AlgebraicClosure F))
  have hEc : ∀ c ∈ T, algebraMap FK (AlgebraicClosure F) c ∈ E := fun c hc => algebraMap_mem_adjoin (hTζ c hc)
  have hEmax : E ≤ maxUnram A' F := adjoin_simple_le_iff.2
    (Kummer.mem_maxUnram_of_isConst A' (K := F) (p := p) one_pos (by rw [pow_one]; exact ⟨n, hn, hpow⟩))
  have hEfd : FiniteDimensional F E := adjoin.finiteDimensional (isIntegral_of_pow_eq_self p hn hpow)
  have hEFK : ∀ e ∈ E, ∃ c : FK, algebraMap FK (AlgebraicClosure F) c = e := fun e he => by
    have hle : E ≤ (⊥ : IntermediateField FK (AlgebraicClosure F)).restrictScalars F :=
      adjoin_simple_le_iff.2 (mem_bot.2 ⟨ζ, rfl⟩)
    exact mem_bot.1 (hle he)
  have hEL : E ≤ (FK⟮α⟯).restrictScalars F := fun e he => by
    obtain ⟨c, rfl⟩ := hEFK e he
    exact (FK⟮α⟯).algebraMap_mem c
  -- the minimal polynomial over `E`
  obtain ⟨μ', hμ'⟩ := exists_map_eq E (minpoly FK α) fun c hc => hEc c (by simp [hT, hc])
  have haev : ∀ (h : FK[X]) (h' : Polynomial E), h'.map (algebraMap E (AlgebraicClosure F)) =
      h.map (algebraMap FK (AlgebraicClosure F)) → ∀ y : AlgebraicClosure F, aeval y h' = aeval y h :=
      fun h h' hh y => by
    rw [aeval_def, eval₂_eq_eval_map, hh, ← eval₂_eq_eval_map, ← aeval_def]
  have hμ'α : aeval α μ' = 0 := by rw [haev _ μ' hμ' α, minpoly.aeval]
  have hμ'0 : μ' ≠ 0 := fun h => by
    have h1 := hμ'
    rw [h, Polynomial.map_zero, eq_comm, Polynomial.map_eq_zero] at h1
    exact minpoly.ne_zero hαi h1
  have hαE : IsIntegral E α := (show IsAlgebraic E α from ⟨μ', hμ'0, hμ'α⟩).isIntegral
  have hmemE : ∀ y, y ∈ FK⟮α⟯ → (∀ c ∈ (hpol y).coeffs, c ∈ T) → y ∈ E⟮α⟯ := fun y hy hc => by
    rw [← hhpol y hy]
    exact aeval_mem_of_coeffs (E⟮α⟯) (mem_adjoin_simple_self E α) _ fun c hc' =>
      (E⟮α⟯).algebraMap_mem ⟨_, hEc c (hc c hc')⟩
  have hzE : z ∈ E⟮α⟯ := hmemE z hz fun c hc => by simp [hT, hc]
  have hrootE : ∀ β ∈ R0, β ∈ E⟮α⟯ := fun β hβ =>
    hmemE β (hroots β (Multiset.mem_toFinset.1 hβ)) fun c hc => by
      simp only [hT, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨β, hβ, hc⟩
  -- `E⟮α⟯ / E` is Galois
  have hsepμ : (minpoly FK α).Separable := by
    rw [← minpoly_gen]; exact IsGalois.separable FK _
  have hsep : μ'.Separable := by
    rw [← separable_map (algebraMap E (AlgebraicClosure F)), hμ', separable_map]; exact hsepμ
  have hroot' : μ'.rootSet (AlgebraicClosure F) ⊆ E⟮α⟯ := fun β hβ => by
    obtain ⟨-, hβ0⟩ := (mem_rootSet.1 hβ)
    rw [haev _ μ' hμ' β] at hβ0
    exact hrootE β (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨minpoly.ne_zero hαi, hβ0⟩))
  have hadj : adjoin E (μ'.rootSet (AlgebraicClosure F)) = E⟮α⟯ :=
    le_antisymm (adjoin_le_iff.2 hroot') (adjoin_simple_le_iff.2 (subset_adjoin _ _ (mem_rootSet.2 ⟨hμ'0, hμ'α⟩)))
  have hspl : (μ'.map (algebraMap E (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have := adjoin_rootSet_isSplittingField hspl
  have hg0 : IsGalois E (adjoin E (μ'.rootSet (AlgebraicClosure F))) := IsGalois.of_separable_splitting_field hsep
  have hg : IsGalois E (E⟮α⟯) := hadj ▸ hg0
  refine le_maxUnram_of_unrIn A' F E hEmax (E⟮α⟯) ⟨adjoin.finiteDimensional hαE, hg, ?_⟩ z hzE
  -- unramified: an inertia element `σ` extends to an inertial `τ ∈ Gal(FK⟮α⟯/FK)`
  have hL'L : ∀ y ∈ E⟮α⟯, y ∈ FK⟮α⟯ := by
    have h1 : E⟮α⟯ ≤ extendScalars hEL :=
      adjoin_simple_le_iff.2 ((mem_extendScalars hEL).2 (mem_adjoin_simple_self FK α))
    exact fun y hy => (mem_extendScalars hEL).1 (h1 hy)
  intro Q' hQ'
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  let B := integralClosure A' (FK⟮α⟯)
  let B' := integralClosure A' (E⟮α⟯)
  let ι' : B' →+* B :=
    { toFun := fun b => ⟨⟨((b : E⟮α⟯) : AlgebraicClosure F), hL'L _ (b : E⟮α⟯).2⟩,
        (isIntegral_coe_iff (FK⟮α⟯) _).2 ((isIntegral_coe_iff (E⟮α⟯) _).1 b.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι'inj : Function.Injective ι' := fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun b : B => ((b : FK⟮α⟯) : AlgebraicClosure F)) h))
  letI : Algebra B' B := ι'.toAlgebra
  haveI : Algebra.IsIntegral B' B :=
    ⟨fun x => isIntegral_of_algebraMap_comp (R := A') (S := B') (T := B) (fun _ => rfl) (integralClosure.isIntegral x)⟩
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral Q' (⊥ : Ideal B) (by
    rw [Ideal.comap_bot_of_injective (algebraMap B' B) hι'inj]; exact bot_le)
  -- `β = σ α` and the extension `τ`
  set g' := AdjoinSimple.gen E α
  set β : AlgebraicClosure F := ((σ g' : E⟮α⟯) : AlgebraicClosure F) with hβdef
  have hβ : aeval β (minpoly FK α) = 0 := by
    have h0 : aeval g' μ' = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      show (E⟮α⟯).val (aeval g' μ') = 0
      rw [← aeval_algHom_apply]
      exact hμ'α
    have h1 : aeval (σ g') μ' = 0 := by
      rw [show σ g' = σ.toAlgHom g' from rfl, aeval_algHom_apply, h0, map_zero]
    have h2 : aeval β μ' = 0 := by
      rw [hβdef, show ((σ g' : E⟮α⟯) : AlgebraicClosure F) = (E⟮α⟯).val (σ g') from rfl, aeval_algHom_apply, h1,
        map_zero]
    rwa [haev _ μ' hμ' β] at h2
  have hβm : β ∈ (minpoly FK α).aroots (AlgebraicClosure F) := mem_aroots.2 ⟨minpoly.ne_zero hαi, hβ⟩
  let τ0 : FK⟮α⟯ →ₐ[FK] AlgebraicClosure F := (algHomAdjoinIntegralEquiv FK hαi).symm ⟨β, hβm⟩
  have hτ0g : τ0 (AdjoinSimple.gen FK α) = β := algHomAdjoinIntegralEquiv_symm_apply_gen FK hαi _
  let τ : FK⟮α⟯ ≃ₐ[FK] FK⟮α⟯ := τ0.restrictNormal' (FK⟮α⟯)
  have hτ : ∀ y, ((τ y : FK⟮α⟯) : AlgebraicClosure F) = τ0 y := fun y =>
    AlgHom.restrictNormal_commutes τ0 (FK⟮α⟯) y
  -- `τ0` and `σ` agree on `E⟮α⟯`
  let incl : E⟮α⟯ →+* FK⟮α⟯ := ((E⟮α⟯).val : E⟮α⟯ →+* AlgebraicClosure F).codRestrict (FK⟮α⟯)
    fun y => hL'L _ y.2
  have hEfix : ∀ e : E, τ0 (incl (algebraMap E (E⟮α⟯) e)) = algebraMap E (AlgebraicClosure F) e := fun e => by
    obtain ⟨c, hc⟩ := hEFK e e.2
    have h1 : incl (algebraMap E (E⟮α⟯) e) = algebraMap FK (FK⟮α⟯) c := Subtype.ext hc.symm
    rw [h1, AlgHom.commutes]
    exact hc
  let φ2 : E⟮α⟯ →ₐ[E] AlgebraicClosure F :=
    { (τ0 : FK⟮α⟯ →+* AlgebraicClosure F).comp incl with commutes' := hEfix }
  have hφ : (E⟮α⟯).val.comp (σ : E⟮α⟯ →ₐ[E] E⟮α⟯) = φ2 := by
    refine (adjoin.powerBasis hαE).algHom_ext ?_
    rw [adjoin.powerBasis_gen]
    show ((σ g' : E⟮α⟯) : AlgebraicClosure F) = τ0 (incl g')
    rw [show incl g' = AdjoinSimple.gen FK α from Subtype.ext rfl, hτ0g]
  have hagree : ∀ y : E⟮α⟯, τ0 (incl y) = ((σ y : E⟮α⟯) : AlgebraicClosure F) := fun y =>
    (DFunLike.congr_fun hφ y).symm
  -- `τ` is inertial at `Q`
  have hτQ : τ ∈ Q.inertia (FK⟮α⟯ ≃ₐ[FK] FK⟮α⟯) := by
    refine AddSubgroup.mem_inertia.2 fun x => ?_
    have hyL : ((x : FK⟮α⟯) : AlgebraicClosure F) ∈ FK⟮α⟯ := (x : FK⟮α⟯).2
    set y := ((x : FK⟮α⟯) : AlgebraicClosure F) with hydef
    have hy := hhpol y hyL
    obtain ⟨ζx, hζx, hTx⟩ := exists_const_of_finset p hgen (hpol y).coeffs
    obtain ⟨m, hm, hpowx⟩ := hζx.map (algebraMap FK (AlgebraicClosure F))
    have hyM : y ∈ adjoin (E⟮α⟯) {algebraMap FK (AlgebraicClosure F) ζx} := by
      set M := adjoin (E⟮α⟯) {algebraMap FK (AlgebraicClosure F) ζx}
      have hFM : ∀ f : F, algebraMap F (AlgebraicClosure F) f ∈ M := fun f =>
        M.algebraMap_mem (⟨algebraMap F (AlgebraicClosure F) f, (E⟮α⟯).algebraMap_mem (algebraMap F E f)⟩ : E⟮α⟯)
      have hζM : algebraMap FK (AlgebraicClosure F) ζx ∈ M := mem_adjoin_simple_self _ _
      have hζi : IsIntegral F ζx := isIntegral_of_pow_eq_self p (R := F) hm
        ((algebraMap FK (AlgebraicClosure F)).injective (by rw [map_pow]; exact hpowx))
      rw [← hy]
      refine aeval_mem_of_coeffs M ((adjoin (E⟮α⟯) _).algebraMap_mem g') _ fun c hc => ?_
      obtain ⟨r, hr⟩ := exists_aeval_eq hζi (hTx c hc)
      rw [← hr, ← IsScalarTower.toAlgHom_apply F FK (AlgebraicClosure F), ← aeval_algHom_apply,
        IsScalarTower.toAlgHom_apply]
      exact aeval_mem_of_coeffs M hζM r fun f _ => hFM f
    haveI : FiniteDimensional E (E⟮α⟯) := adjoin.finiteDimensional hαE
    haveI : FiniteDimensional F (E⟮α⟯) := Module.Finite.trans E (E⟮α⟯)
    haveI : IsScalarTower A' F (E⟮α⟯) := IsScalarTower.of_algebraMap_eq fun a =>
      Subtype.ext (IsScalarTower.algebraMap_apply A' F (AlgebraicClosure F) a)
    haveI : IsIntegrallyClosed B' := integralClosure.isIntegrallyClosedOfFiniteExtension F
    haveI : IsFractionRing B' (E⟮α⟯) := integralClosure.isFractionRing_of_finite_extension F _
    haveI : CharP (E⟮α⟯) p := charP_of_injective_algebraMap (algebraMap F (E⟮α⟯)).injective p
    have hyi : IsIntegral B' y := isIntegral_of_algebraMap_comp (R := A') (S := B') (T := AlgebraicClosure F)
      (fun a => (IsScalarTower.algebraMap_apply A' (E⟮α⟯) (AlgebraicClosure F) a).symm)
      ((isIntegral_coe_iff (FK⟮α⟯) _).1 x.2)
    have hyB' := mem_adjoin_of_pow_eq_self p (L' := E⟮α⟯) (R := B') hm hpowx hyM hyi
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hyB'
    obtain ⟨f, hf⟩ := (AlgHom.mem_range _).1 hyB'
    let ζB : B := ⟨⟨algebraMap FK (AlgebraicClosure F) ζx, (FK⟮α⟯).algebraMap_mem ζx⟩,
      (isIntegral_coe_iff (FK⟮α⟯) _).2 (isIntegral_of_pow_eq_self p hm hpowx)⟩
    let cB : B →+* AlgebraicClosure F := ((FK⟮α⟯).val : FK⟮α⟯ →+* AlgebraicClosure F).comp
      (B.val : B →+* FK⟮α⟯)
    have hx : x = (f.map ι').eval ζB := by
      apply Subtype.ext; apply Subtype.ext
      show y = cB ((f.map ι').eval ζB)
      rw [eval_map, hom_eval₂, ← hf, aeval_def]
      rfl
    rw [hx]
    refine sub_mem_of_eval_map ι' (MulSemiringAction.toRingHom _ B τ) (MulSemiringAction.toRingHom _ B' σ)
      (fun b => ?_) Q (fun b => ?_) f ζB ?_
    · apply Subtype.ext; apply Subtype.ext
      show ((τ (incl (b : E⟮α⟯)) : FK⟮α⟯) : AlgebraicClosure F) = ((σ (b : E⟮α⟯) : E⟮α⟯) : AlgebraicClosure F)
      rw [hτ, hagree]
    · have h1 : σ • b - b ∈ Q' := AddSubgroup.mem_inertia.1 hσ b
      rw [← hQc] at h1
      exact h1
    · apply Subtype.ext; apply Subtype.ext
      show ((τ (algebraMap FK (FK⟮α⟯) ζx) : FK⟮α⟯) : AlgebraicClosure F) = algebraMap FK (AlgebraicClosure F) ζx
      rw [hτ, AlgHom.commutes]
  have hτ1 : τ = 1 := by
    rw [hunr Q hQ] at hτQ
    exact Subgroup.mem_bot.1 hτQ
  have hβα : β = α := by
    rw [← hτ0g, ← hτ (AdjoinSimple.gen FK α), hτ1]
    rfl
  have hσg : σ g' = g' := Subtype.ext hβα
  apply AlgEquiv.coe_toAlgHom_injective
  refine (adjoin.powerBasis hαE).algHom_ext ?_
  rw [adjoin.powerBasis_gen]
  exact hσg

end Descent

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Cmp =====
section

/-!
# S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification

`A'` a domain with fraction field `F` (characteristic `p`), `FK ⊇ F` algebraic and generated by constants
(`hgen`), `AK` an `A'`-algebra integral over `A'` with `AK → FK` (e.g. `A'_K = K ⊗ A'`, `FK = Frac A'_K`).
* `phiFK : FK →ₐ[F] F̄`, `iotaK : F̄ ≃ₐ[F] F̄K` (`FK`-linear for `phiFK`);
* `jι` (S4-EtPi1) is bijective (`jK_surjective`, by the descent `mem_maxUnram_of_unrIn_const`);
  **`iota : maxUnram AK FK ≃ₐ[F] maxUnram A' F`** its inverse, `iota_algebraMap` (`ι` is `phiFK` on `FK`);
* **`cmp : Pi1 AK FK ≃ₜ* pi1geo A' F q`** (`q = p ^ e`, `FK` containing the constants of `F̄K`: `hcl`),
  **`cmp_apply`**: `cmp g x = iota (g (iota.symm x))`.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Cmp

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK AK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra.IsAlgebraic F FK] [CommRing AK] [Algebra A' AK] [Algebra AK FK] [IsScalarTower A' AK FK]
  [Algebra.IsIntegral A' AK]

theorem iotaK_phiFK (c : FK) : iotaK F FK (phiFK F FK c) = algebraMap FK (AlgebraicClosure FK) c := by
  letI := algFK F FK
  haveI := towerFK F FK
  haveI : IsAlgClosure FK (AlgebraicClosure F) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := F) FK⟩
  exact (IsAlgClosure.equiv FK (AlgebraicClosure F) (AlgebraicClosure FK)).commutes c

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_Asm1 =====
section

/-!
# S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`

The concrete field identification **`iotaR : maxUnram k[X] FK ≃+* maxUnram R_fin 𝔽_q(T)`** (`iotaA1`
followed by `maxUnram 𝔽_q[X] = maxUnram R_fin`), the matching **`rA1 σ = pi1Congr (cmpA1 σ)`** with
`hrA1 : iotaR (σ y) = rA1 σ (iotaR y)`, the chart hypotheses `hevA` (`s ↦ s(1/T)`) and `hgenA`, and the
resulting boundary prime **`primeA1`** of `𝔽_q(T)` with **`mem_inertP1_A1_iff`**:
`σ ∈ inertP1 FK (chartA1 k) ∞ ↔ rA1 σ ∈ I(primeA1)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtCompact.GenFld RamanujanPetersson.Lefschetz Polynomial CurveCoh Places

section Asm1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem mem_iotaR_symm (x : MF Fq) : (x : AlgebraicClosure (RatFunc Fq)) ∈ maxUnram Fq[X] (RatFunc Fq) := by
  rw [hU Fq]; exact x.2

omit [Fintype Fq] [CharP Fq p] in
theorem isIntegral_of_isConst {x : MF Fq} {n : ℕ} (hn : 0 < n) (hx : x ^ p ^ n = x) :
    _root_.IsIntegral (Rinf Fq (RatFunc Fq)) x := by
  have hp : 1 < p ^ n := Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt
  refine ⟨X ^ (p ^ n) - X, monic_X_pow_sub (degree_X_le.trans_lt (by exact_mod_cast hp)), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_X, hx, sub_self]

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtH2C_H2KTr =====
section

/-!
# S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups

* `z1Pull`: pull back locally constant cocycles along a continuous hom of subgroups compatible with the actions;
* for `φ : G' →* G`, `e : Γ' ≃ₜ* Γ` with `e g = φ g`, and inertia families on the same index set with
  `g ∈ I' s ↔ φ g ∈ I s` on `Γ'`: `iotS`, `kapS` (`Γ ⊓ I s ⇄ Γ' ⊓ I' s`), `piTr` and
  **`h2KTr : H2K (ρ ∘ φ) Γ' I' ≃ₗ H2K ρ Γ I`**.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open CurveCoh PerfectCx RamanujanPetersson.EtPi1Geo

section Pull

end Pull

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)
  {S : Type} (I : S → Subgroup G) (I' : S → Subgroup G')
  (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s)

theorem trP_trQ (p : Z1 ρ Γ × (S → M)) : trP ρ φ e he (trQ ρ φ e he p) = p :=
  Prod.ext (Subtype.ext (funext fun g => congrArg (p.1 : Γ → M) (e.apply_symm_apply g))) rfl

end Tr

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

end Cnj

section Re

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (Γ : Subgroup G) {S S' : Type}
  (σ : S' ≃ S) (I : S → Subgroup G) (hρ : IsOpen (ρ.ker : Set G))

/-- **`H2K` reindexing**: `H2K ρ Γ (I ∘ σ) ≃ₗ H2K ρ Γ I`. -/
def h2KRe : H2K ρ Γ (fun s' => I (σ s')) hρ ≃ₗ[k] H2K ρ Γ I hρ :=
  Submodule.Quotient.equiv _ _ (reE ρ Γ σ I) (by
    ext x
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      refine ⟨(p.1, fun s => p.2 (σ.symm s)), ?_⟩
      show cx1 ρ Γ I hρ (p.1, fun s => p.2 (σ.symm s)) = reE ρ Γ σ I (cx1 ρ Γ (fun s' => I (σ s')) hρ p)
      rw [cx1_re ρ Γ σ I hρ p, LinearEquiv.apply_symm_apply]
    · rintro ⟨p, rfl⟩
      refine ⟨cx1 ρ Γ (fun s' => I (σ s')) hρ (p.1, fun s' => p.2 (σ s')), ⟨_, rfl⟩, ?_⟩
      show reE ρ Γ σ I (cx1 ρ Γ (fun s' => I (σ s')) hρ (p.1, fun s' => p.2 (σ s'))) = cx1 ρ Γ I hρ p
      rw [← cx1_re' ρ Γ σ I hρ p, LinearEquiv.apply_symm_apply])

end Re

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_LerC =====
section

/-!
# S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`), from the proof of `LerayG.H_push_two_eq_zero_of`:
* `delta2 adj N : Hom(A, R¹R N) →+ Ext²(A, R N)` (the two boundary maps), `delta2_comp_pi` (it kills sections that
  lift to `R (I/N)`), **`delta2_surjective`** when `Ext²(B, N) = 0`;
* **`card_ext_two_le`**: `Nat.card Ext²(A, R N) ≤ Nat.card (Hom(A, R¹R N) ⧸ im Hom(A, R (I/N)))` (finite quotient).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.PreservesZeroMorphisms]
  [L.PreservesMonomorphisms] {A : C} {B : D} (eAB : L.obj A ≅ B) [HasExt.{w} C] [HasExt.{w} D]

include adj eAB in
/-- **The Leray count.** -/
theorem card_ext_two_le (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0)
    [Finite ((A ⟶ R1 R N) ⧸ (Preadditive.rightComp A (cokernel.π (pushπ R N))).range)] :
    Nat.card (Ext.{w} A (R.obj N) 2) ≤
      Nat.card ((A ⟶ R1 R N) ⧸ (Preadditive.rightComp A (cokernel.π (pushπ R N))).range) := by
  have hle : (Preadditive.rightComp A (cokernel.π (pushπ R N))).range ≤ (delta2.{w} adj N).ker := by
    rintro _ ⟨a, rfl⟩
    exact delta2_comp_pi adj N a
  refine Nat.card_le_card_of_surjective (QuotientAddGroup.lift _ (delta2.{w} adj N) hle) ?_
  intro e
  obtain ⟨y, rfl⟩ := delta2_surjective adj eAB N h2 e
  exact ⟨QuotientAddGroup.mk y, rfl⟩

end LerayG

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

end RamanujanPetersson.EtH2C

end

end


