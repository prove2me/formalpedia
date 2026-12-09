-- Prove2me | Definitions.hex_b0.hex_46.Def_RPLib_FX_EtH2C_040
-- name    : RPLib_FX_EtH2C_040
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:34:46.717547+00:00
-- url     : https://prove2.me/theorems/b046ecd6-423a-5985-a45f-fbd5911b7a2f
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 040
-- statement:
--   File 040 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtH2C_HcCo`: S4-EtH2-C (S, part 3c): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`; `H²_c(A¹, -)` on constant sheaves
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_2f.hex_38.Def_RPLib_FX_EtH2C_034
import Definitions.hex_c4.hex_6a.Def_RPLib_FX_EtH2C_037

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 040

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
* `S4.Def_RP_EtPi1_FunB`: S4-EtPi1, O8 (part 2): functoriality of `π₁`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtH2C_HcCo`: S4-EtH2-C (S, part 3c): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`; `H²_c(A¹, -)` on constant sheaves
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

variable {r : Pi1 A K → Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)} (hr : ∀ (σ : Pi1 A K) (y : maxUnram A K),
  ι (σ y) = r σ (ι y))

set_option synthInstance.maxHeartbeats 400000 in
include hr in
theorem fMap_smul (σ : Pi1 A K) (c : proChart A K (Polynomial k)) :
    fMap K Fq ι hgen (σ • c) = r σ • fMap K Fq ι hgen c := by
  apply Subtype.ext
  show ι (σ (c : maxUnram A K)) = r σ (ι c)
  exact hr σ c

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1_FunB =====
section

/-!
# S4-EtPi1, O8 (part 2): functoriality of `π₁`

`A → A'`, `K → K'` compatible, `ι : K̄ →ₐ[K] K̄'`.

* `jι : K_U(A) →ₐ[K] K_U(A')` (`map_mem_maxUnram`);
* `pi1Fun ι : π₁(A') →* π₁(A)`, `σ ↦ σ|_{K_U(A)}` (restriction to the normal subextension `jι(K_U(A))`),
  characterized by `jι (pi1Fun ι σ y) = σ (jι y)` (`pi1Fun_apply`, `pi1Fun_eq_iff`);
* `pi1Fun_continuous`; `pi1Fun_mem_pi1geo` (geometric to geometric); `pi1Fun_isFrobLift` (Frobenius lifts to
  Frobenius lifts); `pi1Fun_comp` (composition along `A → A' → A''`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace EtPi1

open GalCover CurveCoh

noncomputable section

section FunB

variable {A K A' K' : Type} [CommRing A] [Field K] [Algebra A K]
  [CommRing A'] [Field K'] [Algebra A' K'] [Algebra K K'] [Algebra A A'] [Algebra A K']
  [IsScalarTower A K K'] [IsScalarTower A A' K']
  (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure K')

theorem pi1Fun_apply (σ : Pi1 A' K') (y : maxUnram A K) : jι ι (pi1Fun ι σ y) = σ (jι ι y) := by
  letI : Algebra (maxUnram A K) (maxUnram A' K') := (jι ι).toRingHom.toAlgebra
  haveI : IsScalarTower K (maxUnram A K) (maxUnram A' K') := IsScalarTower.of_algHom (jι ι)
  exact AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) (maxUnram A K) y

theorem pi1Fun_eq_iff (σ : Pi1 A' K') (τ : Pi1 A K) :
    pi1Fun ι σ = τ ↔ ∀ y, jι ι (τ y) = σ (jι ι y) := by
  constructor
  · rintro rfl y
    exact pi1Fun_apply ι σ y
  · intro h
    exact AlgEquiv.ext fun y => jι_injective ι ((pi1Fun_apply ι σ y).trans (h y).symm)

theorem pi1Fun_continuous : Continuous (pi1Fun (A := A) (A' := A') ι) := by
  refine continuous_of_continuousAt_one (pi1Fun ι) ?_
  intro s hs
  rw [map_one] at hs
  rw [Filter.mem_map]
  obtain ⟨F, hF, hFs⟩ := (krullTopology_mem_nhds_one_iff K (maxUnram A K) s).1 hs
  have := hF
  let b := Module.finBasis K F
  let W : Set (Pi1 A' K') := ⋂ i, (fixElt A' K' (jι ι (b i : maxUnram A K)) : Set (Pi1 A' K'))
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => fixElt_isOpen A' K' _
  have h1 : (1 : Pi1 A' K') ∈ W := Set.mem_iInter.2 fun i => (fixElt A' K' _).one_mem
  refine Filter.mem_of_superset (hW.mem_nhds h1) ?_
  intro σ hσ
  have hσ' : ∀ i, pi1Fun ι σ (b i : maxUnram A K) = (b i : maxUnram A K) := by
    intro i
    have h : σ (jι ι (b i : maxUnram A K)) = jι ι (b i : maxUnram A K) := Set.mem_iInter.1 hσ i
    exact jι_injective ι ((pi1Fun_apply ι σ _).trans h)
  apply hFs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hlin : (pi1Fun ι σ).toLinearMap ∘ₗ F.val.toLinearMap = F.val.toLinearMap :=
    b.ext fun i => hσ' i
  exact LinearMap.congr_fun hlin ⟨x, hx⟩

end FunB

section Comp

end Comp

end

end EtPi1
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

variable (q : ℕ)

omit hp [IsDomain A'] [IsFractionRing A' F] [CharP F p] [Algebra.IsIntegral A' AK] in
theorem pi1Fun_mem_pi1geo_K (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK) :
    EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom σ ∈ pi1geo A' F q := by
  refine (mem_pi1geo A' F q _).2 fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := hq
  have hx' : IsConst p x := (isConst_pow_iff p he x).1 hx
  have hx2 : IsConst p (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom x) :=
    hx'.map (EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom)
  obtain ⟨c, hc⟩ := hcl _ (hx2.map (maxUnram AK FK).val)
  have h1 : EtPi1.jι (A := A') (A' := AK) (iotaK F FK).toAlgHom x = algebraMap FK (maxUnram AK FK) c :=
    Subtype.ext hc.symm
  apply EtPi1.jι_injective (A := A') (A' := AK) (iotaK F FK).toAlgHom
  rw [EtPi1.pi1Fun_apply, h1, AlgEquiv.commutes]

/-- `π₁(AK) → π₁^geo(A')`, `σ ↦ ι σ ι⁻¹`. -/
def cmpHom (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) :
    Pi1 AK FK →* pi1geo A' F q :=
  (EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom).codRestrict (pi1geo A' F q)
    (pi1Fun_mem_pi1geo_K p A' F FK AK q hq hcl)

theorem cmpHom_coe (hq : ∃ e, 0 < e ∧ q = p ^ e)
    (hcl : ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x) (σ : Pi1 AK FK) :
    (cmpHom p A' F FK AK q hq hcl σ : Pi1 A' F) = EtPi1.pi1Fun (A := A') (A' := AK) (iotaK F FK).toAlgHom σ :=
  rfl

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtH2C_HcCo =====
section

/-!
# S4-EtH2-C (S, part 3c): `H^n_c` with `H^{n+1}_c = 0` is a `CohFun`; `H²_c(A¹, -)` on constant sheaves

`H^n_c(X, -)` is a `CohFun` (`hcCoh`, `Def_RP_EtH2C_HcCh`) when `H^{n+1}_c = 0`, and
**`hc2Fun k h3 : HcFun Λ`**, `M ↦ H²_c(A¹, M)`, is `hcCoh ∘ cS`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLin

universe u

section A1

variable (k : Type) [Field k] {Λ : Type} [CommRing Λ]

/-- **`H²_c(A¹, -)` on constant sheaves** as an `HcFun` (`h3`: `H³_c(A¹, -) = 0`). -/
def hc2Fun (h3 : ∀ (F : EtSh Λ (A1 k)) (e : (A1.cpt k).Hc Λ Set.univ F 3), e = 0) : HcFun Λ :=
  (hcCoh (A1.cpt k) 2 h3).toHcFun (cS k Λ)

theorem hc2Fun_map (h3 : ∀ (F : EtSh Λ (A1 k)) (e : (A1.cpt k).Hc Λ Set.univ F 3), e = 0)
    {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (x : (hc2Fun k h3).obj M) :
    (hc2Fun k h3).map g x = hcMapU Λ (A1.cpt k) ((cS k Λ).map g) 2 x := rfl

end A1

end RamanujanPetersson.EtH2C

end

end


