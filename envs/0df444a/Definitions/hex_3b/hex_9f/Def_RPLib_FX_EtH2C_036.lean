-- Prove2me | Definitions.hex_3b.hex_9f.Def_RPLib_FX_EtH2C_036
-- name    : RPLib_FX_EtH2C_036
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:30:41.228161+00:00
-- url     : https://prove2.me/theorems/3b9f8647-b935-5935-97d8-3ceff04b1f16
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 036
-- statement:
--   File 036 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtH2C_TmL`: S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic
--   * `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
--   * `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--   * `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
--   * `S4.Def_RP_EtH2C_ImB`: S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_8f.hex_a2.Def_RPLib_FX_EtH2C_027
import Definitions.hex_78.hex_5e.Def_RPLib_FX_EtH2C_030

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 036

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtH2C_TmL`: S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic
* `S4.Def_RP_EtPi1Geo_ChC`: S4-EtPi1Geo, part (2): the base map of the chart at `∞` is `X ↦ 1/T`
* `S4.Def_RP_EtH2C_InfC1`: S4-EtH2-C phase T (InfC1): finite levels of the absolute inertia `II` at `∞`
* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
* `S4.Def_RP_EtH2C_Fin2`: S4-EtH2-C (F7): `H¹(II, M)` is finite, `|H¹(II, M)| ≤ |M|`
* `S4.Def_RP_EtH2C_ImB`: S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`
-/

set_option autoImplicit false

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

section Closed

end Closed

end General

section Point

variable {Y : Scheme.{u}} (y : Y)

variable (Λ : Type u) [CommRing Λ]

/-- **`H^(n+1)_c({y}, F) = 0`** for a closed point `y` with algebraically closed residue field. -/
theorem hc_closedPt_eq_zero [IsAlgClosed (Y.residueField y)] (hy : IsClosed ({y} : Set Y)) (F : EtSh Λ Y)
    (n : ℕ) (e : HcSet Λ {y} F (n + 1)) : e = 0 := by
  have : IsClosedImmersion (Y.fromSpecResidueField y) := isClosed_singleton_iff_isClosedImmersion.mp hy
  revert e
  rw [← Scheme.range_fromSpecResidueField y]
  intro e
  apply (hcRangeEquiv (Y.fromSpecResidueField y) F (n + 1)).injective
  rw [map_zero]
  exact H_ptOf_eq_zero y Λ _ n _

end Point

section P1

end P1

end RamanujanPetersson.EtCompact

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

theorem iotaP1_spec (a : Polynomial k) :
    algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A)) (iotaP1 j s a) =
      phiP1 j s (algebraMap (Polynomial k) (genS (Polynomial k)).Ω a) := by
  have h := congrArg Subtype.val ((IntermediateField.botEquiv (GenBr.genField A)
    (SeparableClosure (GenBr.genField A))).symm_apply_apply ((iotaF j s).codRestrict _ (phiP1_mem_bot j s) a))
  rw [IntermediateField.botEquiv_symm] at h
  exact h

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

end Gen

section Rep

end Rep

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- **The inertia group `I_s ≤ π₁(U)` at the boundary point `s`**: the inertia of the prime `P_s` of the
pro-chart `proChart A K k[X]`, with `k[X]` acting through the base map `iotaP1 j s` of the chart at `s`. -/
def inertP1 : Subgroup (Pi1 A K) :=
  letI : Algebra (Polynomial k) (GenBr.genField A) := (iotaP1 j s).toAlgebra
  letI : Algebra (Polynomial k) K := ((GenBr.fracIso A K).symm.toRingHom.comp (iotaP1 j s)).toAlgebra
  letI : Algebra (Polynomial k) (maxUnram A K) :=
    ((algebraMap K (maxUnram A K)).comp (algebraMap (Polynomial k) K)).toAlgebra
  letI : Algebra (Polynomial k) (SeparableClosure (GenBr.genField A)) :=
    ((algebraMap (GenBr.genField A) (SeparableClosure (GenBr.genField A))).comp (iotaP1 j s)).toAlgebra
  haveI : IsScalarTower (Polynomial k) K (maxUnram A K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg (algebraMap (GenBr.genField A)
      (SeparableClosure (GenBr.genField A))) ((GenBr.fracIso A K).apply_symm_apply (iotaP1 j s a)).symm
  haveI : IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A)) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  (chartPrime K j s (fun a => (iotaP1_spec j s a).symm)).inertia (Pi1 A K)

end P1

end RamanujanPetersson.EtCompact.Inert

end

end

-- ===== S4.Def_RP_EtH2C_TmL =====
section

/-!
# S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic

At a finite Galois level `L` of the absolute picture (S4-AbsWild `locData k h0 hk L`), with the constants `k → A → L`:
* `hres_L`, `hv0_L`: residues are constants (from `res_QL`, `hk`) and constants have valuation `≥ 0`;
* **`isCyclic_inertia_quot`**: `inertia(Q_L) ⧸ G_1` is cyclic (tame character into `kˣ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.AbsWild RamanujanPetersson.Swan IsDedekindDomain

variable {A K Ω : Type} [CommRing A] [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  (k : Type) [Field k] [IsAlgClosed k] [Algebra k A]
  {Q : Ideal (integralClosure A Ω)} [Q.IsPrime] (h0 : Q.comap (algebraMap A (integralClosure A Ω)) ≠ ⊥)
  (hk : ∀ a : A, ∃ c : k, a - algebraMap k A c ∈ Q.comap (algebraMap A (integralClosure A Ω)))
  (L : FiniteGaloisIntermediateField K Ω)

include h0 hk

/-- **`inertia(Q_L) ⧸ G_1` is cyclic.** -/
theorem isCyclic_inertia_quot :
    IsCyclic ((QL Q L).inertia (L ≃ₐ[K] L) ⧸ (locData k h0 hk L).ramFn.lower 1) := by
  letI : Algebra k L := ((algebraMap A L).comp (algebraMap k A)).toAlgebra
  exact isCyclic_quot_lower (locData k h0 hk L) (hres_L k h0 hk L) (hv0_L k h0 hk L)

end RamanujanPetersson.EtH2C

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

variable [IsAlgClosed K]

/-- **The base map of the chart at `∞`**: a relation `α(a) β(b) = β(b')` on the overlap holds for `ι`. -/
theorem iotaP1_inf_mul (a b b' : Polynomial K) (h : algebraMap _ (Lx K) a * betaA1 K b = betaA1 K b') :
    iotaP1 (chartA1 K) (P1.infPt K) a * resA (Polynomial K) (GenBr.genPt _) b =
      resA (Polynomial K) (GenBr.genPt _) b' := by
  apply (algebraMap (GenBr.genField (Polynomial K)) (SeparableClosure (GenBr.genField (Polynomial K)))).injective
  rw [map_mul, iotaP1_spec]
  show sepP1 (chartA1 K) (P1.infPt K) ((sepE (Polynomial K)).symm (algebraMap _ _ a)) * _ = _
  rw [sepE_symm_algebraMap]
  unfold sepP1
  refine trSep_resA _ _ (psiInf K) (GenBr.genPt (Lx K)) (psiInf_w K (genEta_fst _ _ _ _)) _ _ a b b' ?_
  rw [psi_res_fst, psi_res_snd, psi_res_snd, ← map_mul, h]

theorem iotaP1_inf_X :
    iotaP1 (chartA1 K) (P1.infPt K) Polynomial.X * resA (Polynomial K) (GenBr.genPt _) Polynomial.X = 1 := by
  have h := iotaP1_inf_mul K Polynomial.X Polynomial.X 1 (by
    rw [betaA1_X, map_one, IsLocalization.Away.mul_invSelf])
  rwa [map_one] at h

theorem iotaP1_inf_C (c : K) :
    iotaP1 (chartA1 K) (P1.infPt K) (Polynomial.C c) = resA (Polynomial K) (GenBr.genPt _) (Polynomial.C c) := by
  have h := iotaP1_inf_mul K (Polynomial.C c) 1 (Polynomial.C c) (by
    rw [map_one, mul_one, betaA1_C, IsScalarTower.algebraMap_apply K (Polynomial K) (Lx K) c,
      Polynomial.algebraMap_eq])
  rwa [map_one, mul_one] at h

variable (FK : Type) [Field FK] [Algebra (Polynomial K) FK] [IsFractionRing (Polynomial K) FK]

/-- **`ι(X) = 1/T`** in the function field. -/
theorem fracIso_symm_iotaP1_X :
    (GenBr.fracIso (Polynomial K) FK).symm (iotaP1 (chartA1 K) (P1.infPt K) Polynomial.X) =
      (algebraMap (Polynomial K) FK Polynomial.X)⁻¹ := by
  have e : resA (Polynomial K) (GenBr.genPt _) Polynomial.X =
      GenBr.fracIso (Polynomial K) FK (algebraMap _ FK Polynomial.X) :=
    (TorSec.fracIso_algebraMap (Polynomial K) FK Polynomial.X).symm
  have h := iotaP1_inf_X K
  rw [e] at h
  have h2 : (GenBr.fracIso (Polynomial K) FK).symm (iotaP1 (chartA1 K) (P1.infPt K) Polynomial.X *
      GenBr.fracIso (Polynomial K) FK (algebraMap (Polynomial K) FK Polynomial.X)) = 1 := by rw [h, map_one]
  rw [map_mul, RingEquiv.symm_apply_apply] at h2
  exact eq_inv_of_mul_eq_one_left h2

theorem fracIso_symm_iotaP1_C (c : K) :
    (GenBr.fracIso (Polynomial K) FK).symm (iotaP1 (chartA1 K) (P1.infPt K) (Polynomial.C c)) =
      algebraMap (Polynomial K) FK (Polynomial.C c) := by
  rw [iotaP1_inf_C, RingEquiv.symm_apply_eq]
  exact (TorSec.fracIso_algebraMap (Polynomial K) FK (Polynomial.C c)).symm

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

/-- `phiL L : II →* inertia(Q_L)`. -/
def phiL (L : FL k) : GenPt.II k[X] (tInf k) →* DL k L :=
  ((fL k L).comp (GenPt.II k[X] (tInf k)).subtype).codRestrict _ fun σ => fL_mem_inertia k σ.2 L

theorem coe_phiL (L : FL k) (σ : GenPt.II k[X] (tInf k)) : (phiL k L σ : L ≃ₐ[GenFrac.κ0 k[X]] L) = fL k L σ :=
  rfl

/-- `KL L = ker (II → inertia(Q_L) ⧸ G_1)`. -/
def KL (L : FL k) : Subgroup (GenPt.II k[X] (tInf k)) :=
  ((QuotientGroup.mk' (WL k L)).comp (phiL k L)).ker

instance KL_normal (L : FL k) : (KL k L).Normal := MonoidHom.normal_ker _

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_TrK =====
section

/-!
# S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`

* `repEquiv ρ g`: `ρ g` as a linear equivalence;
* `PP_tInf_comap`: `PP(t∞)` lies over `t∞`;
* `exists_inj_conj`: `H¹(stab Q) ↪ H¹(II(t∞))` (conjugation by `g` with `g Q = PP`);
* `exists_inj_gen`: `H¹(II, (j∞* G|U∞)_η̄) ↪ H¹(II, ρ_G ∘ ψ∞)` (`GenTr.genIso`);
* `exists_inj_inf`: `H¹(II, ρ ∘ ψ∞) ↪ H¹(I∞, ρ)` (`inf_desc`);
* `exists_inj_bd`: `H¹(I∞, ρ) ↪ H1K ρ ⊤ I` (one boundary point);
* **`exists_inj_K`**: the composite.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Gen

end Gen

variable (k : Type) [Field k] [IsAlgClosed k]

variable (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

/-- **Boundary step**: `H¹(I∞, ρ) ↪ H1K ρ ⊤ I` (the only boundary point of `A¹` is `∞`). -/
theorem exists_inj_bd {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]
    (ρ : Representation Λ (Pi1 k[X] FK) M) (hρ : IsOpen (ρ.ker : Set (Pi1 k[X] FK))) :
    ∃ F : H1 ρ (inertP1 FK (chartA1 k) (P1.infPt k)) →
      H1K ρ ⊤ (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ,
      Function.Injective F := by
  let s₀ : {b : P1 k // b ∉ Set.range (chartA1 k)} :=
    ⟨P1.infPt k, fun h => (P1.mem_range_chartA1_iff k _).1 h rfl⟩
  have hS : ∀ s, s = s₀ := fun s => Subtype.ext (by
    by_contra h
    exact s.2 ((P1.mem_range_chartA1_iff k s.1).2 h))
  obtain ⟨F₂, hF₂⟩ := exists_inj_H1K ρ ⊤
    (fun b : {b : P1 k // b ∉ Set.range (chartA1 k)} => inertP1 FK (chartA1 k) b.1) hρ s₀ hS
  let e : inertP1 FK (chartA1 k) (P1.infPt k) ≃* (⊤ ⊓ inertP1 FK (chartA1 k) s₀.1 : Subgroup (Pi1 k[X] FK)) :=
    MulEquiv.subgroupCongr (top_inf_eq _).symm
  have he : Continuous e.symm := continuous_subtype_val.subtype_mk _
  obtain ⟨F₁, hF₁⟩ := exists_inj_H1 ρ ρ _ _ e (LinearEquiv.refl Λ M) (fun _ _ => rfl)
    (exists_z1_of_equiv ρ ρ _ _ e he _ fun _ _ => rfl)
  exact ⟨F₂ ∘ F₁, hF₂.comp hF₁⟩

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

theorem exists_level_z1 {c : GenPt.II k[X] (tInf k) → M} (hc : c ∈ Z1 ρ (GenPt.II k[X] (tInf k))) :
    ∃ L : FL k, ∀ x : GenPt.II k[X] (tInf k), fL k L x = 1 → c x = 0 := by
  have hcl := hc.1
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hcl.isOpen_fiber 0)
  have h1U : (1 : Gal (GenBr.genPt k[X])) ∈ U := by
    have h : (1 : GenPt.II k[X] (tInf k)) ∈ (Subtype.val ⁻¹' U : Set (GenPt.II k[X] (tInf k))) := by
      rw [hUe]
      exact Z1_one ρ _ hc
    exact h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
  obtain ⟨L, hL⟩ := exists_level k V.toSubgroup V.isOpen'
  refine ⟨L, fun x hx => ?_⟩
  have h : x ∈ (Subtype.val ⁻¹' U : Set (GenPt.II k[X] (tInf k))) := hV (hL _ hx)
  rw [hUe] at h
  exact h

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImB =====
section

/-!
# S4-EtH2-C (F8b, part B): `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` is onto, with kernel inside `Γ(X, im)`

* `dUf_surj`: every class is `δ_U` of a section of `Q` (`I` injective), lifted along `flatU`;
* `dUf_eq_zero`: `dUf a = 0` implies `a` factors through `image(j_* I → j_* Q)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem dUf_eq_zero (G : EtSh Λ U) (a : unitSh Λ X ⟶ (push j Λ).obj (LerayG.Qt G)) (h : dUf j G a = 0) :
    ∃ y, Preadditive.rightComp (unitSh Λ X) (Abelian.image.ι (LerayG.pushπ (push j Λ) G)) y = a := by
  obtain ⟨x₂, hx⟩ := Ext.covariant_sequence_exact₃ _ (injPres_shortExact G) _ (zero_add 1) h
  obtain ⟨b', rfl⟩ := (Ext.mk₀_bijective _ _).2 x₂
  rw [Ext.mk₀_comp_mk₀] at hx
  have hb' := (Ext.mk₀_bijective _ _).1 hx
  obtain ⟨b, rfl⟩ := flatU_surjective j _ b'
  rw [← flatU_comp] at hb'
  have hb := flatU_injective j _ hb'
  refine ⟨b ≫ Abelian.factorThruImage (LerayG.pushπ (push j Λ) G), ?_⟩
  show (b ≫ Abelian.factorThruImage _) ≫ Abelian.image.ι _ = a
  rw [Category.assoc, Abelian.image.fac]
  exact hb

end RamanujanPetersson.EtH2C

end

end


