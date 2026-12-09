-- Prove2me | Definitions.hex_5d.hex_07.Def_RPLib_FX_EtH2C_039
-- name    : RPLib_FX_EtH2C_039
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:34:13.836777+00:00
-- url     : https://prove2.me/theorems/5d072b56-13c9-5fee-be80-740634babf63
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 039
-- statement:
--   File 039 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_H2Pid`: S4-EtCompact, part 62: `H²(Spec A, Λ) = 0` for a PID with `cd(κ(η)) ≤ 1` (curve core, degree 2)
--   * `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
--   * `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_69.hex_2e.Def_RPLib_FX_EtH2C_016
import Definitions.hex_2f.hex_38.Def_RPLib_FX_EtH2C_034
import Definitions.hex_3d.hex_91.Def_RPLib_FX_EtH2C_035
import Definitions.hex_3b.hex_9f.Def_RPLib_FX_EtH2C_036

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 039

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_H2Pid`: S4-EtCompact, part 62: `H²(Spec A, Λ) = 0` for a PID with `cd(κ(η)) ≤ 1` (curve core, degree 2)
* `S4.Def_RP_EtCompact_Inert`: S4-EtCompact (b3c, part 2): `θ_s(II)` is the inertia group of a prime of the pro-chart; `(j_* G)_s̄ ≃ M^{I_s}`
* `S4.Def_RP_EtCompact_SpPr`: S4-EtCompact, (c) T1 SpOne part 2: the germ-computable specialization map `spHom'`
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_H2Pid =====
section

/-!
# S4-EtCompact, part 62: `H²(Spec A, Λ) = 0` for a PID with `cd(κ(η)) ≤ 1` (curve core, degree 2)

* **`H_two_eq_zero_of_root`**: `A` a PID, `H²(Spec κ(η), -) = 0`, `d` a unit of `A` with a primitive `d`-th root of
  unity in `A`, `d • Λ = 0`: `H²(Spec A, Λ) = 0` (`Λ_U ≅ g_* Λ_η` (`SgUnit.unitIsoPush`), `H_push_two_eq_zero'` with
  `Hs.hs_gen`);
* **`H_A1_two_eq_zero`**: `H²(A¹_k, Λ) = 0` for `k` algebraically closed, `ℓ ≠ char k`, `ℓ^m • Λ = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.H2Pid

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.GenFrac

/-- **`H²(Spec A, Λ) = 0`** for a PID `A` whose generic point has `H² = 0`. -/
theorem H_two_eq_zero_of_root (A : Type) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [IsIntegrallyClosed A]
    [IsNoetherianRing A] {Λ : Type} [CommRing Λ]
    (hη : ∀ (M : EtSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (e : H Λ M 2), e = 0)
    {d : ℕ} [NeZero d] (hdA : IsUnit (d : A)) {ζ₀ : A} (hζ₀ : IsPrimitiveRoot ζ₀ d) (hΛ : (d : Λ) = 0)
    (e : H Λ (unitSh Λ (Spec (CommRingCat.of A))) 2) : e = 0 := by
  have hζ : IsPrimitiveRoot (algebraMap A (SeparableClosure (κ0 A)) ζ₀) d :=
    hζ₀.map_of_injective Chart.alg_injective
  have hζG : ∀ σ : Gal (x0 A), σ (algebraMap A (SeparableClosure (κ0 A)) ζ₀) = algebraMap A _ ζ₀ := by
    intro σ
    rw [IsScalarTower.algebraMap_apply A (κ0 A) (SeparableClosure (κ0 A)), AlgEquiv.commutes]
  have hN : ∀ (σ : Gal (x0 A)) (v : stalk Λ (unitSh Λ _) (x0 A)), galRep Λ (unitSh Λ _) (x0 A) σ v = v := by
    intro σ v
    rw [galRep_unitSh]
    rfl
  have hd : ∀ v : stalk Λ (unitSh Λ (Spec ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) (x0 A),
      d • v = 0 := by
    intro v
    rw [← Nat.cast_smul_eq_nsmul Λ, hΛ, zero_smul]
  have h0 := H_push_two_eq_zero' hη (unitSh Λ _) (Hs.hs_gen (unitSh Λ _) hN hdA hζ hζG hd)
    (e.comp (Abelian.Ext.mk₀ (SgUnit.unitIsoPush A (Λ := Λ)).hom) (add_zero 2))
  have he : e = (e.comp (Abelian.Ext.mk₀ (SgUnit.unitIsoPush A (Λ := Λ)).hom) (add_zero 2)).comp
      (Abelian.Ext.mk₀ (SgUnit.unitIsoPush A (Λ := Λ)).inv) (add_zero 2) := by
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Abelian.Ext.comp_mk₀_id]
  rw [he, h0, Abelian.Ext.zero_comp]

end RamanujanPetersson.EtCompact.H2Pid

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

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K]
  [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] (s : P1 k)

/-- **`θ_s(II)` maps onto `I_s`.** -/
theorem map_II_eq_inertP1 (hs : IsClosed ({s} : Set (P1 k))) :
    ((II (Polynomial k) (p1Pt k s)).map
      (thetaP1 j s : Gal (GenBr.genPt (Polynomial k)) →* Gal (GenBr.genPt A))).map (GenBr.genToPi1 A K) =
      inertP1 K j s := by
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
  exact map_II_eq K j s (fun a => (iotaP1_spec j s a).symm) hs

/-- **(b3) on `P¹`**: `(j_* G)_s̄ ≃ M^{I_s}` for `s` closed, `G` lisse on `U = Spec A` with fibre representation
`M = G_η̄` of `π₁(U)` (`EssSurj.fibRep`), and `I_s = inertP1 K j s`. -/
def stalkEquivInert [IsIntegrallyClosed A] {Λ : Type} [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))
    (hG : IsLisse Λ G) (hs : IsClosed ({s} : Set (P1 k))) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (inertP1 K j s) :=
  (stalkEquivGen j G hG s hs).trans
    (LinearEquiv.ofEq _ _ (by rw [invH_genToPi1 K G hG, map_II_eq_inertP1 K j s hs]))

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

variable (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]

/-- **`(j_* G)_s̄ ≃ M^{I_s}` with underlying map `spHom'`.** -/
def stalkEquivInert' (G : EtSh Λ (Spec (CommRingCat.of A))) (hG : IsLisse Λ G) :
    stalk Λ ((push j Λ).obj G) s ≃ₗ[Λ] invH (EssSurj.fibRep A K G hG) (Inert.inertP1 K j s) :=
  (thetaIso j s G).toLinearEquiv.trans (Inert.stalkEquivInert K j s G hG hs)

end P1

end RamanujanPetersson.EtCompact.SpPr

end

end

-- ===== S4.Def_RP_EtH2C_InfC2 =====
section

/-!
# S4-EtH2-C phase T (InfC2): the tame step at `∞`

* `map_II_psiInf`: `ψ∞(II) = I∞` (`map_II_eq_inertP1`); `psiII : II →* I∞`, surjective and continuous;
* **`hT_inf`**: for `n ∈ II` with `ψ∞ n = 1` and every open `V ≤ Gal(η̄)`, some power `n ^ u` (`u` prime to `l`) is
  `v · π` with `v ∈ V`, `π ∈ Pw` (finite level `L`, `a = v_l |D_L|`, tame character `θ` of order `l ^ a` on `I∞`
  pulled back to `II`, `tame_pow_mem` at the level `L ⊔ L''` of `θ ∘ ψ`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.Inert
  RamanujanPetersson.EtH2W Polynomial

section Psi

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

theorem map_II_psiInf :
    (GenPt.II k[X] (tInf k)).map (psiInf k FK) = inertP1 FK (chartA1 k) (P1.infPt k) := by
  rw [← map_II_eq_inertP1 FK (chartA1 k) (P1.infPt k) (P1.isClosed_infPt k), Subgroup.map_map]
  rfl

/-- `ψ∞` restricted to `II`, onto `I∞`. -/
def psiII : GenPt.II k[X] (tInf k) →* inertP1 FK (chartA1 k) (P1.infPt k) :=
  ((psiInf k FK).comp (GenPt.II k[X] (tInf k)).subtype).codRestrict _ fun σ => by
    rw [← map_II_psiInf k FK]
    exact Subgroup.mem_map_of_mem _ σ.2

theorem coe_psiII (σ : GenPt.II k[X] (tInf k)) :
    (psiII k FK σ : Pi1 k[X] FK) = psiInf k FK σ := rfl

end Psi

section Tame

end Tame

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

end Pull

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]

/-- `II → ⊤ ⊓ I_b` (`b = ∞`). -/
def psiIIb (b : {b : P1 k // b ∉ Set.range (chartA1 k)}) :
    GenPt.II k[X] (tInf k) →* (⊤ ⊓ inertP1 FK (chartA1 k) b.1 : Subgroup (Pi1 k[X] FK)) :=
  (Subgroup.inclusion (show inertP1 FK (chartA1 k) (P1.infPt k) ≤ ⊤ ⊓ inertP1 FK (chartA1 k) b.1 by
    rw [bdA1_eq_inf k b, top_inf_eq])).comp (psiII k FK)

end A1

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

variable (hρ : IsOpen (ρ.ker : Set G))

theorem h2KCnj_inv_comp (x : H2K ρ Γ I hρ) :
    h2KCnj ρ Γ (fun s => (γ s)⁻¹) J I (hJinv Γ γ I J hJ) hρ (h2KCnj ρ Γ γ I J hJ hρ x) = x := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine congrArg Submodule.Quotient.mk (funext fun s => Subtype.ext (funext fun g => ?_))
  show ρ ((γ s)⁻¹ : Γ) (ρ (γ s) ((y s : (Γ ⊓ I s : Subgroup G) → M)
    (cnjS Γ γ I J hJ s (cnjS Γ (fun s => (γ s)⁻¹) J I (hJinv Γ γ I J hJ) s g)))) =
      (y s : (Γ ⊓ I s : Subgroup G) → M) g
  rw [cnjS_cnjS_inv, ← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul, inv_mul_cancel,
    Subgroup.coe_one, map_one, Module.End.one_apply]

/-- **`h2KCnj` is injective.** -/
theorem h2KCnj_injective : Function.Injective (h2KCnj ρ Γ γ I J hJ hρ) :=
  Function.LeftInverse.injective (h2KCnj_inv_comp ρ Γ γ I J hJ hρ)

end Cnj

section Re

end Re

end RamanujanPetersson.EtH2C

end

end


