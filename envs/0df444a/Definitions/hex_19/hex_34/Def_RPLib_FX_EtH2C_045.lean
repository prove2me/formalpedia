-- Prove2me | Definitions.hex_19.hex_34.Def_RPLib_FX_EtH2C_045
-- name    : RPLib_FX_EtH2C_045
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:38:13.094578+00:00
-- url     : https://prove2.me/theorems/1934338a-7383-523c-b776-dd2200d490c9
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 045
-- statement:
--   File 045 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtPi1Geo_FmP`: S4-EtPi1Geo, part (2): the prime matching at `∞` for `Inert.inertP1`
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_5d.hex_07.Def_RPLib_FX_EtH2C_039
import Definitions.hex_b0.hex_46.Def_RPLib_FX_EtH2C_040
import Definitions.hex_c5.hex_40.Def_RPLib_FX_EtH2C_041

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 045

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
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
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
/-- **Inertia at `∞` matches**: `r σ ∈ I(primeInf) ↔ σ ∈ I(P_∞)`. -/
theorem mem_inertia_primeInf_iff (σ : Pi1 A K) :
    r σ ∈ inertiaP (primeInf K j hΦ Fq ι hgen hev) ↔
      σ ∈ (chartPrime K j (P1.infPt k) hΦ).inertia (Pi1 A K) := by
  haveI := chartPrime_isPrime K j (P1.infPt k) hΦ
  refine mem_inertia_locIdealP_iff _ (fMap_injective K Fq ι hgen) (hS_inf K j hΦ)
    (fun σ x => (fMap_smul K Fq ι hgen hr σ x)) ?_ σ
  rintro τ _ ⟨P, -, rfl⟩
  rw [← fMap_smul K Fq ι hgen hr]
  congr 1
  apply Subtype.ext
  show τ (algebraMap (Polynomial k) (maxUnram A K) P) = algebraMap (Polynomial k) (maxUnram A K) P
  rw [IsScalarTower.algebraMap_apply (Polynomial k) K (maxUnram A K), AlgEquiv.commutes]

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

set_option synthInstance.maxHeartbeats 400000 in
/-- **`I_∞` matches**: `σ ∈ inertP1 K j ∞ ↔ r σ ∈ I(primeP1)`. -/
theorem mem_inertP1_inf_iff {r : Pi1 A K → Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)}
    (hr : ∀ (σ : Pi1 A K) (y : maxUnram A K), ι (σ y) = r σ (ι y)) (σ : Pi1 A K) :
    σ ∈ inertP1 K j (P1.infPt k) ↔
      r σ ∈ inertiaP (primeP1 K j Fq ι hgen hev) := by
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
  exact (mem_inertia_primeInf_iff K j (fun a => (iotaP1_spec j (P1.infPt k) a).symm) Fq ι hgen hev hr σ).symm

end RamanujanPetersson.EtPi1Geo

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

theorem psiII_surjective : Function.Surjective (psiII k FK) := by
  rintro ⟨τ, hτ⟩
  rw [← map_II_psiInf k FK] at hτ
  obtain ⟨σ, hσ, rfl⟩ := hτ
  exact ⟨⟨σ, hσ⟩, rfl⟩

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

theorem psiIIb_surjective (b : {b : P1 k // b ∉ Set.range (chartA1 k)}) :
    Function.Surjective (psiIIb k FK b) := by
  rintro ⟨τ, -, hτ⟩
  rw [bdA1_eq_inf k b] at hτ
  obtain ⟨σ, hσ⟩ := psiII_surjective k FK ⟨τ, hτ⟩
  refine ⟨σ, Subtype.ext ?_⟩
  have h := congrArg Subtype.val hσ
  exact h

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoA =====
section

/-!
# S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA

section Geo

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK] {Λ : Type} [CommRing Λ]

/-- `(hc2Fun k h3).obj M` is `H²_c(A¹, cS M)` (definitionally), as a named equivalence: later steps use it
instead of unfolding `hc2Fun` in the kernel. -/
def hc2Equiv (h3 : ∀ (F : EtSh Λ (A1 k)) (e : (A1.cpt k).Hc Λ Set.univ F 3), e = 0) (M : ModuleCat.{0} Λ) :
    (hc2Fun k h3).obj M ≃ₗ[Λ] (A1.cpt k).Hc Λ Set.univ ((cS k Λ).obj M) 2 :=
  LinearEquiv.refl Λ _

end Geo

end RamanujanPetersson.EtH2C

end

end


