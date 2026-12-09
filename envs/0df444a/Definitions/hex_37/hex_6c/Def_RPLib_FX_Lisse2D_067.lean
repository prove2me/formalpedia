-- Prove2me | Definitions.hex_37.hex_6c.Def_RPLib_FX_Lisse2D_067
-- name    : RPLib_FX_Lisse2D_067
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:27:00.207126+00:00
-- url     : https://prove2.me/theorems/376cae6d-df7a-5fb7-8ff9-1a0fd3f69023
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 067
-- statement:
--   File 067 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
--   * `S4.Def_RP_CP4a_Trans`: S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues
--   * `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
--   * `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
--   * `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
--   * `S4.Def_RP_Cone_ResOrb`: S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate
--   * `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_8f.hex_75.Def_RPLib_FX_Lisse2D_058
import Definitions.hex_9f.hex_c6.Def_RPLib_FX_Lisse2D_060
import Definitions.hex_b0.hex_bf.Def_RPLib_FX_Lisse2D_061
import Definitions.hex_a8.hex_a9.Def_RPLib_FX_Lisse2D_062

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 067

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_GenFld`: S4-EtCompact (b3c, part 1): the field isomorphism behind `thetaP1` and the base map of the chart at `s`
* `S4.Def_RP_CP4a_Trans`: S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues
* `S4.Def_RP_CP4a_Bres`: S4-CP4a, part e3a: the constant residue map of a boundary prime
* `S4.Def_RP_CP4a_Bdry`: S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)
* `S4.Def_RP_JacFrob_Val2`: S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`
* `S4.Def_RP_Cone_ResOrb`: S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate
* `S4.Def_RP_EtCompact_RelAdd`: S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`
-/

set_option autoImplicit false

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

variable (A0 A : Type) [CommRing A0] [IsDomain A0] [CommRing A] [IsDomain A]
  {U' : Scheme.{0}} (j' : U' ⟶ Spec (CommRingCat.of A0)) [IsOpenImmersion j']
  (i : U' ⟶ Spec (CommRingCat.of A)) [IsOpenImmersion i]

theorem trGal_apply (η : U') {x0 : Spec (CommRingCat.of A0)} {x1 : Spec (CommRingCat.of A)} (h0 : j' η = x0)
    (h1 : i η = x1) (σ : Gal x0) (x : SeparableClosure ((Spec (CommRingCat.of A)).residueField x1)) :
    trGal A0 A j' i η h0 h1 σ x = trSep A0 A j' i η h0 h1 (σ ((trSep A0 A j' i η h0 h1).symm x)) := by
  subst h0 h1
  rfl

end Tr

section P1

open RamanujanPetersson.EtCompact.RelFull RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

end P1

end RamanujanPetersson.EtCompact.GenFld

end

end

-- ===== S4.Def_RP_CP4a_Trans =====
section

/-!
# S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues

* `isInvariant_proChart`: `(proChart A K R0)^{π₁(U)} = R0` (`R0` integrally closed with fraction field `K`).
* `exists_smul_of_under_eq'`: `π₁(U)` is transitive on the primes of the pro-chart over a prime of `R0` (profinite).
* `exists_stab_of_algEquiv`: the stabilizer of `Q` surjects onto `Aut((B ⧸ Q)/(R0 ⧸ Q ∩ R0))`.
* `exists_pi1geo_smul`: two primes `Q, Q'` (finite residue rings of `q`-power order) on which every `r ∈ R0` has the
  same constant residue are conjugate under `π₁^geo`.
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

noncomputable section

section Trans

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]

variable {p e : ℕ} [hp : Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 200000 in
/-- **Geometric transitivity**: boundary-type primes with the same constant residues on `R0` are `π₁^geo`-conjugate. -/
theorem exists_pi1geo_smul [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K] (he : 0 < e)
    (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
    {Q Q' : Ideal (proChart A K R0)} [Q.IsPrime] [Q'.IsPrime] [Finite (R0 ⧸ Q.under R0)]
    (hcard : ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)
    (hres : ∀ r : R0, ∀ c ∈ constSub A K R0 p e,
      algebraMap R0 (proChart A K R0) r - c ∈ Q → algebraMap R0 (proChart A K R0) r - c ∈ Q') :
    ∃ g ∈ pi1geo A K (p ^ e), Q' = g • Q := by
  have hres' : ∀ r : R0, ∀ c ∈ constSub A K R0 p e,
      algebraMap R0 (proChart A K R0) r - c ∈ Q' → algebraMap R0 (proChart A K R0) r - c ∈ Q := by
    intro r c hc h'
    obtain ⟨c0, hc0, h0⟩ := exists_const_sub_mem he hζ hcard (algebraMap R0 (proChart A K R0) r)
    have h0' := hres r c0 hc0 h0
    have hcc : c0 = c := const_eq_of_sub_mem he (Ideal.IsPrime.ne_top ‹_›) hc0 hc (by
      have h2 := Q'.sub_mem h' h0'
      rwa [sub_sub_sub_cancel_left] at h2)
    rw [← hcc]
    exact h0
  have hunder : Q.under R0 = Q'.under R0 := by
    ext r
    simp only [Ideal.under, Ideal.mem_comap]
    constructor
    · intro h
      simpa using hres r 0 (zero_mem _) (by simpa using h)
    · intro h
      simpa using hres' r 0 (zero_mem _) (by simpa using h)
  obtain ⟨σ, hσ⟩ := exists_smul_of_under_eq' Q Q' hunder
  have hσc : ∀ r : R0, ∀ c ∈ constSub A K R0 p e, algebraMap R0 (proChart A K R0) r - c ∈ Q →
      algebraMap R0 (proChart A K R0) r - σ • c ∈ Q := by
    intro r c hc h
    have h1 : algebraMap R0 (proChart A K R0) r - σ • c ∈ Q' := by
      rw [hσ]
      have h2 := Ideal.smul_mem_pointwise_smul σ _ Q h
      rwa [smul_sub, smul_algebraMap] at h2
    exact hres' r _ ((constSmul R0 p e σ ⟨c, hc⟩).2) h1
  let e0 := resEquiv A K R0 p e he hζ Q hcard
  let eR : (proChart A K R0 ⧸ Q) ≃+* (proChart A K R0 ⧸ Q) := e0.symm.trans ((constSmul R0 p e σ).trans e0)
  have heR : ∀ c : constSub A K R0 p e, eR (Ideal.Quotient.mk Q (c : proChart A K R0)) =
      Ideal.Quotient.mk Q (σ • (c : proChart A K R0)) := by
    intro c
    show e0 (constSmul R0 p e σ (e0.symm (e0 c))) = _
    rw [e0.symm_apply_apply]
    rfl
  have hcomm : ∀ y : R0 ⧸ Q.under R0, eR (algebraMap _ _ y) = algebraMap _ _ y := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨c, hc, hrc⟩ := exists_const_sub_mem he hζ hcard (algebraMap R0 (proChart A K R0) r)
    change eR (Ideal.Quotient.mk Q (algebraMap R0 (proChart A K R0) r)) =
      Ideal.Quotient.mk Q (algebraMap R0 (proChart A K R0) r)
    rw [Ideal.Quotient.eq.2 hrc, heR ⟨c, hc⟩]
    exact (Ideal.Quotient.eq.2 ((Ideal.Quotient.eq.1 (Ideal.Quotient.eq.2 (hσc r c hc hrc))))).symm.trans
      (Ideal.Quotient.eq.2 hrc)
  obtain ⟨δ, hδQ, hδ⟩ := exists_stab_of_algEquiv Q (AlgEquiv.ofRingEquiv (f := eR) hcomm)
  have hδc : ∀ c ∈ constSub A K R0 p e, δ • c = σ • c := by
    intro c hc
    have h1 : Ideal.Quotient.mk Q (δ • c) = Ideal.Quotient.mk Q (σ • c) := by
      rw [hδ]
      exact heR ⟨c, hc⟩
    exact const_eq_of_sub_mem he (Ideal.IsPrime.ne_top ‹_›) ((mem_constSub.1 hc).map δ)
      ((mem_constSub.1 hc).map σ) (Ideal.Quotient.eq.1 h1)
  refine ⟨σ * δ⁻¹, ?_, ?_⟩
  · rw [mem_pi1geo]
    intro y hy
    have h := hδc (mkConst he (σ⁻¹ • y) (hy.map σ⁻¹)) (mkConst_mem he _ _)
    have hv : δ • (σ⁻¹ • y) = y := (congrArg Subtype.val h).trans (smul_inv_smul σ y)
    show (σ * δ⁻¹) • y = y
    rw [mul_smul, inv_smul_eq_iff.2 hv.symm, smul_inv_smul]
  · exact hσ.trans (mul_inv_smul_of_smul_eq hδQ).symm

end Trans

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Bres =====
section

/-!
# S4-CP4a, part e3a: the constant residue map of a boundary prime

* `exists_frob_pow_of_finite`: two embeddings of a finite field `k ⊇ k0` into a field that agree on `k0`
  differ by a power of the `#k0`-Frobenius.
* `bres Q hQ : R0 →+* K_U`: `r ↦` the constant congruent to `r` modulo the boundary prime `Q` (via `resEquiv`),
  with `bres_spec`, `bres_eq`, `bres_isConst`, `bres_ker`, `bres_const`.
* Transport: `bres_smul` (`bres (σ Q) = σ ∘ bres Q`), `bres_geo` (`π₁^geo` does not change it), `bres_frob_pow`
  (`bres (φ^j Q) = Frob_q^j ∘ bres Q` for a Frobenius lift `φ`).
* `bres_conj`: equal residue maps force `π₁^geo`-conjugate primes (`exists_pi1geo_smul`).
* `exists_bres_eq`: every `k0`-compatible `χ : R0 →+* K_U` with nonzero kernel is `bres Q` of a boundary prime
  (lying over, `exists_frob_pow_of_finite`, then `φ^j`).
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section FinFrob

end FinFrob

section Bres

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
  {p e : ℕ} [hp : Fact p.Prime] [CharP K p] (he : 0 < e)
  (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
  (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
    Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)

set_option synthInstance.maxHeartbeats 200000 in
theorem bres_conj (Q Q' : Ideal (proChart A K R0)) (hQ : IsBdryPrime A K R0 Q) (hQ' : IsBdryPrime A K R0 Q')
    (h : bres he hζ hgood Q hQ = bres he hζ hgood Q' hQ') : ∃ g ∈ pi1geo A K (p ^ e), Q' = g • Q := by
  haveI := hQ.1
  haveI := hQ'.1
  haveI := (hgood Q hQ).1
  refine exists_pi1geo_smul he hζ (hgood Q hQ).2 fun r c hc hrc => ?_
  obtain ⟨c', -, hc'r, hc'Q⟩ := bres_spec he hζ hgood Q' hQ' r
  have hcc : c' = c := Subtype.ext (hc'r.trans ((RingHom.congr_fun h r).symm.trans
    (bres_eq he hζ hgood Q hQ hc hrc)))
  rw [← hcc]
  exact hc'Q

end Bres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_CP4a_Bdry =====
section

/-!
# S4-CP4a, part e3b: fixed boundary points of the true Frobenius permutation (generic chart `R0`)

* `trueTau D ψ`, `trueH D ψ`, `trueTau_spec` (`ψ⁻¹ • P s = h_s • P (τ s)`), `trueCompat`: the boundary permutation of
  `ψ` WITH its defining property (`BdryData.frobTau` is a bare choice without it).
* `sres D s := bres (P s)`: injective (`sres_injective`); `sres (τ s) = (sres s)^q` for `ψ = φ⁻¹` (`sres_trueTau`).
* `iterate_trueTau_eq_iff`: `τ^m s = s ↔ sres s` has values in `𝔽_{q^m}`.
* `levelField k0 M m` (`x^{q^m} = x`), `card_levelField`, `finrank_levelField` (`= m`).
* `card_fix_eq`: `#{s | τ^m s = s} = #Hom_{k0}(R0, 𝔽_{q^m})`.
-/

set_option autoImplicit false

open Polynomial

namespace RamanujanPetersson.CP4a

open CurveCoh GalCover Kummer

open scoped Pointwise

noncomputable section

section True

end True

section Level

end Level

section Sres

variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
  {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
  [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
  {p e : ℕ} [Fact p.Prime] [CharP K p] (he : 0 < e)
  (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
  (hgood : ∀ Q : Ideal (proChart A K R0), IsBdryPrime A K R0 Q →
    Finite (R0 ⧸ Q.under R0) ∧ ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)
  {q : ℕ} {S : Type} (D : BdryData A K q R0 S) (hDB : ∀ Q, D.B Q ↔ IsBdryPrime A K R0 Q)

set_option synthInstance.maxHeartbeats 200000 in
theorem sres_injective (hq : q = p ^ e) : Function.Injective (sres he hζ hgood D hDB) := by
  subst hq
  intro s t hst
  obtain ⟨g, hg, hgt⟩ := bres_conj he hζ hgood _ _ ((hDB _).1 (D.mem s)) ((hDB _).1 (D.mem t)) hst
  exact D.disj s t g hg hgt

end Sres

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacFrob_Val2 =====
section

/-!
# S4-JacFrob, part Val2: `[a ≫ π_J⁰] = σ_*[a] + c` on `K`-points over `D(u0) ∩ D(Φ u0)`

Generic:
* `ptOf_comp_xMap`, `symPt_comp_symMap`, `ptSet_comp_symMap`: the support of `y ∘ symMap f` is `(supp y) ∘ f`;
* `thetaK`, `psiJ_kpt`: `psiJ (kpt y) = [Z(y|S_g)] - [Θ]`; `cls_of_kpt`, `cls_mor`, `cls_mor_hom`: classes of `a` and `a ≫ mor φ hφ`.

For `J = J_{F-bar}` over `k-bar`:
* `PhiR_eq_pow`: `Φ b = (σ⁻¹ b)^q` on `Rfin`; `ptP_comp_PhiR`: the place of `χ ∘ Φ` is `σ_*` of the place of `χ`;
* `comp_PhiR_injective`, `Zdiv_image_PhiR`, `Zdiv_ptSet_PhiS`: `Z(y ∘ Φ_S) = σ_* Z(y)`;
* `cTheta = σ_*[Θ] - [Θ] ∈ Pic⁰`; **`jacPicEquiv_piJ0`**: `[a ≫ π_J⁰] = σ_*[a] + cTheta`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson.JacFrob

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory IsDedekindDomain
open RamanujanPetersson.JacComplete RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.RR
open RamanujanPetersson.PicDescent

universe u

section SymPt

variable {k : Type*} [Field k] {B : Type*} [CommRing B] [Algebra k B] {B' : Type*} [CommRing B'] [Algebra k B']
  {g : ℕ}

theorem symPt_comp_symMap (a : Fin g → (B' →ₐ[k] k)) (f : B →ₐ[k] B') :
    (symPt a).comp (symMap (g := g) f) = symPt (fun i => (a i).comp f) := by
  ext x
  show ptOf a (xMap f (x : XPow k B g)) = ptOf (fun i => (a i).comp f) (x : XPow k B g)
  rw [← AlgHom.comp_apply, ptOf_comp_xMap]

open Classical in
theorem ptSet_comp_symMap [IsAlgClosed k] (y : SymRing k B' g →ₐ[k] k) (f : B →ₐ[k] B') :
    ptSet (y.comp (symMap (g := g) f)) = (ptSet y).image (fun χ => χ.comp f) := by
  rw [← symPt_liftTuple y, symPt_comp_symMap, ptSet_symPt, ptSet_symPt, Finset.image_image]
  rfl

end SymPt

section Gen

end Gen

section Spec

end Spec

end RamanujanPetersson.JacFrob


end

-- ===== S4.Def_RP_Cone_ResOrb =====
section

/-!
# S4-PD (4), E4B part 3(iii): boundary primes over one place of a level are geometrically conjugate

Any chart `(A, K, R0)` and a finite level `L ≤ K_U`.
* `smul_inclU_of_fix`, `comap_smul_of_fix`: `Gal(K_U/L)` fixes `B_L`, so conjugate primes have the same trace on `B_L`.
* `exists_fix_smul`: `Gal(K_U/L)` is transitive on the primes of the pro-chart over one prime of `B_L` (profinite).
* `exists_fix_stab`: the stabilizer of `Q` in `Gal(K_U/L)` surjects onto the ring automorphisms of `B ⧸ Q` fixing `B_L`.
* `exists_geo_fix_smul`: if `L ⊇ K(𝔽_{p^k})` and `y ^ (p^k) ≡ y` on `B_L` modulo `Q` (the residue field of `L` at `Q`
  is `𝔽_{p^k}`), two boundary-type primes over the same prime of `B_L` are conjugate under `π₁^geo ∩ Gal(K_U/L)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Residue

open CurveCoh GalCover Kummer CP4a

noncomputable section

section AbsStab

end AbsStab

section AbsStabFix

end AbsStabFix

section Chart

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {R0 : Type} [CommRing R0] [Algebra R0 K]

variable {p e : ℕ} [hp : Fact p.Prime] [CharP K p]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **Geometric transitivity over a level**: if `L ⊇ K(𝔽_{p^k})` and `y ^ (p^k) ≡ y` on `B_L` modulo `Q`, two
boundary-type primes with the same trace on `B_L` are conjugate under `π₁^geo ∩ Gal(K_U/L)`. -/
theorem exists_geo_fix_smul [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K] (he : 0 < e)
    (hζ : ∀ a, 0 < a → ∃ ζ : maxUnram A K, IsPrimitiveRoot ζ ((p ^ e) ^ a - 1))
    {L : IntermediateField K (AlgebraicClosure K)} (hLU : L ≤ maxUnram A K) [FiniteDimensional K L]
    {k : ℕ} (hk : 0 < k) (hC : constLevel K p k ≤ L)
    {Q Q' : Ideal (proChart A K R0)} [Q.IsPrime] [Q'.IsPrime] [Finite (R0 ⧸ Q.under R0)]
    (hcard : ∃ d, Nat.card (R0 ⧸ Q.under R0) = (p ^ e) ^ d)
    (hres : ∀ y : integralClosure R0 L, y ^ (p ^ k) - y ∈ Q.comap (inclU R0 hLU))
    (h : Q.comap (inclU R0 hLU) = Q'.comap (inclU R0 hLU)) :
    ∃ γ ∈ pi1geo A K (p ^ e), γ ∈ (IntermediateField.restrict hLU).fixingSubgroup ∧ Q' = γ • Q := by
  obtain ⟨σ, hσL, hσ⟩ := exists_fix_smul hLU Q Q' h
  let e0 := resEquiv A K R0 p e he hζ Q hcard
  let eR : (proChart A K R0 ⧸ Q) ≃+* (proChart A K R0 ⧸ Q) := e0.symm.trans ((constSmul R0 p e σ).trans e0)
  have heR : ∀ c ∈ constSub A K R0 p e,
      eR (Ideal.Quotient.mk Q c) = Ideal.Quotient.mk Q (σ • c) := by
    intro c hc
    show e0 (constSmul R0 p e σ (e0.symm (e0 ⟨c, hc⟩))) = _
    rw [e0.symm_apply_apply]
    rfl
  have hfixc : ∀ c ∈ constSub A K R0 p e, c ^ (p ^ k) = c → σ • c = c := by
    intro c hc hck
    have h1 : ((c : maxUnram A K) : AlgebraicClosure K) ^ (p ^ k) = ((c : maxUnram A K) : AlgebraicClosure K) := by
      exact_mod_cast hck
    exact Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hσL _
      ((IntermediateField.mem_restrict hLU _).2 (hC (mem_constLevel hk h1))))
  have hcomm : ∀ y : integralClosure R0 L,
      eR (Ideal.Quotient.mk Q (inclU R0 hLU y)) = Ideal.Quotient.mk Q (inclU R0 hLU y) := by
    intro y
    obtain ⟨c, hc, hyc⟩ := exists_const_sub_mem he hζ hcard (inclU R0 hLU y)
    have hq : Ideal.Quotient.mk Q (inclU R0 hLU y) = Ideal.Quotient.mk Q c := Ideal.Quotient.eq.2 hyc
    have hck : c ^ (p ^ k) = c := by
      refine const_eq_of_sub_mem (Q := Q) he (Ideal.IsPrime.ne_top ‹_›) (pow_mem hc _) hc (Ideal.Quotient.eq.1 ?_)
      have h1 : Ideal.Quotient.mk Q (inclU R0 hLU y ^ (p ^ k)) = Ideal.Quotient.mk Q (inclU R0 hLU y) := by
        refine Ideal.Quotient.eq.2 ?_
        have h2 := hres y
        rw [Ideal.mem_comap, map_sub, map_pow] at h2
        exact h2
      rw [map_pow, hq] at h1
      rw [map_pow]
      exact h1
    rw [hq, heR c hc, hfixc c hc hck]
  obtain ⟨δ, hδL, hδQ, hδ⟩ := exists_fix_stab hLU Q eR hcomm
  have hδc : ∀ c ∈ constSub A K R0 p e, δ • c = σ • c := by
    intro c hc
    have h1 : Ideal.Quotient.mk Q (δ • c) = Ideal.Quotient.mk Q (σ • c) := by
      rw [hδ]
      exact heR c hc
    exact const_eq_of_sub_mem (Q := Q) he (Ideal.IsPrime.ne_top ‹_›) ((mem_constSub.1 hc).map δ)
      ((mem_constSub.1 hc).map σ) (Ideal.Quotient.eq.1 h1)
  refine ⟨σ * δ⁻¹, ?_, mul_mem hσL (inv_mem hδL), ?_⟩
  · rw [mem_pi1geo]
    intro y hy
    have h2 := hδc (mkConst he (σ⁻¹ • y) (hy.map σ⁻¹)) (mkConst_mem he _ _)
    have hv : δ • (σ⁻¹ • y) = y := (congrArg Subtype.val h2).trans (smul_inv_smul σ y)
    show (σ * δ⁻¹) • y = y
    rw [mul_smul, inv_smul_eq_iff.2 hv.symm, smul_inv_smul]
  · exact hσ.trans (mul_inv_smul_of_smul_eq hδQ).symm

end Chart

end

end Residue
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_RelAdd =====
section

/-!
# S4-EtCompact, O9c assembly A3: `Φ₀` is additive in `s` and kills `t ≫ π`

Everything is read off the images in the injective hull `I` (`φ_s := (j^* fst)_η̄`, `ι : G_η̄ → (j^* I)_η̄`, the
Galois operators `Top τ` on `(j^* I)_η̄`), then `RelAlg.relPair_eq_of`:

* generic: `stalk_lift`, `stalk_g_injective` (stalks of a short exact sequence);
* `iota`, `iota_injective`, `phi`, `phi_i`, `phi_f`, `Top`, `phi_fib`, `gam` (`ψ⁻¹ 1`), `lift_g`, `pi_phi`,
  **`exists_lift_of`** (a lift of `1` with prescribed image in `(j^* I)_η̄`), `pib_injective`, `pi_fst_apply`,
  `phi_wb`;
* **`relD_add`**: `Φ₀ (s₁ + s₂) = Φ₀ s₁ + Φ₀ s₂`; **`relD_comp_pi`**: `Φ₀ (t ≫ π) = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

universe u

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

section Gen

end Gen

section P1

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

variable (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁))

omit [IsAlgClosed k] in
/-- **A lift of `1` with prescribed image `y` in `(j^* I)_η̄`** (any `y` over `(j^* s)_η̄ γ'`). -/
theorem exists_lift_of (y : stalk Λ ((res j Λ).obj (Injective.under (bdSC j G).X₁)) (genPt A))
    (hy : gs A ((res j Λ).map (cokernel.π (Injective.ι (bdSC j G).X₁))) y = gs A ((res j Λ).map s) (gam Λ j)) :
    ∃ w, gs A ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom) w = oneStalk Λ (genPt A) ∧
      phi j s w = y := by
  have hd : gs A ((res j Λ).map (cokernel.π (Injective.ι (bdSC j G).X₁))) (y - phi j s (lift j s)) = 0 := by
    rw [map_sub, hy, pi_phi, lift_g j s _ (lift_spec j s), sub_self]
  obtain ⟨x, hx⟩ : ∃ x : stalk Λ ((res j Λ).obj (bdSC j G).X₁) (genPt A),
      gs A ((res j Λ).map (Injective.ι (bdSC j G).X₁)) x = y - phi j s (lift j s) :=
    stalk_lift ((injPres_shortExact (bdSC j G).X₁).map_of_exact (res j Λ)) (genPt A) _ hd
  refine ⟨lift j s + gs A ((res j Λ).map (pbSES s).f) x, ?_, ?_⟩
  · have e : (res j Λ).map (pbSES s).f ≫ (res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom = 0 := by
      rw [← Functor.map_comp_assoc, (pbSES s).zero, Functor.map_zero, zero_comp]
    have h0 : gs A ((res j Λ).map (pbSES s).g ≫ (resUnitIsoOf (Λ := Λ) j).hom)
        (gs A ((res j Λ).map (pbSES s).f) x) = 0 :=
      (gs_comp_apply A _ _ x).symm.trans ((congrArg (fun φ => gs A φ x) e).trans (gs_zero_apply A x))
    rw [map_add, lift_spec]
    exact (congrArg (oneStalk Λ (genPt A) + ·) h0).trans (add_zero _)
  · rw [map_add]
    exact (congrArg (phi j s (lift j s) + ·) ((phi_f j s x).trans hx)).trans (by abel)

section Add

end Add

end P1

end RamanujanPetersson.EtCompact.RelDat

end

end


