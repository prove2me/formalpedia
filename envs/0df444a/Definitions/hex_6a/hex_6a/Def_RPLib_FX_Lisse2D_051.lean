-- Prove2me | Definitions.hex_6a.hex_6a.Def_RPLib_FX_Lisse2D_051
-- name    : RPLib_FX_Lisse2D_051
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T10:18:08.824172+00:00
-- url     : https://prove2.me/theorems/6a6a21c2-d8fd-5e92-bd02-5d672fbf142d
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 051
-- statement:
--   File 051 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
--   * `S4.Def_RP_CP4a_Trans`: S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues
--   * `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
--   * `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
--   * `S4.Def_RP_IntersectC_Deg`: S4-IntersectC, file Deg: the rank of a dominant endomorphism is its degree (L35, O4)
--   * `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
--   * `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
--   * `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
--   * `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
--   * `S4.Def_RP_EtLin_RelB`: S4-EtLin, RelB: `cls (r • s) = r • cls s`
--   * `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
--   * `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
--   * `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_a0.hex_28.Def_RPLib_FX_Lisse2D_040
import Definitions.hex_17.hex_73.Def_RPLib_FX_Lisse2D_041
import Definitions.hex_3c.hex_c9.Def_RPLib_FX_Lisse2D_042
import Definitions.hex_1c.hex_89.Def_RPLib_FX_Lisse2D_043
import Definitions.hex_46.hex_d5.Def_RPLib_FX_Lisse2D_044

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 051

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_Kummer_Lev`: S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`
* `S4.Def_RP_CP4a_Trans`: S4-CP4a, part e2: `π₁^geo` is transitive on boundary primes with the same residues
* `S4.Def_RP_JacRRFam_B`: Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)
* `S4.Def_RP_JacLaw_Inst`: S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`
* `S4.Def_RP_IntersectC_Deg`: S4-IntersectC, file Deg: the rank of a dominant endomorphism is its degree (L35, O4)
* `S4.Def_RP_IntersectC_Proj`: S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)
* `S4.Def_RP_ThetaSquare_PlusJ`: Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula
* `S4.Def_RP_JacAlg_Multiset`: Core B algebra, part 3: the multiset lemma with RH (A6, L7)
* `S4.Def_RP_EtCompact_RelCls`: S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation
* `S4.Def_RP_EtLin_RelB`: S4-EtLin, RelB: `cls (r • s) = r • cls s`
* `S4.Def_RP_CurveCoh_ShapiroCone`: S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)
* `S4.Def_RP_Lefschetz_ShapData`: S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover
* `S4.Def_RP_Lefschetz_ShapFrob`: S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius
-/

set_option autoImplicit false

-- ===== S4.Def_RP_Kummer_Lev =====
section

/-!
# S4-Kummer, part K5b: Kummer roots at a constant level `F_m = F ⊗ 𝔽_{q^m}`

`A = Rfin(F)`, `K = F`, `F_m = Fc Fq F K̄ m ⊆ K̄ = AlgebraicClosure F`.

* `valuation_comap`: valuations are transported along a ring isomorphism of Dedekind domains that commutes with the maps to
  a common fraction field.
* `isIntegral_iff_mem_Rfin` (constant field extension `F'/F`): `x ∈ F'` is integral over `Rfin(F)` iff `x ∈ Rfin(F')`.
* `Fc_eq_constLevel`: `F_m = constLevel F p (e m)` when `#Fq = p ^ e`; `Fc_mem_unramSet`.
* `perfect_Rfin`: residue fields of `Rfin(F)` at maximal ideals are perfect (finite).
* `forall_dvd_ord_iff`: for `a ∈ F_m^×` and `N` invertible: `N ∣ ord_v a` at every finite place `v` of `F_m` iff every
  `N`-th root of `a` lies in `K_U = maxUnram (Rfin F) F`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain
open scoped Polynomial

namespace RamanujanPetersson
namespace Kummer

noncomputable section

section Transport

end Transport

section Generic

open PicDescent Places

end Generic

section GenericLev

variable {K : Type} [Field K] (A : Type) [CommRing A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]

/-- Generic Kummer criterion at a finite level `M ∈ unramSet`, for any Dedekind model `B` of the integral closure of `A`
in `M` (given by its image in `M`). -/
theorem forall_dvd_iff_of_range {M : IntermediateField K (AlgebraicClosure K)} (hM : M ∈ unramSet A K)
    (hperf : ∀ (p : Ideal A) [p.IsMaximal], PerfectField p.ResidueField) {N : ℕ} [NeZero N] (hN : IsUnit (N : A))
    {a : M} (ha : a ≠ 0) {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra B M] [IsFractionRing B M]
    (hB : ∀ x : M, IsIntegral A x ↔ x ∈ (algebraMap B M).range) (hBinj : Function.Injective (algebraMap B M)) :
    (∀ v : HeightOneSpectrum B, (N : ℤ) ∣ WithZero.log (v.valuation M a)) ↔
      ∀ γ : AlgebraicClosure K, γ ^ N = (a : AlgebraicClosure K) → γ ∈ maxUnram A K := by
  haveI : FiniteDimensional K M := hM.1
  haveI : IsGalois K M := hM.2.1
  haveI : IsFractionRing (integralClosure A M) M := integralClosure.isFractionRing_of_finite_extension (A := A) K M
  haveI : IsDedekindDomain (integralClosure A M) := integralClosure.isDedekindDomain (A := A) (K := K) (L := M)
  have hrange : (integralClosure A M).toSubring = (algebraMap B M).range :=
    Subring.ext fun x => hB x
  let e1 : integralClosure A M ≃+* (algebraMap B M).range := RingEquiv.subringCongr hrange
  let e2 : B ≃+* (algebraMap B M).range := RingEquiv.ofBijective (algebraMap B M).rangeRestrict
    ⟨fun x y hxy => hBinj (congrArg Subtype.val hxy), RingHom.rangeRestrict_surjective _⟩
  let eR : integralClosure A M ≃+* B := e1.trans e2.symm
  have heR : ∀ x, algebraMap B M (eR x) = algebraMap (integralClosure A M) M x := fun x =>
    congrArg Subtype.val (e2.apply_symm_apply (e1 x))
  have heR' : ∀ b, algebraMap (integralClosure A M) M (eR.symm b) = algebraMap B M b := fun b => by
    rw [← heR, RingEquiv.apply_symm_apply]
  constructor
  · intro hv γ hγ
    refine root_mem_maxUnram_of_dvd A hM hN ha (fun v => ?_) hγ
    have h1 := hv (HeightOneSpectrum.comap (eR.symm : B →+* integralClosure A M) eR.symm.surjective v)
    rwa [valuation_comap eR.symm heR' v] at h1
  · intro hroot v
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (a : AlgebraicClosure K) (NeZero.pos N)
    have h1 := dvd_log_valuation_of_mem_maxUnram A hM hperf (hroot γ hγ) hγ
      (HeightOneSpectrum.comap (eR : integralClosure A M →+* B) eR.surjective v)
    rwa [valuation_comap eR heR v] at h1

end GenericLev

section Lev

open PicDescent Places

end Lev

end

end Kummer
end RamanujanPetersson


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

theorem exists_smul_of_under_eq' [IsDomain R0] [IsIntegrallyClosed R0] [IsFractionRing R0 K]
    (P Q : Ideal (proChart A K R0)) [P.IsPrime] [Q.IsPrime] (h : P.under R0 = Q.under R0) :
    ∃ g : Pi1 A K, Q = g • P := by
  letI : TopologicalSpace (proChart A K R0) := ⊥
  haveI : DiscreteTopology (proChart A K R0) := ⟨rfl⟩
  haveI : ContinuousSMul (Pi1 A K) (proChart A K R0) := by
    refine (continuousSMul_iff_stabilizer_isOpen).2 fun x => ?_
    refine Subgroup.isOpen_mono (H₁ := fixElt A K (x : maxUnram A K)) (fun σ hσ => ?_) (fixElt_isOpen A K _)
    exact Subtype.ext hσ
  haveI := isInvariant_proChart (A := A) (K := K) (R0 := R0)
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite P Q h

end Trans

end

end RamanujanPetersson.CP4a


end

-- ===== S4.Def_RP_JacRRFam_B =====
section

/-!
# Riemann-Roch over an arbitrary constant field (S4-JacRRFam, part B)

Port of the second half of `RR_B` (S3-RR) from a finite `Fq` to an arbitrary field `K`, using the
`ℕ∞`-valued codimension `cd` and `Data.AxiomsK` of part A.  The definitions (`gamma`, `iota`,
`genus`, `Omega`, `wsmul`, `IsCanonical`) and the `General` lemmas of `RR_B` are reused unchanged.
Main results: `cd_adelesK` (`dim A/(A(D)+F) = iota D`), `finrank_OmegaK`, `exists_eq_wsmulK`,
`exists_isCanonicalK`, `riemannRochK` (`ℓ D - ℓ (W - D) = deg D + ℓ 0 - g`), `degD_canonicalK`,
`ell_eq_of_large_degDK` (`ℓ D = deg D + ℓ 0 - g` once `deg D > 2g - 2ℓ 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open WithZero

namespace RamanujanPetersson.RR

namespace Data

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] {d : Data K F ι}

/-! ### Dimension of `Ω(D)` -/

/-! ### One-dimensionality over `F` -/

/-- There is a nonzero Weil differential. -/
theorem exists_weilDiff_ne_zeroK (hd : d.AxiomsK) :
    ∃ (ω : Module.Dual K d.adeles) (A : ι →₀ ℤ), ω ∈ d.Omega A ∧ ω ≠ 0 := by
  obtain ⟨P⟩ := hd.nonempty
  have hP := hd.deg_pos P
  set n : ℕ := (-d.gamma).toNat + 1 with hn
  set B : ι →₀ ℤ := n • Finsupp.single P 1 with hB
  have hdegB : d.degD B = n * d.deg P := by rw [hB, degD_nsmul, degD_single, one_mul]
  have hnP : (n : ℤ) ≤ n * d.deg P := by
    have : (1 : ℤ) ≤ d.deg P := by exact_mod_cast hP
    nlinarith
  have hneg : d.degD (-B) < 0 := by rw [degD_neg, hdegB]; omega
  have hiota : (Module.finrank K (d.Omega (-B)) : ℤ) = n * d.deg P + d.gamma := by
    rw [finrank_OmegaK hd, iota_eqK hd, ell_eq_zero_of_degD_negK hd hneg, degD_neg, hdegB]; ring
  have hne : d.Omega (-B) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hiota
    omega
  obtain ⟨ω, hω, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨ω, -B, hω, hω0⟩

/-! ### The divisor of a Weil differential -/

theorem exists_isCanonicalK (hd : d.AxiomsK) : ∃ W : ι →₀ ℤ, d.IsCanonical W := by
  obtain ⟨ω, A, hA, hω⟩ := exists_weilDiff_ne_zeroK hd
  obtain ⟨W, hW⟩ := exists_divisorK hd hω hA
  exact ⟨W, ω, hω, hW⟩

/-! ### The Riemann-Roch theorem -/

end Data

end RamanujanPetersson.RR


end

-- ===== S4.Def_RP_JacLaw_Inst =====
section

/-!
# S4-JacLaw, file O10e (part A): the law of a `LawData` on `S_g ⊗ S_g`, pulled back to `D(numA _)`

* `nestK v : T[1/w][1/v] → T[1/(w·num v)]` (`numA v`), `nestK_base`; `nestC f`, `tgtW f` read `v` off the type of `f`.
* `TT K S := S ⊗[K] S` with `iLg`, `iRg`: every `S`-instance through `CommRing S` (the path of `PreChunk K S`;
  a tensor product elaborated directly at `S_g` takes Subalgebra instances and its defeq checks time out).
* `LawData`: `mOutL rOutL lOutL`, `mU rU lU`, `ωm μm ωr ρr ωl lal`, bases `mB rB lB`.
  Base lemmas are in `Def_RP_JacLaw_InstBase`, the point relations in `Def_RP_JacLaw_InstL`.
-/

set_option autoImplicit false

open Polynomial Module

namespace RamanujanPetersson.JacLaw

open RamanujanPetersson.JacSym RamanujanPetersson.RR
open CategoryTheory AlgebraicGeometry RamanujanPetersson.JacChunk
open Algebra.TensorProduct (includeLeft includeRight)
open scoped TensorProduct

universe u

section Nest

end Nest

section NestC

variable {K : Type u} [Field K] [IsAlgClosed K] {T : Type u} [CommRing T] [Algebra K T] [Algebra.FiniteType K T]
  {w : T} {A : Type u} [CommRing A] [Algebra K A]

/-- `nestK v ∘ f`, with `v` read off the type of `f` (no re-elaboration of the target). -/
noncomputable abbrev nestC {v : Localization.Away w} (f : A →ₐ[K] Localization.Away v) :
    A →ₐ[K] Localization.Away (numA v) := (nestK v).comp f

end NestC

section TT

end TT

section Inst

namespace LawData

end LawData

end Inst

end RamanujanPetersson.JacLaw


end

-- ===== S4.Def_RP_IntersectC_Deg =====
section

/-!
# S4-IntersectC, file Deg: the rank of a dominant endomorphism is its degree (L35, O4)

* `finrank_eq_of_square`: along a commutative square of fraction fields, the degree of the
  fraction field extension equals the rank of the ring extension.
* `finrank_eq_degree`: for a dominant endomorphism `φ` of a group variety, `φ` (finite and flat)
  has rank `degree φ` at every point.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.IntersectB

section Variety

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsProper A.hom] [IsIntegral A.left]

/-- (O4) A dominant endomorphism of a group variety has rank `degree φ` at every point. -/
theorem finrank_eq_degree (φ : A ⟶ A) [IsMonHom φ] [IsDominant φ.left] (x : A.left) :
    φ.left.finrank x = degree φ.left := by
  obtain ⟨hdeg, hfin, -⟩ := isogDeg_L24 A φ
  have hflat := flat_left A φ
  obtain ⟨V, hV, hηV, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp A.left.isBasis_affineOpens
    (show genericPoint A.left ∈ (⊤ : A.left.Opens) from trivial)
  have hV' : IsAffineOpen V := hV
  have hW : IsAffineOpen (φ.left ⁻¹ᵁ V) := hV'.preimage φ.left
  have hηW : genericPoint A.left ∈ φ.left ⁻¹ᵁ V := by
    show φ.left (genericPoint A.left) ∈ V
    rw [map_genericPoint]
    exact hηV
  haveI : Nonempty V := ⟨⟨_, hηV⟩⟩
  haveI : Nonempty (φ.left ⁻¹ᵁ V) := ⟨⟨_, hηW⟩⟩
  have H : hW.fromSpec ≫ φ.left = Spec.map (φ.left.app V) ≫ hV'.fromSpec := by
    rw [Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec φ.left hV' hW le_rfl]
  have hsq : IsPullback (Spec.map (φ.left.app V)) hW.fromSpec hV'.fromSpec φ.left :=
    IsOpenImmersion.isPullback _ _ _ _ H (by rw [hV'.opensRange_fromSpec, hW.opensRange_fromSpec])
  have hf1 : IsFinite (Spec.map (φ.left.app V)) :=
    MorphismProperty.of_isPullback (P := @IsFinite) hsq.flip hfin
  have hf2 : Flat (Spec.map (φ.left.app V)) :=
    MorphismProperty.of_isPullback (P := @Flat) hsq.flip hflat
  have hrf : (φ.left.app V).hom.Finite := (IsFinite.SpecMap_iff _).mp hf1
  have hrfl : (φ.left.app V).hom.Flat := Flat.SpecMap_iff.mp hf2
  let p : PrimeSpectrum Γ(A.left, V) := ⟨⊥, Ideal.isPrime_bot⟩
  have h1 : φ.left.finrank x = (φ.left.app V).hom.finrank p := by
    rw [finrank_const A φ.left x (hV'.fromSpec p),
      ← Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq.flip p,
      Scheme.Hom.finrank_SpecMap_eq_finrank hrf hrfl]
  rw [h1, ringHom_finrank_eq _ hrf hrfl p, hdeg]
  have hc := congrArg CommRingCat.Hom.hom (germ_ffMap_of_mem φ.left V hηV hηW)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at hc
  exact (finrank_eq_of_square (φ.left.app V).hom (A.left.germToFunctionField V).hom
    (A.left.germToFunctionField (φ.left ⁻¹ᵁ V)).hom (ffMap φ.left).hom hc
    (functionField_isFractionRing_of_isAffineOpen A.left V hV')
    (functionField_isFractionRing_of_isAffineOpen A.left _ hW)).symm

end Variety

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_IntersectC_Proj =====
section

/-!
# S4-IntersectC, file Proj: pulling divisors back along a dominant endomorphism (L35, O5)

* `Zid_comap`: translating the pullbacks `φ^* D_i` by `a_i` is pulling back the translates of
  `D_i` by `a_i φ`.
* `Pmap`: the endomorphism `φ × ⋯ × φ` of `A^n`; `Pmap_proj`, `ptOf_Pmap`.
* `exists_lift`: a dominant endomorphism is surjective on `k`-points.
* `inum_comap_dom`: `((φ^* D_1) ⋯ (φ^* D_g)) = deg φ · (D_1 ⋯ D_g)` for dominant `φ`.
-/

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory MonObj CartesianMonoidalCategory

namespace RamanujanPetersson.IntersectC

open RamanujanPetersson.IsogDegA RamanujanPetersson.IntersectA RamanujanPetersson.IntersectB

section Pmap

end Pmap

section Variety

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

variable [IsAlgClosed k] [IsProper A.hom] [IsIntegral A.left]

/-- **L35** (dominant case): `((φ^* D_1) ⋯ (φ^* D_g)) = deg φ · (D_1 ⋯ D_g)`. -/
theorem inum_comap_dom (g : ℕ) (hdim : ∀ x : A.left, Order.height x ≤ g)
    (D : Fin g → A.left.IdealSheafData) (hD : ∀ i, (D i).support ≠ ⊤) (φ : A ⟶ A) [IsMonHom φ]
    [IsDominant φ.left] (hD' : ∀ i, ((D i).comap φ.left).support ≠ ⊤) :
    inum A g hdim (fun i => (D i).comap φ.left) hD' = degree φ.left * inum A g hdim D hD := by
  obtain ⟨U, hU, hne, hUs⟩ := inum_spec A g hdim D hD
  have := flat_left A φ
  have := isFinite_left A φ
  refine (inum_unique A g hdim _ hD' _ ((Pmap A φ g).left ⁻¹' U)
    (hU.preimage (Pmap A φ g).left.continuous) ?_ ?_).symm
  · have := isProper_Pw A g
    obtain ⟨c', hc'⟩ := exists_pt_mem (Pw A g) U hU.isLocallyClosed hne
    choose b hb using fun i => exists_lift A φ (c' ≫ proj A g i)
    refine ⟨pt (Pw A g) (ptOf A g b), ?_⟩
    show (Pmap A φ g).left (pt (Pw A g) (ptOf A g b)) ∈ U
    rw [← pt_comp, ptOf_Pmap, funext hb, ptOf_comp_proj]
    exact hc'
  · intro c hc
    have hc' : pt (Pw A g) (c ≫ Pmap A φ g) ∈ U := by rw [pt_comp]; exact hc
    obtain ⟨hfin, hlen⟩ := hUs _ hc'
    have hZ : Zid A (fun i => (D i).comap φ.left) (fun i => c ≫ proj A g i) =
        (Zid A D (fun i => (c ≫ Pmap A φ g) ≫ proj A g i)).comap φ.left := by
      rw [Zid_comap]
      congr 2
      funext i
      rw [Category.assoc, Category.assoc, Pmap_proj]
    obtain ⟨V, hV⟩ := exists_affine_mem A hfin.toFinset
    rw [hZ, len_comap_flat A _ V (fun x hx => hV x (hfin.mem_toFinset.2 hx)) hfin φ.left
      (Over.w φ) _ (finrank_eq_degree A φ), hlen]

end Variety

end RamanujanPetersson.IntersectC


end

-- ===== S4.Def_RP_ThetaSquare_PlusJ =====
section

/-!
# Unit S4-ThetaSquare, file PlusJ: the plus-curve `Spec R2 → X0` and its class formula

For `g` points `a_i` of `Rfin` and a slot `i0`, `plusR = plusMap inclR a i0 : Sym^g Rfin → R1`; with `h = plusR(u0)`
and `R2 = R1[1/h]` it induces **`lawMapPlus : LawRing → R2`**, whose `K`-points have class
`[P] + [E] - [Θ]` (`psiJ_lawMapPlus`), `P` the point of `Rfin` under `x`, `E = Σ_{i ≠ i0} a_i` (`plusE`).
Also: the center of a `K`-point `y` of `R1` restricted to `B_{c0}` is the finite place of `y|Rfin` (`isCenter_R1`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial AlgebraicGeometry

namespace RamanujanPetersson.ThetaSquare

open RamanujanPetersson.Places (Rfin Rinf)
open RamanujanPetersson.JacLaw RamanujanPetersson.JacSym RamanujanPetersson.JacComplete RamanujanPetersson.RR

universe u

section PlusJ

variable {K : Type u} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type u} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (c0 : K)

variable [IsAlgClosed K]

theorem inclR_xcR_ne (y : R1 F c0 →ₐ[K] K) : y (inclR c0 (xcR F c0)) ≠ 0 := by
  intro h
  have e := congrArg y (uc_mul_xcR c0)
  rw [map_mul, h, mul_zero, map_one] at e
  exact zero_ne_one e

end PlusJ

end RamanujanPetersson.ThetaSquare


end

-- ===== S4.Def_RP_JacAlg_Multiset =====
section

/-!
# Core B algebra, part 3: the multiset lemma with RH (A6, L7)

If `∏_{a ∈ A} (1 - a^m) = ∏_{b ∈ B} (1 - b^m)` for every `m ≥ 1`, the `a` are nonzero and every `b`
has `‖b‖ = r > 1`, then `A = B` (`multiset_eq_of_prod_one_sub_pow`; RH enters as `‖b‖ = r`).

Method (group rings, no analysis): put `onePoly Y = ∏_{y ∈ Y} (1 - [y])` in `ℤ[H]`.
1. `onePoly_eq_of_prod_eq`: the identity for all `m ≥ 1` gives `onePoly A = onePoly B` in `ℤ[ℂˣ]`
   (S3-ExpSum's exponential-polynomial uniqueness).
2. Push to `ℤ[Multiplicative ℝ]` along `z ↦ log ‖z‖` (a domain): `eq_replicate_of_onePoly_eq` shows
   `∏ (1 - [y]) = (1 - [c])^n` with `c > 0` forces `Y = {c, ..., c}` (lowest-term arguments
   `onePoly_coeff_inf`, `onePoly_coeff_of_lt`, then cancel one factor and induct).
3. So `‖a‖ = r` for all `a`, and the coefficients at `‖t‖ = r` are `-count t A = -count t B`.
Without RH this fails: `{2, 3, 5, 1/30}` and `{1/2, 1/3, 1/5, 30}`.
-/

set_option autoImplicit false

namespace RamanujanPetersson.JacAlg

open MonoidAlgebra

section Graded

end Graded

/-! ### Step 2: in `ℤ[Multiplicative ℝ]`, `∏ (1 - [y]) = (1 - [c])^n` forces `Y = {c, ..., c}` -/

section Real

end Real

/-! ### Steps 1 and 3: from `ℂ` to the group rings and back -/

section Complex

/-- **A6 (L7), the multiset lemma with RH.** If `∏_{a ∈ A} (1 - a^m) = ∏_{b ∈ B} (1 - b^m)` for all
`m ≥ 1`, `0 ∉ A` and `‖b‖ = r > 1` for every `b ∈ B`, then `A = B`. -/
theorem multiset_eq_of_prod_one_sub_pow (A B : Multiset ℂ) {r : ℝ} (hr : 1 < r)
    (hA : (0 : ℂ) ∉ A) (hB : ∀ b ∈ B, ‖b‖ = r)
    (h : ∀ m : ℕ, 1 ≤ m → (A.map fun a => 1 - a ^ m).prod = (B.map fun b => 1 - b ^ m).prod) :
    A = B := by
  classical
  let u : ℂ → ℂˣ := fun z => if hz : z = 0 then 1 else Units.mk0 z hz
  have hu : ∀ S : Multiset ℂ, (0 : ℂ) ∉ S → (S.map u).map (fun w : ℂˣ => (w : ℂ)) = S := by
    intro S hS
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id S]
    apply Multiset.map_congr rfl
    intro z hz
    have hz0 : z ≠ 0 := fun h0 => hS (h0 ▸ hz)
    simp [u, hz0]
  have hB0 : (0 : ℂ) ∉ B := by
    intro h0
    have e := hB 0 h0
    rw [norm_zero] at e
    linarith
  have hprod : ∀ S : Multiset ℂ, (0 : ℂ) ∉ S → ∀ m : ℕ,
      ((S.map u).map fun a : ℂˣ => 1 - (a : ℂ) ^ m).prod = (S.map fun a => 1 - a ^ m).prod := by
    intro S hS m
    rw [Multiset.map_map]
    conv_rhs => rw [← hu S hS, Multiset.map_map, Multiset.map_map]
    rfl
  have key := units_multiset_eq (A.map u) (B.map u) hr
    (fun b hb => by
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hb
      have hz0 : z ≠ 0 := fun h0 => hB0 (h0 ▸ hz)
      simp [u, hz0, hB z hz])
    (fun m hm => by rw [hprod A hA, hprod B hB0]; exact h m hm)
  rw [← hu A hA, ← hu B hB0, key]

end Complex

end RamanujanPetersson.JacAlg


end

-- ===== S4.Def_RP_EtCompact_RelCls =====
section

/-!
# S4-EtCompact, O9c assembly A4a: classes of the pull-backs of the injective presentation

With `X₁ := (bdSC j G).X₁` (`= j_! j^* j_* G`) and the injective presentation `0 → X₁ → I → I/X₁ → 0`:

* `cls s := [pbSES s] ∈ H¹(X₁)` for `s : Λ_{P¹} ⟶ I/X₁`; `cls_eq` (`= (mk₀ s) ∘ [injPres]`), `cls_add`;
* `exists_of_cls_eq`: equal classes differ by `t ≫ π`; `relD_congr`: then `Φ₀` agrees;
(`Phi` itself is in `Def_RP_EtCompact_RelPhi`.)
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
theorem cls_add (s₁ s₂ : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁)) :
    cls j (s₁ + s₂) = cls j s₁ + cls j s₂ := by
  rw [cls_eq, cls_eq, cls_eq, Ext.mk₀_add, Ext.add_comp]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_EtLin_RelB =====
section

/-!
# S4-EtLin, RelB: `cls (r • s) = r • cls s`
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtCompact.RelDat

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  RamanujanPetersson.EtCompact.GenTr RamanujanPetersson.EtCompact.GalTr RamanujanPetersson.EtCompact.SpPr
  RamanujanPetersson.EtCompact.BdSeq

variable {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {A : Type} [CommRing A] [IsDomain A]
  (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] {G : EtSh Λ (Spec (CommRingCat.of A))}

omit [IsAlgClosed k] [IsDomain A] in
/-- `cls` commutes with scalars. -/
theorem cls_smul (r : Λ) (s : unitSh Λ (P1 k) ⟶ cokernel (Injective.ι (bdSC j G).X₁)) :
    cls j (r • s) = r • cls j s := by
  rw [cls_eq, cls_eq, Ext.mk₀_smul, Ext.smul_comp]

end RamanujanPetersson.EtCompact.RelDat

end

end

-- ===== S4.Def_RP_CurveCoh_ShapiroCone =====
section

/-!
# S4-CurveCoh, part 5: Shapiro's lemma for the cone `H¹_c` (K0c with compact support)

Setting of part 4 (`Def_RP_CurveCoh_Shapiro`): a finite etale cover `f : U → V` with `H = π₁(U) ≤ G = π₁(V)`,
`Γ = π₁^geo(V)`, `Γ ∩ H = π₁^geo(U)` (`geoU Γ H`), `f_* M = pushRep H σ` (coinduction).

Boundary data. `I s` (`s : S`) is the inertia at the boundary point `s` of `V`. The boundary points of `U` over `s`
are the double cosets `(Γ ∩ H) \ Γ / (I s ∩ Γ)`; we index them by `t : T` with `π t = s` and a representative
`x_t = xT t ∈ Γ`, and `J t ≤ H` is the inertia at `t`. The three hypotheses say exactly this:
* `InertiaLift`: on `Γ ∩ H`, `J t = x_t I_{π t} x_t⁻¹`;
* `DCover`: every `y ∈ Γ` is `h * x_t * g` with `h ∈ Γ ∩ H`, `π t = s`, `g ∈ I s ∩ Γ`;
* `DDisj`: the double cosets of distinct `x_t` over the same `s` are disjoint.

Results (any commutative ring `k`):
* `shapiroH1c : H¹_c(Γ, {I_s}; f_* M) →ₗ H¹_c(Γ ∩ H, {J_t}; M)`, `(c, b) ↦ (c|_{Γ∩H}(·)(1), (b_{π t}(x_t) - c(x_t)(1))_t)`;
* `shapiroH1c_injective` (`hcov`, `DCover`), `shapiroH1c_surjective` (+ `DDisj`, `H` open, coset representatives),
  `shapiroH1cEquiv`;
* `h1cToH1_shapiroH1c`: compatible with the forgetful map `H¹_c → H¹` and degree-1 Shapiro (part 4).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

open Representation

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) (σ : Representation k H M)
  {S T : Type} (I : S → Subgroup G) (J : T → Subgroup H) (π : T → S) (xT : T → Γ)

/-! ## Identities for cocycles with values in `f_* M` -/

/-! ## The map -/

/-! ## Injectivity -/

/-! ## Surjectivity -/

/-- **Shapiro for `H¹_c`** (`U` geometrically connected, `H` open of finite index, boundary data as above):
`H¹_c(Γ, {I_s}; f_* M) ≃ H¹_c(Γ ∩ H, {J_t}; M)`. -/
def shapiroH1cEquiv [IsTopologicalGroup G] (hJ : InertiaLift Γ H I J π xT) (hT : DCover Γ H I π xT)
    (hD : DDisj Γ H I π xT) (R : CosetReps Γ H) (hcov : ∀ x : G, ∃ h : H, ∃ γ : Γ, x = (h : G) * γ)
    (hHo : IsOpen (H : Set G)) : H1c (pushRep H σ) Γ I ≃ₗ[k] H1c σ (geoU Γ H) J :=
  LinearEquiv.ofBijective _ ⟨shapiroH1c_injective Γ H σ I J π xT hJ hcov hT,
    shapiroH1c_surjective Γ H σ I J π xT hJ hT hD R hcov hHo⟩

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ShapData =====
section

/-!
# S4-Lefschetz L4g part 3: Shapiro boundary data for a finite subcover

Generic part (`ShapGen`): two pro-charts with boundary data `D` (of `V`) and `D'` (of `U`), an isomorphism
`f : proChart(V) ≃+* proChart(U)` equivariant along an injective `r : π₁(U) →* π₁(V)` with `r⁻¹(Γ) = Γ_U`, and
"stabiliser in `Γ` ⇒ inertia" on `V`. Then `gπ`, `gxT` (from `D.cover`), `gJ` satisfy the three Shapiro
hypotheses `InertiaLift`, `DCover`, `DDisj` of `CurveCoh_ShapiroCone` for `H = range r`.

Concrete part (`ShapE`): `V = K`, `U = E ⊆ K_U` over `k' = Kc 𝔽_q E`, `f = chartE.symm`, `r = thetaE`:
`thetaE_mem_pi1geo_iff`, `thetaE_injective`, `stab_mem_inertia_K`, the objects `bdPiE`, `bdxE`, `bdJE` and
`shap_inertiaLift`, `shap_dCover`, `shap_dDisj`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial
open scoped Pointwise

namespace RamanujanPetersson
namespace Lefschetz

open Places GalCover CurveCoh CP4a

noncomputable section

section ShapGen

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]
variable {A' K' R0' : Type} [CommRing A'] [Field K'] [Algebra A' K'] [CommRing R0'] [Algebra R0' K']
  [Algebra R0' (maxUnram A' K')] [IsScalarTower R0' K' (maxUnram A' K')]

theorem comap_comap_symm (f : proChart A K R0 ≃+* proChart A' K' R0') (Q : Ideal (proChart A K R0)) :
    (Q.comap f.symm).comap f = Q := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_comap, RingEquiv.symm_apply_apply]

end ShapGen

section ShapE

end ShapE

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_ShapFrob =====
section

/-!
# S4-Lefschetz, L4h part 2: Shapiro for `H¹_c` commutes with Frobenius; ambient transport of Frobenius

Setting of `Def_RP_CurveCoh_ShapiroCone`: `H = π₁(U) ≤ G = π₁(V)`, `Γ = π₁^geo(V)` normal, boundary data
`I`, `J`, `π`, `xT`. A Frobenius lift `ψ ∈ H` acts on the cone complex of `V` (with boundary data `τ`, `h`) and on the
cone complex of `U` (with `τ'`, `h'`).

* `FrobMatch`: the two sets of boundary data match: `π (τ' t) = τ (π t)` and
  `(h'_t x_{τ' t})⁻¹ (ψ⁻¹ x_t ψ h_{π t}) ∈ I (τ (π t))`;
* `resEvc_twistc` (cocycle level, exact equality) and `shapiroH1c_frob`:
  `shapiroH1c ∘ frobH1c(f_* M; ψ, τ, h) = frobH1c(M; ψ, τ', h') ∘ shapiroH1c`;
* `trace_pow_eq_of_comm`, `trace_frob_shapiro`: equal traces of all powers through `shapiroH1cEquiv`;
* `conjΓ_tr`, `h1cTr_frob`: the ambient transport `h1cTr` (along `e : Δ₁ ≃ₜ* Δ₂` restricting `E : G₁ ≃* G₂`)
  commutes with the Frobenius on `H¹_c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

noncomputable section

open CurveCoh Representation

/-! ## Traces through a linear equivalence -/

/-! ## Shapiro and Frobenius -/

section Shap

variable {k : Type} [CommRing k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type} [AddCommGroup M] [Module k M] (Γ H : Subgroup G) [Γ.Normal] (σ : Representation k H M)
  {S T : Type} (I : S → Subgroup G) (J : T → Subgroup H) (π : T → S) (xT : T → Γ)

/-- Traces of all powers of the Frobenius agree through `shapiroH1cEquiv`. -/
theorem trace_frob_shapiro (hJ : InertiaLift Γ H I J π xT) (hT : DCover Γ H I π xT) (hD : DDisj Γ H I π xT)
    (R : CosetReps Γ H) (hcov : ∀ x : G, ∃ h : H, ∃ γ : Γ, x = (h : G) * γ) (hHo : IsOpen (H : Set G))
    (ψ : H) (τ : S → S) (h : S → Γ) (hI : BdryCompat Γ I (ψ : G) τ h) (τ' : T → T) (h' : T → geoU Γ H)
    (hI' : BdryCompat (geoU Γ H) J ψ τ' h') (hM : FrobMatch Γ H I π xT ψ τ h τ' h') (m : ℕ) :
    LinearMap.trace k _ (frobH1c (pushRep H σ) Γ I (ψ : G) τ h hI ^ m) =
      LinearMap.trace k _ (frobH1c σ (geoU Γ H) J ψ τ' h' hI' ^ m) :=
  trace_pow_eq_of_comm (shapiroH1cEquiv Γ H σ I J π xT hJ hT hD R hcov hHo) _ _
    (fun x => shapiroH1c_frob Γ H σ I J π xT hJ ψ τ h hI τ' h' hI' hM x) m

end Shap

/-! ## Ambient transport commutes with Frobenius -/

section Amb

open CupDuality

end Amb

end

end Lefschetz
end RamanujanPetersson


end


