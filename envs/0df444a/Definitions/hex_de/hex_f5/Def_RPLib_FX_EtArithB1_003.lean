-- Prove2me | Definitions.hex_de.hex_f5.Def_RPLib_FX_EtArithB1_003
-- name    : RPLib_FX_EtArithB1_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:49:30.82488+00:00
-- url     : https://prove2.me/theorems/def5d3a4-10ad-5545-9446-fa48ad19d1ee
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 003
-- statement:
--   File 003 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
--   * `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
--   * `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
--   * `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
--   * `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
--   * `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--   * `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
--   * `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
--   * `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
--   * `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
--   * `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
--   * `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
--   * `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
--   * `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
--   * `S4.Def_RP_EtArith_B1_CurvE`: S4-EtArith-B1 (8) Curve, step C5: agreement with the Frobenius elements at places (`A¹`)
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_d7.hex_74.Def_RPLib_FX_EtArithB1_001
import Definitions.hex_fb.hex_1d.Def_RPLib_FX_EtArithB1_002

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 003

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S4.Def_RP_EtCompact_SpecLift`: S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure
* `S4.Def_RP_EtCompact_GenSp`: (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points
* `S4.Def_RP_EtCompact_SpGerm`: S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance
* `S4.Def_RP_EtCompact_SpInv`: S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`
* `S4.Def_RP_Lefschetz_UnrIn`: S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field
* `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
* `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
* `S4.Def_RP_Lefschetz_UnrFix`: S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"
* `S4.Def_RP_Lefschetz_Pi1Geo`: S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_EtArith_B1_Phi`: S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`
* `S4.Def_RP_EtArith_B1_KLink`: S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`
* `S4.Def_RP_EtArith_B1_CurvB`: S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements
* `S4.Def_RP_EtArith_B1_CurvC`: S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points
* `S4.Def_RP_EtArith_B1_ExtF`: S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`
* `S4.Def_RP_EtArith_B1_ExtH`: S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)
* `S4.Def_RP_EtArith_B1_CurvE`: S4-EtArith-B1 (8) Curve, step C5: agreement with the Frobenius elements at places (`A¹`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CurveCoh_Curve =====
section

/-!
# S4-CurveCoh, part 7: the curve instance

`U = Spec A` with function field `K` (for the project's curves `K = 𝔽_q(X)`), `π₁(U) = Gal(K_U/K)`
(`Pi1 A K`, S4-GalCover, Krull topology, compact).

* Constants: `IsConst q x` (`x ∈ 𝔽_{qⁿ}` for some `n ≥ 1`); the geometric fundamental group
  `pi1geo A K q = π₁(U ⊗ 𝔽̄_q)`, the automorphisms fixing every constant: closed (`pi1geo_isClosed`), normal,
  compact (`pi1geo_compactSpace`, used by the colimit description `curveH1_exists_finite_level`).
* Frobenius lifts `IsFrobLift A K q φ` (`φ x = x^q` on constants): two lifts differ by `π₁^geo`
  (`IsFrobLift.inv_mul_mem`). The EXISTENCE of a lift (the constant-field extensions are unramified, so lie in `K_U`)
  is not proved here: every statement takes the lift `φ` as an argument (supplied by S4-Kummer / CP4a).
* Boundary: for a chart ring `R0` with fraction field `K` (for `∞`: `R0 = O_∞`, S3-Places `Places.Oinf`), the
  pro-chart `proChart A K R0 = integralClosure R0 K_U` with its `π₁(U)`-action; `BdryData` chooses representatives
  `P s` of the `π₁^geo`-orbits of the boundary points (a `π₁(U)`-stable predicate `B`, for `∞` the nonzero primes);
  `I s = BdryData.inertia s` is the inertia group (review R5). `conj_mem_inertia_smul`: inertia is transported by
  conjugation, so every `ψ` permutes the boundary (`BdryData.exists_compat`, giving the data of `frobH1c`).
  Two boundary families (e.g. `∞` and finite removed points) combine with `bdryCompat_sum`.
* Curve cohomology (any commutative coefficient ring `Λ`, review R19): `curveH0/H1/H1c/H1par/H2c` and the
  GEOMETRIC Frobenius `geomFrobH0/H1/H1c/Bdry/H2c` (`F = T_{φ⁻¹}`, `q` on `H²_c`), the exact sequence `curve_les`,
  Frobenius compatibility `geomFrob_les`.
* Lisse coefficients `IsLisse ρ` (open kernel): they factor through a finite Galois etale cover
  (`IsLisse.exists_cover`, via S4-GalCover `exists_cover_of_isOpen`).
* Sanity: `curveH0_trivialEquiv` (`H⁰(Λ) = Λ`, e.g. `Λ = ℤ/lⁿ`), `curveH2c_trivialEquiv` with
  `geomFrobH2c_trivial` (`F = q` on `H²_c(Λ) = Λ(-1)`), `finrank_curveH1c_trivial` (rank of `H¹_c(Λ)` is
  `#boundary - 1` when `H¹_par = 0`, e.g. on `U_j` where S4-Kummer gives `Pic(Ū_j) = 0`).
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

/-! ## Constants and the geometric fundamental group -/

section Geo

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)

instance pi1geo_normal : (pi1geo A K q).Normal where
  conj_mem σ hσ τ := by
    refine (mem_pi1geo A K q _).2 fun x hx => ?_
    have h1 : σ (τ.symm x) = τ.symm x := hσ _ (hx.map τ.symm)
    show τ (σ (τ.symm x)) = x
    rw [h1, AlgEquiv.apply_symm_apply]

/-- Stabilizers are open: they contain `Gal(K_U/K(x))` with `K(x)/K` finite. -/
theorem fixElt_isOpen (x : maxUnram A K) : IsOpen (fixElt A K x : Set (Pi1 A K)) := by
  have hx : IsIntegral K x := (Algebra.IsSeparable.isSeparable K x).isIntegral
  haveI : FiniteDimensional K (IntermediateField.adjoin K {x}) := IntermediateField.adjoin.finiteDimensional hx
  refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin K {x}).fixingSubgroup) ?_
    (IntermediateField.fixingSubgroup_isOpen _)
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact hσ x (IntermediateField.subset_adjoin K {x} (Set.mem_singleton x))

/-! ## Boundary points and their inertia -/

section Boundary

end Boundary

/-! ## Curve cohomology and the geometric Frobenius -/

section Cohomology

/-! ## Lisse coefficients -/

end Cohomology

/-! ## Sanity checks for the constant sheaf -/

section Sanity

end Sanity

end Geo

/-! ## The boundary at infinity (S3-Places) -/

section Infinity

end Infinity

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtCompact_SpecLift =====
section

/-!
# S4-EtCompact, O9c (b2) step C1: specialization lifts into the integral closure

`B = integralClosure A Ω` for a separably closed field `Ω` and a prime `𝔓` of `B`.
* `root_eq_of_sub_mem`: roots of `f` congruent modulo a prime of a domain, with `f'(a) ∉ 𝔓`, coincide.
* `exists_root_lift`: a root `c` of a monic `f` modulo `𝔓` with `f'(c) ∉ 𝔓` lifts to a root of `f` in `B`.
* `existsUnique_hasMap`: for a standard etale pair `P` over `A` and `w : P.Ring →ₐ[A] B ⧸ 𝔓` there is
  exactly one `x : B` with `P.HasMap (x : Ω)` and `x ≡ w X` modulo `𝔓`.
* `specLift P w : P.Ring →ₐ[A] Ω`, `specLift_unique`, and `specLift_fixed`: an automorphism of `Ω`
  acting trivially on `B ⧸ 𝔓` (inertia at `𝔓`) fixes `specLift P w`.
-/

set_option autoImplicit false

open Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.SpecLift

variable {A Ω : Type*} [CommRing A] [Field Ω] [Algebra A Ω]

/-- HEADLINE (C1, existence): a simple root modulo `𝔓` of a monic `f` lifts to a root in `B`. -/
theorem exists_root_lift [IsSepClosed Ω] (𝔓 : Ideal (integralClosure A Ω)) [𝔓.IsPrime]
    {f : A[X]} (hf : f.Monic) (c : integralClosure A Ω) (hc : aeval c f ∈ 𝔓)
    (hc' : aeval c (derivative f) ∉ 𝔓) :
    ∃ a : integralClosure A Ω, aeval a f = 0 ∧ a - c ∈ 𝔓 := by
  classical
  let ι : Ω →ₐ[A] AlgebraicClosure Ω := IsScalarTower.toAlgHom A Ω (AlgebraicClosure Ω)
  have hιinj : Function.Injective ι := (ι : Ω →+* AlgebraicClosure Ω).injective
  let φ : integralClosure A Ω →ₐ[A] integralClosure A (AlgebraicClosure Ω) :=
    (ι.comp (integralClosure A Ω).val).codRestrict (integralClosure A (AlgebraicClosure Ω))
      (fun b => mem_ic ((ic_isIntegral b).map ι))
  have hφ : ∀ b, ((φ b : integralClosure A (AlgebraicClosure Ω)) : AlgebraicClosure Ω) =
      ι (b : Ω) := fun _ => rfl
  letI : Algebra (integralClosure A Ω) (integralClosure A (AlgebraicClosure Ω)) :=
    φ.toRingHom.toAlgebra
  haveI : IsScalarTower A (integralClosure A Ω) (integralClosure A (AlgebraicClosure Ω)) :=
    IsScalarTower.of_algebraMap_eq (fun a => (φ.commutes a).symm)
  haveI : Algebra.IsIntegral (integralClosure A Ω) (integralClosure A (AlgebraicClosure Ω)) :=
    ⟨fun x => (integralClosure.isIntegral x).tower_top⟩
  have hker : RingHom.ker (algebraMap (integralClosure A Ω)
      (integralClosure A (AlgebraicClosure Ω))) ≤ 𝔓 := by
    intro x hx
    have hx' : φ x = 0 := hx
    have h1 : ι (x : Ω) = 0 := by rw [← hφ, hx']; rfl
    have hx0 : x = 0 := Subtype.ext ((map_eq_zero_iff ι hιinj).mp h1)
    rw [hx0]
    exact 𝔓.zero_mem
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain 𝔓 hker
  -- roots of `f` in the algebraic closure
  set p : (AlgebraicClosure Ω)[X] := f.map (algebraMap A (AlgebraicClosure Ω)) with hp
  have hpm : p.Monic := hf.map _
  have hprod : (p.roots.map fun a => X - Polynomial.C a).prod = p :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpm IsAlgClosed.card_roots_eq_natDegree
  have hroot : ∀ r ∈ p.roots, aeval r f = 0 := fun r hr => by
    have h := (mem_roots hpm.ne_zero).mp hr
    rwa [IsRoot, hp, eval_map_algebraMap] at h
  have hint : ∀ r ∈ p.roots, r ∈ integralClosure A (AlgebraicClosure Ω) := fun r hr =>
    mem_ic (isIntegral_of_root hf (hroot r hr))
  have heval : aeval (ι c) f = (p.roots.map fun r => ι c - r).prod := by
    rw [← eval_map_algebraMap, ← hp]
    conv_lhs => rw [← hprod]
    rw [eval_multiset_prod, Multiset.map_map]
    refine congrArg Multiset.prod (Multiset.map_congr rfl (fun r _ => ?_))
    simp
  let s : Multiset (integralClosure A (AlgebraicClosure Ω)) :=
    p.roots.attach.map (fun r => ⟨ι c - r.1, Subalgebra.sub_mem _ (φ c).2 (hint r.1 r.2)⟩)
  have hs : s.prod = φ (aeval c f) := by
    apply Subtype.ext
    rw [hφ, coe_aeval, ← aeval_algHom_apply, heval]
    rw [show ((s.prod : integralClosure A (AlgebraicClosure Ω)) : AlgebraicClosure Ω) =
        (s.map (integralClosure A (AlgebraicClosure Ω)).val).prod from
        map_multiset_prod (integralClosure A (AlgebraicClosure Ω)).val s]
    rw [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.attach_map_val' p.roots (fun r => ι c - r))
  have hsQ : s.prod ∈ Q := by
    rw [hs]
    have : aeval c f ∈ Q.comap (algebraMap (integralClosure A Ω)
        (integralClosure A (AlgebraicClosure Ω))) := hQc ▸ hc
    exact this
  obtain ⟨y, hy, hyQ⟩ := (hQ.multiset_prod_mem_iff_exists_mem s).mp hsQ
  obtain ⟨⟨r, hr⟩, -, rfl⟩ := Multiset.mem_map.mp hy
  let rr : integralClosure A (AlgebraicClosure Ω) := ⟨r, hint r hr⟩
  have hcr : φ c - rr ∈ Q := hyQ
  -- the derivative at `rr` is outside `Q`
  have hdc : φ (aeval c (derivative f)) ∉ Q := fun h => hc' (by
    have : aeval c (derivative f) ∈ Q.comap (algebraMap (integralClosure A Ω)
        (integralClosure A (AlgebraicClosure Ω))) := h
    rwa [hQc] at this)
  have hdr : aeval rr (derivative f) ∉ Q := by
    intro h
    apply hdc
    rw [← aeval_algHom_apply]
    have hdiv := Polynomial.sub_dvd_eval_sub (φ c) rr
      ((derivative f).map (algebraMap A (integralClosure A (AlgebraicClosure Ω))))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hdiv
    have h2 : aeval (φ c) (derivative f) - aeval rr (derivative f) ∈ Q :=
      Q.mem_of_dvd hdiv hcr
    have h3 := Q.add_mem h2 h
    rwa [sub_add_cancel] at h3
  have hdr' : aeval r (derivative f) ≠ 0 := by
    intro h0
    apply hdr
    have : aeval rr (derivative f) = 0 := by
      apply Subtype.ext
      rw [coe_aeval]
      exact h0
    rw [this]
    exact Q.zero_mem
  -- `r` is a simple root, hence comes from `Ω`
  have hmem : r ∈ (algebraMap Ω (AlgebraicClosure Ω)).range := by
    refine mem_range_of_simple_root (g := f.map (algebraMap A Ω)) ?_ ?_
    · rw [aeval_map_algebraMap]; exact hroot r hr
    · rw [derivative_map, aeval_map_algebraMap]; exact hdr'
  obtain ⟨a0, ha0⟩ := hmem
  have hιa0 : ι a0 = r := ha0
  have ha0f : aeval a0 f = 0 := by
    apply hιinj
    rw [map_zero, ← aeval_algHom_apply, hιa0]
    exact hroot r hr
  refine ⟨⟨a0, mem_ic (isIntegral_of_root hf ha0f)⟩, ?_, ?_⟩
  · apply Subtype.ext
    rw [coe_aeval]
    exact ha0f
  · have hrr : φ ⟨a0, mem_ic (isIntegral_of_root hf ha0f)⟩ = rr :=
      Subtype.ext hιa0
    have : (⟨a0, mem_ic (isIntegral_of_root hf ha0f)⟩ - c :
        integralClosure A Ω) ∈ Q.comap (algebraMap (integralClosure A Ω)
          (integralClosure A (AlgebraicClosure Ω))) := by
      show φ (_ - c) ∈ Q
      rw [map_sub, hrr, ← neg_sub]
      exact Q.neg_mem_iff.mpr hcr
    rwa [hQc] at this

end RamanujanPetersson.EtCompact.SpecLift

end

end

-- ===== S4.Def_RP_EtCompact_GenSp =====
section

/-!
# (C2d-iii/iv) Generic lifts at a geometric point: the specialization morphism of points

`R` a ring, `t` a point of `Spec R` with `Om t` algebraically closed and `chi t : R → Om t` surjective (a closed
point over `k = k̄`), `Ω` a separably closed `R`-field, `𝔓` a prime of the integral closure of `R` in `Ω` over
`ker (chi t)`.

* `ResPt.psi_map`: `psi` is natural in the etale neighbourhood;
* `chartHom k`: the `R`-algebra map of a morphism `k : specE P₄ ⟶ specE P` of standard charts (`map_chartHom`);
* `gl t 𝔓 hκ hker P a'`: the generic lift `P.Ring →ₐ[R] Ω` of a fibre point `a'` of `specE R P.Ring`;
* `gl_map`: `gl` is natural along maps of standard charts; `gl_indep`: the induced `Spec Ω ⟶ W` does not depend
  on the standard chart;
* `genL W a : Spec Ω ⟶ W.left` (any chart computes it: `genL_eq`), natural in `W` (`genL_map`);
* for a geometric point `s` with `s.pt = Spec (algebraMap R s.Ω)` (`genL_w`): `spNat` the natural transformation
  `(geomPtAt t).point.fiber ⟶ s.point.fiber` and `spHom : s.point ⟶ (geomPtAt t).point`, the morphism of points
  whose `sheafFiber` is the specialization map `F_t̄ → F_s` (`spNat_left`: the lift of `a` is `genL W a`).
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.ResPt

open RamanujanPetersson.EtSheaves

end RamanujanPetersson.EtCompact.ResPt

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

variable {R : Type u} [CommRing R] (t : Spec (CommRingCat.of R))

section Chart

/-- The `R`-algebra map `P.Ring → P₄.Ring` of a morphism `k : specE P₄ ⟶ specE P` of standard charts. -/
def chartHom {P P₄ : StandardEtalePair R} (k : specE R P₄.Ring ⟶ specE R P.Ring) : P.Ring →ₐ[R] P₄.Ring :=
  { toRingHom := (Spec.preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring))).hom
    commutes' := fun r => congrArg (fun f => f.hom r) (chart_comm k) }

theorem map_chartHom {P P₄ : StandardEtalePair R} (k : specE R P₄.Ring ⟶ specE R P.Ring) :
    Spec.map (CommRingCat.ofHom (chartHom k).toRingHom) = k.left :=
  Spec.map_preimage (k.left : Spec (CommRingCat.of P₄.Ring) ⟶ Spec (CommRingCat.of P.Ring))

end Chart

section Lift

end Lift

section Sp

end Sp

end RamanujanPetersson.EtCompact.GenPt

end

end

-- ===== S4.Def_RP_EtCompact_SpGerm =====
section

/-!
# S4-EtCompact, (b2) C2: the specialization map of stalks and its inertia invariance

Generic part (any `R`, any point `t` with `Om t` algebraically closed, `s` a geometric point over `Spec R` with
`s.pt = Spec (algebraMap R s.Ω)`, `𝔓` a prime of `integralClosure R s.Ω` over `t`):

* `gl_fixed`, `genL_fixed`: an `R`-automorphism `σ` of `Ω` with `σ 𝔓 ⊆ 𝔓` fixes the generic lifts;
* `tau_w`: `Spec σ` is an automorphism of `s` over `Spec R`;
* `autHom_spHom`: `autHom (Spec σ) ≫ spHom = spHom` for such `σ`;
* `sheafFiber_spHom_fixed`: so the specialization map of stalks `F_t̄ → F_s` lands in the `σ`-invariants.

Instance (`A` a domain of finite type over `k = k̄`, `t` closed): `genS A = x̄0 ≫ gen A`, a prime `PP A t` over `t`,
`spT : genS ⟶ t̄` and `spEta : η̄ ⟶ t̄` (through `GPtIso.ptIso`), whose `sheafFiber` is `F_t̄ → F_η̄`.
-/

set_option autoImplicit false

universe u

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift

section Fix

end Fix

section SpFix

end SpFix

section Inst

open RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A] (t : Spec (CommRingCat.of A)) (ht : IsClosed ({t} : Set (Spec (CommRingCat.of A))))

instance algS : Algebra A (genS A).Ω := (GenFrac.algΩ A : Algebra A (SeparableClosure (κ0 A)))

theorem genS_pt : (genS A).pt = Spec.map (CommRingCat.ofHom (algebraMap A (genS A).Ω)) :=
  (Spec.map_preimage ((geomPtAt (x0 A)).pt ≫ gen A)).symm.trans (congrArg Spec.map (preimage_pt A))

theorem genS_inj : Function.Injective (algebraMap A (genS A).Ω) :=
  (algebraMap (κ0 A) (SeparableClosure (κ0 A))).injective.comp (IsFractionRing.injective A (κ0 A))

/-- The identification `η̄ ≅ genS A` of `GPtIso` (inverse direction). -/
def etaS : (geomPtAt (GenBr.genPt A)).point ⟶ (genS A).point :=
  (ptIso (overIsoGeomPtAt (GenBr.genPt A) (genS A) _ (pt_map_gen A) (sep_gen A))).inv

end Inst

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_EtCompact_SpInv =====
section

/-!
# S4-EtCompact (b2) C2 part 2: the inertia group at `t` fixes the specialization image in `F_η̄`

* `sepE A : Ω_η ≃+* Ω_genS`: the `IsSepClosure.equiv` underlying `etaS` (`eS_inv_left`).
* `conj A σ : Ω_genS ≃ₐ[A] Ω_genS` for `σ ∈ Gal(Ω_η/κ(η))`, `conjHom` (a group homomorphism).
* `stabPP A t`: the stabilizer of the prime `PP A t` over `t`; `II A t := (stabPP A t).comap (conjHom A)`.
* `autHom_etaS`: conjugation across `etaS`; `autHom_spEta`; **`sheafFiber_spEta_fixed`**, `galRep_spEta`:
  the image of the specialization map `F_t̄ → F_η̄` is fixed by `galRep σ` for every `σ ∈ II A t`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact.GenPt

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.StdNbd
  RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenFrac RamanujanPetersson.EtCompact.GPtIso

section Conj

variable (A : Type) [CommRing A] [IsDomain A]

/-- The isomorphism of geometric points behind `etaS`. -/
abbrev eS : CategoryTheory.Over.mk (genS A).pt ≅ CategoryTheory.Over.mk (geomPtAt (GenBr.genPt A)).pt :=
  overIsoGeomPtAt (GenBr.genPt A) (genS A) _ (pt_map_gen A) (sep_gen A)

theorem etaS_eq : etaS A = (ptIso (eS A)).inv := rfl

/-- The identification `Ω_η ≃ Ω_genS` underlying `etaS` (the `IsSepClosure.equiv` of `overIsoGeomPtAt`). -/
def sepE : SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) ≃+*
    SeparableClosure (κ0 A) :=
  letI : Algebra ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ((ptResidueIso (GenBr.genPt A)).hom ≫
      CommRingCat.ofHom (algebraMap (κ0 A) (SeparableClosure (κ0 A)))).hom.toAlgebra
  haveI : IsSepClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)) (SeparableClosure (κ0 A)) :=
    ⟨inferInstance, sep_gen A⟩
  (IsSepClosure.equiv ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A))
    (SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))
      (SeparableClosure (κ0 A))).toRingEquiv

theorem eS_inv_left : (eS A).inv.left =
    Spec.map (CommRingCat.ofHom ((sepE A).symm : SeparableClosure (κ0 A) →+*
      SeparableClosure ((Spec (CommRingCat.of A)).residueField (GenBr.genPt A)))) := rfl

/-- `σ ∈ Gal(Ω_η/κ(η))` transported to `Ω_genS` along `sepE`. -/
def conjR (σ : Gal (GenBr.genPt A)) : SeparableClosure (κ0 A) ≃+* SeparableClosure (κ0 A) :=
  (sepE A).symm.trans (σ.toRingEquiv.trans (sepE A))

theorem conjR_apply (σ : Gal (GenBr.genPt A)) (x : SeparableClosure (κ0 A)) :
    conjR A σ x = sepE A (σ ((sepE A).symm x)) := rfl

end Conj

section Stab

end Stab

section Main

end Main

end RamanujanPetersson.EtCompact.GenPt

end


end

-- ===== S4.Def_RP_Lefschetz_UnrIn =====
section

/-!
# S4-Lefschetz L4c (part 2): unramified subextensions in any algebraically closed field

`UnrIn A K Ω L`: `L` is a finite Galois subextension of `Ω/K` whose inertia groups on the integral closure of `A`
vanish. For `Ω = K̄` (`AlgebraicClosure K`) this is `unramSet A K` (`unramSet_eq_unrIn`, by `rfl`). The predicate is
transported along any `K`-isomorphism `ι : Ω₁ ≃ₐ[K] Ω₂` (`unrIn_map_iff`), and membership in `K_U` is membership
in one unramified `L` (`mem_maxUnram_iff`), so `y ∈ K_U ↔ ∃ L, UnrIn A K Ω₂ L ∧ ι y ∈ L` (`mem_maxUnram_iff_of_equiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

/-! ### Inertia transport along an equivariant ring isomorphism and a group isomorphism -/

section InertiaTransport2

end InertiaTransport2

/-! ### `UnrIn` and its transport -/

section UnrIn

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

variable {A K} {Ω₁ Ω₂ : Type} [Field Ω₁] [Field Ω₂] [Algebra K Ω₁] [Algebra K Ω₂] [Algebra A Ω₁]
  [Algebra A Ω₂] [IsScalarTower A K Ω₁] [IsScalarTower A K Ω₂]

/-- The integral closures of `A` in `L` and in its image under `e`. -/
def intClMap {L₁ : IntermediateField K Ω₁} {L₂ : IntermediateField K Ω₂} (e : L₁ ≃ₐ[K] L₂) :
    integralClosure A L₁ ≃+* integralClosure A L₂ where
  toFun x := ⟨e x, x.2.map (e.toAlgHom.restrictScalars A)⟩
  invFun x := ⟨e.symm x, x.2.map (e.symm.toAlgHom.restrictScalars A)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul e _ _)
  map_add' x y := Subtype.ext (map_add e _ _)

end UnrIn

/-! ### Membership in `K_U` -/

section MemMax

end MemMax

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_P_StkFrob =====
section

/-!
# S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point

For a Weil sheaf `W = (G, φ : σ^* G ≅ G)` on `(Y, σ)` (`σ` covering `σ_K(τ)`) and a `K`-point `s`:

* `stalkTr_natural`: `SqMor.stalkTr` is natural in the sheaf;
* `mvSq τ σ s`: the morphism of `(𝟙_Y, ·)`-squares moving `s` to `movePt s` (`EtArithA.sigSqMor`);
* **`stkT W s : W_s ⟶ W_(movePt s)`**: stalk transport along `σ`, then `φ` (an isomorphism, natural in `W`);
* **`orbT W i s : W_s ⟶ W_(orbitPt s i)`**: the composite of the `stkT` along the orbit;
* **`arithPt W r s h : W_s ⟶ W_s`** for `s` over `F_(q^r)` (`h : IsPtOver r s`): the `r`-th iterate through
  `φ`, the arithmetic Frobenius of the closed point through `s` when `r = ptDeg s` (its inverse **`frobPt`** is the
  geometric one), with `Λ`-linear forms `arithPtL` / `frobPtL`;
* **`stkT_arithPt`**: moving `s` along the orbit conjugates `arithPt` (so its characteristic polynomial is that
  of the closed point, independent of the `K`-point chosen over it).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA

universe u

section Nat

end Nat

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K)
  {Y : Scheme.{u}} (σ : Y ≅ Y)

variable (W : WeilSh Λ σ)

/-- **The orbit transport** `W_s ⟶ W_(orbitPt s i)` (composite of `stkT` along the orbit). -/
def orbT : (i : ℕ) → (s : Spec (CommRingCat.of K) ⟶ Y) →
    (((kPt s).stalkF Λ).obj W.G ⟶ ((kPt (orbitPt (sigK τ) σ s i)).stalkF Λ).obj W.G)
  | 0, _ => 𝟙 _
  | i + 1, s => stkT τ σ W s ≫ orbT i (movePt (sigK τ) σ s)

theorem orbT_zero (s : Spec (CommRingCat.of K) ⟶ Y) : orbT τ σ W 0 s = 𝟙 _ := rfl

theorem orbT_succ (i : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) :
    orbT τ σ W (i + 1) s = stkT τ σ W s ≫ orbT τ σ W i (movePt (sigK τ) σ s) := rfl

/-- **The arithmetic Frobenius at a point over `F_(q^r)`**: the `r`-th iterate through `φ`. For
`r = ptDeg s` it is the arithmetic Frobenius of the closed point through `s` acting on `W_s`. -/
def arithPt (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    ((kPt s).stalkF Λ).obj W.G ⟶ ((kPt s).stalkF Λ).obj W.G :=
  orbT τ σ W r s ≫ stkEq σ W (show orbitPt (sigK τ) σ s r = s from h)

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B1_SpTwA =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres

For `τA : A ≃+* A` with Frobenius lift `s̃` (FibSig's `sLift`) and closed points `t₁, t₂` with a `τA`-semilinear
`θ : Ω_{t₁} → Ω_{t₂}` (so `σ(t̄₂) = t̄₁ ∘ Spec θ`, `σ = Spec τA`):
* `tauS`: the transport of `s̃⁻¹` to `Ω_genS` (`tauS_alg`: `τA⁻¹`-semilinear);
* `spEta_left`: the lift of a specialized fibre point is `Spec(sepE⁻¹) ≫ genL`;
* **`fib_tw`**: there is `g ∈ Gal(η)` with `sp_{t₂}(σ^*(θ ≫ a)) = σ^*(s̃ ≫ g ≫ sp_{t₁} a)` for every fibre point `a`
  of every étale `W` (the fibre form of `sp_{t₂} ∘ T = Φ_η ∘ g ∘ sp_{t₁}`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.StdNbd RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.GenFrac

section Tau

end Tau

section Conj

end Conj

section Pts

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

variable (K : Type) [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a))
  (t₁ t₂ : Spec (CommRingCat.of A)) (ht₁ : IsClosed ({t₁} : Set (Spec (CommRingCat.of A))))
  (ht₂ : IsClosed ({t₂} : Set (Spec (CommRingCat.of A)))) (θ : Om t₁ →+* Om t₂)
  (hθ : ∀ r, θ ((chi t₁).hom r) = (chi t₂).hom (τA r))

include hθ in
/-- `Spec θ ≫ t̄₁ = σ ∘ t̄₂`. -/
theorem thS_w : Spec.map (CommRingCat.ofHom θ) ≫ (geomPtAt t₁).pt =
    ((geomPtAt t₂).map (EtArithA.specAut τA).hom).pt := by
  change _ = (geomPtAt t₂).pt ≫ Spec.map (CommRingCat.ofHom (τA : A →+* A))
  have e : chi t₁ ≫ CommRingCat.ofHom θ = CommRingCat.ofHom (τA : A →+* A) ≫ chi t₂ :=
    CommRingCat.hom_ext (RingHom.ext fun r => hθ r)
  exact (congrArg (_ ≫ ·) (Spec.map_preimage (geomPtAt t₁).pt).symm).trans ((Spec.map_comp _ _).symm.trans
    ((congrArg Spec.map e).trans ((Spec.map_comp _ _).trans
      (congrArg (· ≫ _) (Spec.map_preimage (geomPtAt t₂).pt)))))

end Pts

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtPi1Geo_Gen =====
section

/-!
# S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial

* `exists_isConst_gen`: finitely many constants `x` (`IsConst p x`) of a field of characteristic `p` are `0` or
  powers of ONE constant `ζ` (the constants of a common level form a finite field, whose unit group is cyclic).
* `exists_const_of_finset`: if `FK` is generated over `F` by its constants, finitely many elements of `FK` lie in
  `F⟮ζ⟯` for one constant `ζ`.
* `eval_mem_of_coeff_mem`, `sub_mem_of_eval_map`: `τ x - x ∈ Q` for `x = f(ζ)`, `τ ζ = ζ`, `f` over a subring on
  which `τ` acts through an inertia element.
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section Gen

variable {Ω : Type} [Field Ω] (p : ℕ) [hp : Fact p.Prime] [CharP Ω p]

/-- Finitely many constants are `0` or powers of one constant. -/
theorem exists_isConst_gen (s : Finset Ω) (hs : ∀ x ∈ s, IsConst p x) :
    ∃ ζ : Ω, IsConst p ζ ∧ ∀ x ∈ s, x = 0 ∨ ∃ k : ℕ, ζ ^ k = x := by
  classical
  let n : Ω → ℕ := fun x => if h : IsConst p x then h.choose else 1
  have hn : ∀ x, 0 < n x := fun x => by
    by_cases h : IsConst p x
    · simp only [n, dif_pos h]; exact h.choose_spec.1
    · simp only [n, dif_neg h]; exact Nat.one_pos
  set N := ∏ x ∈ s, n x with hN
  have hN0 : 0 < N := Finset.prod_pos fun x _ => hn x
  have hxN : ∀ x ∈ s, x ^ p ^ N = x := fun x hx => by
    have h := hs x hx
    have h1 : x ^ p ^ n x = x := by simp only [n, dif_pos h]; exact h.choose_spec.2
    obtain ⟨m, hm⟩ : n x ∣ N := Finset.dvd_prod_of_mem n hx
    rw [hm]
    exact pow_pow_mul_eq_self h1 m
  let S : Subfield Ω := (iterateFrobenius Ω p N).eqLocusField (RingHom.id Ω)
  have hmemS : ∀ y : Ω, y ∈ S ↔ y ^ p ^ N = y := fun y => by
    show iterateFrobenius Ω p N y = y ↔ _
    rw [iterateFrobenius_def]
  have h1 : 1 < p ^ N := Nat.one_lt_pow hN0.ne' hp.out.one_lt
  have hpoly : (X ^ p ^ N - X : Polynomial Ω) ≠ 0 :=
    (monic_X_pow_sub (lt_of_le_of_lt degree_X_le (by exact_mod_cast h1))).ne_zero
  have hfin : (S : Set Ω).Finite := by
    refine Set.Finite.subset (Polynomial.rootSet_finite (X ^ p ^ N - X : Polynomial Ω) Ω) fun y hy => ?_
    rw [Polynomial.mem_rootSet]
    refine ⟨hpoly, ?_⟩
    rw [map_sub, map_pow, aeval_X, (hmemS y).1 hy, sub_self]
  have : Finite S := hfin.to_subtype
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Sˣ)
  refine ⟨((g : S) : Ω), ⟨N, hN0, (hmemS _).1 (g : S).2⟩, fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · exact Or.inl hx0
  right
  have hxS : x ∈ S := (hmemS x).2 (hxN x hx)
  let u : Sˣ := Units.mk0 ⟨x, hxS⟩ (fun h => hx0 (congrArg Subtype.val h))
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers).2 (hg u)
  refine ⟨k, ?_⟩
  have := congrArg (fun v : Sˣ => ((v : S) : Ω)) hk
  simpa [u] using this

variable {F FK : Type} [Field F] [Field FK] [Algebra F FK] [CharP FK p]

/-- If `FK` is generated over `F` by constants, finitely many elements lie in `F⟮ζ⟯` for one constant `ζ`. -/
theorem exists_const_of_finset (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) (T : Finset FK) :
    ∃ ζ : FK, IsConst p ζ ∧ ∀ c ∈ T, c ∈ F⟮ζ⟯ := by
  classical
  have key : ∀ c : FK, ∃ Tc : Finset FK, (Tc : Set FK) ⊆ {x : FK | IsConst p x} ∧ c ∈ adjoin F (Tc : Set FK) :=
    fun c => exists_finset_of_mem_adjoin (hgen c)
  choose Tc hTc1 hTc2 using key
  obtain ⟨ζ, hζ, hgenζ⟩ := exists_isConst_gen p (T.biUnion Tc) fun x hx => by
    obtain ⟨c, _, hxc⟩ := Finset.mem_biUnion.1 hx
    exact hTc1 c hxc
  refine ⟨ζ, hζ, fun c hc => ?_⟩
  refine (adjoin_le_iff.2 fun y hy => ?_) (hTc2 c)
  rcases hgenζ y (Finset.mem_biUnion.2 ⟨c, hc, hy⟩) with h0 | ⟨k, hk⟩
  · rw [h0]; exact zero_mem _
  · rw [← hk]; exact pow_mem (mem_adjoin_simple_self F ζ) k

end Gen

section Eval

end Eval

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_UnrFix =====
section

/-!
# S4-Lefschetz L4d (part 2a): helpers for "unramified over `E ⊆ K_U` implies inside `K_U`"

* `conj_mem_inertia`: inertia is stable under conjugation (translate the prime by the conjugating element).
* `mem_fixingSubgroup_iSup`: an automorphism fixes a compositum iff it fixes every piece.
* `exists_unramSet_ge`: a finite `E ⊆ K_U` lies in one unramified finite Galois `N`.
* `fix_of_unram`, `fix_of_unrIn`: an automorphism of `K̄` whose restriction to `M` is inertial fixes every unramified
  Galois `L ⊆ M` over `K`, and (if it fixes `E`) every unramified Galois `L' ⊆ M` over `E`.
* `le_sepCl_of_unrIn`: a Galois extension `L'` of `E ⊆ N` is separable over `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open GalCover

noncomputable section

section Conj

end Conj

section Fix

variable (A K : Type) [CommRing A] [Field K] [Algebra A K]

/-- An automorphism of `K̄` whose restriction to `M` is inertial fixes every unramified Galois `L ⊆ M`. -/
theorem fix_of_unram {L M : IntermediateField K (AlgebraicClosure K)} (hle : L ≤ M) [IsGalois K L] [Normal K M]
    (uL : IsUnramifiedSub A K L) (Q : Ideal (integralClosure A M)) [Q.IsPrime]
    (ρ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (hρ : AlgEquiv.restrictNormalHom M ρ ∈ Q.inertia (M ≃ₐ[K] M)) : ∀ x ∈ L, ρ x = x := by
  have hP : (Q.comap (incl A K hle)).IsPrime := Ideal.IsPrime.comap _
  have hin : AlgEquiv.restrictNormalHom L ρ ∈ (Q.comap (incl A K hle)).inertia (L ≃ₐ[K] L) := by
    intro y
    show (incl A K hle) (AlgEquiv.restrictNormalHom L ρ • y - y) ∈ Q
    have h : AlgEquiv.restrictNormalHom M ρ • incl A K hle y - incl A K hle y ∈ Q := hρ (incl A K hle y)
    convert h using 2
    apply Subtype.ext; apply Subtype.ext
    show ((AlgEquiv.restrictNormalHom L ρ (y : L) : L) : AlgebraicClosure K) - ((y : L) : AlgebraicClosure K)
      = ((AlgEquiv.restrictNormalHom M ρ (incl A K hle y : M) : M) : AlgebraicClosure K)
        - ((y : L) : AlgebraicClosure K)
    rw [AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
    rfl
  rw [uL _ hP, Subgroup.mem_bot] at hin
  intro x hx
  have h1 := AlgEquiv.restrictNormalHom_apply L ρ ⟨x, hx⟩
  rw [hin] at h1
  exact h1.symm

/-- A Galois extension `L'` of `E ⊆ N` (`N` Galois over `K`) is separable over `K`. -/
theorem le_sepCl_of_unrIn {E N : IntermediateField K (AlgebraicClosure K)} (hN : N ∈ unramSet A K) (hEN : E ≤ N)
    (L' : IntermediateField E (AlgebraicClosure K)) [Algebra.IsSeparable E L'] :
    L'.restrictScalars K ≤ separableClosure K (AlgebraicClosure K) := by
  have := hN.2.1
  have : Algebra.IsSeparable K E :=
    Algebra.IsSeparable.of_algHom (F := K) (E' := N) (f := IntermediateField.inclusion hEN)
  intro x hx
  rw [mem_separableClosure_iff]
  have h1 : IsSeparable E (L'.val ⟨x, (IntermediateField.mem_restrictScalars K).1 hx⟩) :=
    IsSeparable.map L'.val L'.val.toRingHom.injective (Algebra.IsSeparable.isSeparable E _)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable K h1

end Fix

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pi1Geo =====
section

/-!
# S4-Lefschetz L4f: geometric `π₁` and Frobenius lifts under `theta` and under a change of `A`

* `fixConst_iff_of_conj` / `frobConst_iff_of_conj`: "fixes the constants" and "acts as `x ↦ x^q` on the constants"
  are invariant under conjugation by a ring isomorphism.
* `kE : K_U ≃+* K_U(E)` with `theta σ = kE⁻¹ σ kE`; `theta_mem_pi1geo_iff`, `theta_isFrobLift_iff`.
* `isConst_pow_iff`, `pi1geo_pow`: the constants of level `q^d` are those of level `q` (`d ≥ 1`);
  `IsFrobLift.pow'`: `φ^d` is a `q^d`-Frobenius lift.
* `pi1Congr h : π₁(A) ≃ₜ* π₁(B)` for `h : K_U(A) = K_U(B)`, compatible with `pi1geo` and `IsFrobLift`.
* `pi1Kc : π₁(Rfin k' E) ≃ₜ* π₁(𝔽_q[X], E)` for the full constant field `k' = Kc 𝔽_q E`, with
  `pi1Kc_mem_pi1geo_iff` (level `#k'` on the left, `q` on the right) and `pi1Kc_isFrobLift_iff`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial

namespace RamanujanPetersson
namespace Lefschetz

open GalCover CurveCoh Topology

noncomputable section

/-! ### Conjugation invariance -/

section Conj

end Conj

/-! ### Levels `q^d` versus `q` -/

section Pow

theorem isConst_pow_of {L : Type} [Field L] {q : ℕ} {x : L} (d : ℕ) (hx : IsConst q x) :
    IsConst (q ^ d) x := by
  obtain ⟨n, hn, h⟩ := hx
  refine ⟨n, hn, ?_⟩
  rw [← pow_mul, mul_comm]
  exact pow_pow_mul_self h d

theorem isConst_pow_iff {L : Type} [Field L] (q : ℕ) {d : ℕ} (hd : 0 < d) (x : L) :
    IsConst (q ^ d) x ↔ IsConst q x := by
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨d * n, Nat.mul_pos hd hn, by rwa [pow_mul]⟩
  · exact isConst_pow_of d

end Pow

/-! ### `theta` -/

section Theta

end Theta

/-! ### Changing `A` with the same `K_U` -/

section Congr

end Congr

/-! ### The full constant field -/

section KcPi1

end KcPi1

end

end Lefschetz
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

omit hp [CharP F p] [Algebra.IsAlgebraic F FK] in
/-- Two `F`-algebra maps out of `FK` that agree on constants agree (`hgen`). -/
theorem algHom_ext_const (hgen : ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x}) {M : Type} [Field M]
    [Algebra F M] {f g : FK →ₐ[F] M} (h : ∀ x : FK, IsConst p x → f x = g x) : f = g := by
  have hS : (⊤ : IntermediateField F FK) = adjoin F {x : FK | IsConst p x} :=
    (eq_top_iff.2 fun c _ => hgen c).symm
  have hfg : f.comp (topEquiv : (⊤ : IntermediateField F FK) ≃ₐ[F] FK).toAlgHom =
      g.comp (topEquiv : (⊤ : IntermediateField F FK) ≃ₐ[F] FK).toAlgHom :=
    algHom_ext_of_eq_adjoin F hS fun x hx => h x hx
  ext c
  exact DFunLike.congr_fun hfg ⟨c, mem_top⟩

end Cmp

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_InstF =====
section

/-!
# S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants

For `k` algebraic over a finite field (so every `c : k` is a constant, `isConst_of_isIntegral`) and
`FK = F(k)` (`hFK`): `hgen_of` (`FK` generated by constants), `isAlgebraic_of`; for `k` algebraically closed
`hcl_of_isAlgClosed` (every constant of `F̄K` lies in `FK`); `isIntegral_polyMap` (`R[X] → k[X]` integral).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section InstF

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
/-- An element integral over a finite field is a constant. -/
theorem isConst_of_isIntegral {Fq L : Type} [Field Fq] [Finite Fq] [Field L] [CharP L p] [Algebra Fq L]
    {c : L} (hc : IsIntegral Fq c) : IsConst p c := by
  haveI := adjoin.finiteDimensional hc
  haveI : Finite Fq⟮c⟯ := Module.finite_of_finite Fq
  letI : Fintype Fq⟮c⟯ := Fintype.ofFinite _
  haveI : CharP Fq⟮c⟯ p := (RingHom.charP_iff_charP (algebraMap Fq⟮c⟯ L) p).2 inferInstance
  obtain ⟨n, -, hn⟩ := FiniteField.card Fq⟮c⟯ p
  refine ⟨n, n.pos, ?_⟩
  have h := FiniteField.pow_card (⟨c, mem_adjoin_simple_self Fq c⟩ : Fq⟮c⟯)
  rw [hn] at h
  simpa using congrArg (fun x : Fq⟮c⟯ => (x : L)) h

/-- A constant of a field `M` with an algebraically closed `k → M` lies in the image of `k`. -/
theorem exists_algebraMap_eq_of_isConst (k M : Type) [Field k] [Field M] [Algebra k M] [IsAlgClosed k]
    (x : M) (hx : IsConst p x) : ∃ a : k, algebraMap k M a = x := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hint : IsIntegral k x := isIntegral_of_pow_eq_self p hn hxn
  exact minpoly.mem_range_of_degree_eq_one k x
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hint))

/-- Constants of `F̄K` come from an algebraically closed field `k → FK`. -/
theorem hcl_of_isAlgClosed (FK k : Type) [Field FK] [Field k] [Algebra k FK] [IsAlgClosed k]
    (x : AlgebraicClosure FK) (hx : IsConst p x) : ∃ c : FK, algebraMap FK _ c = x := by
  obtain ⟨a, ha⟩ := exists_algebraMap_eq_of_isConst p k (AlgebraicClosure FK) x hx
  exact ⟨algebraMap k FK a, by rw [← IsScalarTower.algebraMap_apply]; exact ha⟩

variable (F FK k : Type) [Field F] [Field FK] [Field k] [Algebra F FK] [Algebra k FK]

omit [Fact p.Prime] in
/-- `FK = F(k)` with `k` constants: `FK` is generated over `F` by constants. -/
theorem hgen_of (hk : ∀ c : k, IsConst p c) (hFK : ∀ y : FK, y ∈ adjoin F (Set.range (algebraMap k FK))) :
    ∀ c : FK, c ∈ adjoin F {x : FK | IsConst p x} := fun c =>
  adjoin.mono F _ _ (by rintro _ ⟨a, rfl⟩; exact (hk a).map (algebraMap k FK)) (hFK c)

theorem isAlgebraic_of (hk : ∀ c : k, IsConst p c)
    (hFK : ∀ y : FK, y ∈ adjoin F (Set.range (algebraMap k FK))) : Algebra.IsAlgebraic F FK := by
  have hS : ∀ x ∈ Set.range (algebraMap k FK), IsIntegral F x := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨n, hn, h⟩ := (hk a).map (algebraMap k FK)
    exact isIntegral_of_pow_eq_self p hn h
  haveI := isAlgebraic_adjoin hS
  refine ⟨fun y => ?_⟩
  exact (isAlgebraic_iff (x := (⟨y, hFK y⟩ : adjoin F (Set.range (algebraMap k FK))))).1
    (Algebra.IsAlgebraic.isAlgebraic _)

end InstF

/-- `R[X] → S[X]` (coefficientwise) is integral when every element of `S` is a constant. -/
theorem isIntegral_polyMap (p : ℕ) [Fact p.Prime] {R S : Type} [CommRing R] [Field S] [Algebra R S]
    (hS : ∀ c : S, IsConst p c) :
    @Algebra.IsIntegral R[X] S[X] _ _ (mapRingHom (algebraMap R S)).toAlgebra := by
  letI := (mapRingHom (algebraMap R S)).toAlgebra
  refine ⟨fun f => ?_⟩
  rw [f.as_sum_range_C_mul_X_pow]
  refine IsIntegral.sum _ fun i _ => IsIntegral.mul ?_ (IsIntegral.pow ?_ _)
  · obtain ⟨n, hn, h⟩ := hS (f.coeff i)
    exact isIntegral_of_pow_eq_self p hn (by rw [← C_pow, h])
  · have : (X : S[X]) = algebraMap R[X] S[X] X := (map_X _).symm
    rw [this]
    exact isIntegral_algebraMap

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_InstA1 =====
section

/-!
# S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`

`k` algebraically closed and algebraic over the finite field `𝔽_q`, `FK = Frac k[X]` (any `IsFractionRing`).
The algebras `𝔽_q[X] → k[X]`, `𝔽_q[X] → FK`, `𝔽_q(X) → FK`, `k → FK` are local (`algPK`, `algPF`, `algRF`,
`algKF`); the field hypotheses of `cmp` are `hgen_A1`, `hcl_A1`, `isAlgebraic_A1`, `hq_A1`; the ring one
`isIntegral_A1`. Exports **`cmpA1`**, **`iotaA1`** (a ring isomorphism), **`cmpA1_apply`**, and the
restriction lemmas **`iotaA1_algebraMap`**, **`iotaA1_C`** (`k` goes to the constants through `kA1`),
**`iotaA1_X`** (`X ↦ X`), `kA1_surj` (every constant of `𝔽_q(X)‾` is `kA1 c`).
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh

noncomputable section

section A1

variable (Fq k FK : Type) [Field Fq] [Field k] [Algebra Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

variable (p : ℕ) [Fact p.Prime] [Finite Fq] [CharP Fq p]

omit [Fact p.Prime] in
theorem isConst_A1 [Algebra.IsAlgebraic Fq k] (c : k) : IsConst p c :=
  haveI := charP_k Fq k p
  isConst_of_isIntegral p (Fq := Fq) (Algebra.IsAlgebraic.isAlgebraic c).isIntegral

omit [Fact p.Prime] in
theorem hgen_A1 [Algebra.IsAlgebraic Fq k] : letI := algRF Fq k FK
    ∀ c : FK, c ∈ adjoin (RatFunc Fq) {x : FK | IsConst p x} := by
  letI := algRF Fq k FK; letI := algKF k FK
  exact hgen_of p (RatFunc Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A1 Fq k FK)

include p in
theorem isAlgebraic_A1 [Algebra.IsAlgebraic Fq k] : letI := algRF Fq k FK
    Algebra.IsAlgebraic (RatFunc Fq) FK := by
  letI := algRF Fq k FK; letI := algKF k FK
  exact isAlgebraic_of p (RatFunc Fq) FK k (isConst_A1 Fq k p) (mem_adjoin_A1 Fq k FK)

include p in
theorem isIntegral_A1 [Algebra.IsAlgebraic Fq k] : letI := algPK Fq k; Algebra.IsIntegral Fq[X] k[X] :=
  isIntegral_polyMap p (isConst_A1 Fq k p)

omit [IsFractionRing k[X] FK] in
theorem hcl_A1 [IsAlgClosed k] :
    ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x :=
  letI := algKF k FK
  hcl_of_isAlgClosed p FK k

end A1

section CmpA1

end CmpA1

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_Phi =====
section

/-!
# S4-EtArith-B1 (8), part 1: the Weil Frobenius `Φ_η` and the arithmetic monodromy group `Γ_G`

FibSig's setting (`σ = specAut τA` on `Spec A`, `s` semilinear over `τK`, `eG : (σ^*G)_η̄ ≅ G_η̄`), and a lisse
sheaf `G` with a Weil structure `φG : σ^*G ≅ G` (the fields of EtArith-A's `WeilSh`):
* **`phiIso` / `PhiU`**: `Φ_η := φ_η̄ ∘ e_G⁻¹ ∈ GL(G_η̄)`; `rhoU = ρ_geo` (`fibRep`) with values in `GL(G_η̄)`;
* **`phi_fibRep`**: `Φ_η ρ_geo(g) = ρ_geo(s g s⁻¹) Φ_η`, i.e. `Φ ρ(g) Φ⁻¹ = ρ(Ad(σ̃) g)` (`PhiU_conj`);
* **`GamGeo = ρ_geo(π₁)`, `GamG = ⟨GamGeo, Φ_η⟩`**: `GamGeo_normal` (normal in `GamG`), `mem_GamG_iff`
  (`GamG = GamGeo · Φ_η^ℤ`), `isCyclic_GamG_quot` (`GamG / GamGeo` cyclic, generated by `Φ_η`);
* instance links: `adPi_sigTA1/2` (`Ad(s)` for `s = sigTA1/2 φ` is `adSigA1/2 φ` of PI1-SIGMA (i)).
Group theory (`supZpow`, `mem_sup_zpowers_iff`, `normal_sup_zpowers`, `isCyclic_sup_zpowers_quot`,
`mem_normalizer_range`) is generic.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open AlgebraicGeometry CategoryTheory EtSheaves EtSheaves.GenBr

noncomputable section

section Grp

end Grp

section Phi

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  (τA : A ≃+* A) (s : maxUnram A K ≃+* maxUnram A K) (τK : K ≃+* K)
  (hs : ∀ c : K, s (algebraMap K (maxUnram A K) c) = algebraMap K (maxUnram A K) (τK c))
  (hτ : ∀ a : A, τK (algebraMap A K a) = algebraMap A K (τA a)) (Λ : Type) [CommRing Λ]
  (G : EtSh Λ (Spec (CommRingCat.of A))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G)

variable [IsIntegrallyClosed A] [IsNoetherianRing A]

omit [IsNoetherianRing A] in
theorem coe_rhoU (hG : IsLisse Λ G) (g : Pi1 A K) :
    ((rhoU A K Λ G hG g : (Module.End Λ (stalk Λ G (genPt A)))ˣ) : Module.End Λ (stalk Λ G (genPt A))) =
      EssSurj.fibRep A K G hG g := rfl

end Phi

section Links

open Polynomial

end Links

section Links2

open Polynomial

end Links2

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_KLink =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F4: EtArith-P's stalk transport `stkT` at `k`-points is `stkTg`

For a `k`-point `x₀ : Spec k ⟶ Spec A` and `x₁ = movePt x₀` (so `x₁ ≫ σ = Spec τk ≫ x₀`), with separable residue
embeddings, the identifications `kPtStalkIso` carry EtArith-P's `stkT` to SpTwB's `stkTg` for the semilinear
`thK : Ω_{t₀} → Ω_{t₁}` read off from `Spec τk` (`kLink`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtArithP

variable (k : Type) [Field k] [IsAlgClosed k] (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  (τk : k ≃+* k) (τA : A ≃+* A) (x₀ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
  (h₀ : PtSep x₀) (h₁ : PtSep (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))

/-- `Spec Ω_{t₁} → Spec k → Spec k → Spec Ω_{t₀}` (`E₁⁻¹`, `Spec τk`, `E₀`). -/
def fK : Spec (CommRingCat.of (Om (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)))) ⟶
    Spec (CommRingCat.of (Om (ptCtr x₀))) :=
  (EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.left ≫
    Spec.map (CommRingCat.ofHom (τk : k →+* k)) ≫ (EK k A x₀ h₀).hom.left

theorem fK_w : fK k A τk τA x₀ h₀ h₁ ≫ (geomPtAt (ptCtr x₀)).pt =
    (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).pt ≫ (EtArithA.specAut τA).hom := by
  have e0 : (EK k A x₀ h₀).hom.left ≫ (geomPtAt (ptCtr x₀)).pt = x₀ := Over.w (EK k A x₀ h₀).hom
  have e1 : (EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv.left ≫
      movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀ =
      (geomPtAt (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀))).pt :=
    Over.w (EK k A (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀) h₁).inv
  have e2 : Spec.map (CommRingCat.ofHom (τk : k →+* k)) ≫ x₀ =
      movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀ ≫ (EtArithA.specAut τA).hom :=
    (movePt_sq (EtArithA.sigK τk) (EtArithA.specAut τA) x₀).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) e0).trans e2))).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e1)))

/-- The ring map `Ω_{t₀} → Ω_{t₁}` with `Spec thK = fK`. -/
def thK : Om (ptCtr x₀) →+* Om (ptCtr (movePt (EtArithA.sigK τk) (EtArithA.specAut τA) x₀)) :=
  (Spec.preimage (fK k A τk τA x₀ h₀ h₁)).hom

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvB =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C2: the Frobenius chain with explicit Galois elements

`FrobW`/`FrobCp` with the Galois elements of each step kept: along the orbit `x_j` of a `k`-point there are
`g_j ∈ Gal(η)` with `g_j(𝔓_{x_j}) = τ̃(𝔓_{x_(j+1)})` (`galB (conj g_j)`, prime condition) such that
`spK x_i ∘ orbT i x = (Φ_η g_(i-1)) ⋯ (Φ_η g_0) ∘ spK x` (`spK_orbT'`), hence at a point over `F_(q^r)` the
arithmetic Frobenius is conjugate by `spKL x` to the word `wordL (Φ_η · ρ(g_j)) r` (`spKL_conj_arithPt'`,
`charpoly_word`). `wordL f n = f (n-1) ⋯ f 0`, `map_wordL`, `wordL_succ'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

theorem wordL_succ' {M : Type*} [Monoid M] (f : ℕ → M) (n : ℕ) :
    wordL f (n + 1) = wordL (fun j => f (j + 1)) n * f 0 := by
  induction n with
  | zero => simp [wordL]
  | succ n ih => rw [wordL_succ, ih, wordL_succ, mul_assoc]

theorem map_wordL {M N : Type*} [Monoid M] [Monoid N] (ψ : M →* N) (f : ℕ → M) (n : ℕ) :
    ψ (wordL f n) = wordL (fun j => ψ (f j)) n := by
  induction n with
  | zero => exact map_one ψ
  | succ n ih => rw [wordL_succ, map_mul, ih, wordL_succ]

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvC =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C3: residue maps of the generic integral closure at `k`-points

`B = integralClosure A Ω_genS`, `𝔓_t = PP A t` over a closed point `t` (`k` algebraically closed):
* `quot_surj`: `A → B/𝔓_t` is onto, so ring maps killing `𝔓_t` are fixed by their restriction to `A`
  (`ringHom_eq_of_PP`);
* `pre x : A →+* k` the ring map of a `k`-point, `ker_pre` (= `ker χ_{ptCtr x}`), `pre_movePt`
  (`pre (σx) ∘ τA = τk ∘ pre x`);
* **`redP x : B →+* k`**: kills `𝔓_{ptCtr x}` and restricts to `pre x` on `A` (`redP_PP`, `redP_alg`);
* **`redP_chain`**: for ring maps `γ_j` of `B` that are `τA`-semilinear on `A` and carry `𝔓_{x_j}` into
  `𝔓_{x_(j+1)}` along the orbit `x_j`, `redP x_n ∘ γ_(n-1) ∘ ⋯ ∘ γ_0 = τk^n ∘ redP x`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtCompact.ResPt RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtArithP

section Pt

variable (k : Type) [Field k] (A : Type) [CommRing A]

theorem pre_spec [IsSepClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A)) :
    Spec.preimage x = rho (ptCtr x) ≫ ptRes x := by
  apply Spec.map_injective
  rw [Spec.map_preimage, Spec.map_comp, rho, Spec.map_preimage]
  exact ptRes_spec x

theorem pre_orbitPt (τk : k ≃+* k) (τA : A ≃+* A) (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of A))
    (n : ℕ) (a : A) :
    pre k A (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x (n + 1)) (τA a) =
      τk (pre k A (orbitPt (EtArithA.sigK τk) (EtArithA.specAut τA) x n) a) := by
  rw [← movePt_orbitPt]
  exact pre_movePt k A τk τA _ a

end Pt

section Red

end Red

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtF =====
section

/-!
# S4-EtArith-B1 (8) ExtF: constants of level `M`, density of `π₁^geo · φ^ℤ`, degree mod `M`

For `K` an `𝔽_q`-algebra and `φ ∈ π₁(A)` a Frobenius lift (`IsFrobLift A K q φ`, `q = #𝔽_q`):
* `SM M = {y ∈ K_U | y^(q^M) = y}` (`mem_SM`, finite: `finite_SM`); every `σ ∈ π₁` acts on it as a power of
  Frobenius (`exists_pow_on_SM`, from Mathlib's `bijective_frobeniusAlgHom_pow`);
* `frobLift_pow_apply`: `φ^j y = y^(q^j)` on constants;
* **`dense_geo_frob`**: `closure (π₁^geo ⊔ ⟨φ⟩) = π₁` (infinite Galois correspondence);
* `OM M = Fix(K(SM M))`: open (`isOpen_OM`), contains `π₁^geo` (`geo_le_OM`), and **`deg_dvd`**:
  `φ^n ∈ OM M → M ∣ n` (a primitive `(q^M - 1)`-th root of unity in `K_U`, `Kummer.exists_zeta`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtArithB1.ExtF

open RamanujanPetersson.CurveCoh RamanujanPetersson.Kummer Polynomial

section Gen

variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {q : ℕ}

theorem isConst_pow_q {L : Type} [Field L] {y : L} (hy : IsConst q y) : IsConst q (y ^ q) := by
  obtain ⟨n, hn, h⟩ := hy
  exact ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩

theorem pow_pow_mul_eq {L : Type} [Monoid L] {x : L} {Q n : ℕ} (h : x ^ Q ^ n = x) (k : ℕ) :
    x ^ Q ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

/-- `φ^j y = y^(q^j)` on constants. -/
theorem frobLift_pow_apply {φ : Pi1 A K} (hφ : IsFrobLift A K q φ) (j : ℕ) (y : maxUnram A K)
    (hy : IsConst q y) : (φ ^ j) y = y ^ q ^ j := by
  induction j generalizing y with
  | zero => simp
  | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, hφ y hy, ih (y ^ q) (isConst_pow_q hy), ← pow_mul,
      ← pow_succ']

end Gen

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (Fq : Type) [Field Fq] [Fintype Fq]
  [Algebra Fq K]

theorem finite_SM {M : ℕ} (hM : 0 < M) : Finite (SM A K Fq M) := by
  classical
  have hne : (X ^ Fintype.card Fq ^ M - X : (maxUnram A K)[X]) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero (maxUnram A K) hM.ne' Fintype.one_lt_card
  have hfin : ((SM A K Fq M : Set (maxUnram A K))).Finite :=
    (X ^ Fintype.card Fq ^ M - X : (maxUnram A K)[X]).roots.toFinset.finite_toSet.subset fun y hy => by
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_pow, eval_X,
        sub_eq_zero]
      exact (mem_SM A K Fq M y).1 hy
  exact hfin.to_subtype

theorem geo_le_OM {M : ℕ} (hM : 0 < M) : pi1geo A K (Fintype.card Fq) ≤ OM A K Fq M := by
  rw [← fixingSubgroup_constFieldU]
  refine IntermediateField.fixingSubgroup_antitone (IntermediateField.adjoin_le_iff.2 fun y hy => ?_)
  exact IntermediateField.subset_adjoin K {x | IsConst (Fintype.card Fq) x} ⟨M, hM, (mem_SM A K Fq M y).1 hy⟩

end RamanujanPetersson.EtArithB1.ExtF

end


end

-- ===== S4.Def_RP_EtArith_B1_ExtH =====
section

/-!
# S4-EtArith-B1 (8) ExtH: the arithmetic representation of a lisse Weil sheaf (finite `Λ`)

For a lisse Weil sheaf `(G, φ_G)` on `A^1_k` (resp. `A^2_k`), `Λ` finite and a Frobenius lift
`φ ∈ π₁(A^1_{𝔽_q})` (resp. `A^2`), with the Weil structure taken along `σ̃ = sigTA1 φ` (resp. `sigTA2 φ`):
**`rhoArA1`** (resp. `rhoArA2`) `: π₁(A^1_{𝔽_q}) →* GL(G_η̄)` is the unique hom with open kernel with
`ρ ∘ cmp = ρ_geo` (`rhoArA1_cmp`) and `ρ(φ) = Φ_η` (`rhoArA1_phi`); `isOpen_ker_rhoArA1`,
`rhoArA1_unique`. Generic inputs: `isOpen_ker_rhoU`, `finite_units_stalk`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Polynomial

noncomputable section

namespace RamanujanPetersson.EtArithB1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtPi1Geo

section Gen

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] (Λ : Type) [CommRing Λ] (G : EtSh Λ (Spec (CommRingCat.of A)))

theorem isOpen_ker_rhoU (hG : IsLisse Λ G) : IsOpen ((rhoU A K Λ G hG).ker : Set (Pi1 A K)) := by
  show IsOpen (((EssSurj.fibRep A K G hG).toHomUnits).ker : Set (Pi1 A K))
  rw [MonoidHom.ker_toHomUnits]
  exact EssSurj.isOpen_ker_fibRep A K G hG

end Gen

section A1

end A1

section A2

end A2

end RamanujanPetersson.EtArithB1

end


end

-- ===== S4.Def_RP_EtArith_B1_CurvE =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C5: agreement with the Frobenius elements at places (`A¹`)

For a lisse Weil sheaf `(G, φ_G)` on `A¹_k` (finite `Λ`, Weil structure along `σ̃ = sigTA1 φ`) and a `k`-point `x`
over `F_(q^r)` (`IsPtOver r x`, orbit points separable with closed centres), with `u = pre x ∘ (𝔽_q[X] → k[X])`
the place of `x` and `Fr = τ_k^r`:
* **`exists_frobWord`**: the word `E = ∏ φ·cmp(g_j)` of the explicit Frobenius chain is a Frobenius element at
  `u` (`Lefschetz.IsFrobPt`), and `rhoArA1 E = spKL x ∘ arithPt x ∘ spKL x⁻¹`;
* **`isConj_rhoArA1_of_isFrobPt`**, **`charpoly_rhoArA1_of_isFrobPt`**: for EVERY Frobenius element `F` at `u`
  (S4-CurveCoh / S4-GalCover / Lefschetz), `rhoArA1 F` is conjugate to the transported stalk Frobenius and
  `charpoly (rhoArA1 F) = charpoly (arithPt x)` (EtArith-P's arithmetic Frobenius at `x`);
* `finite_range_place`: `range u` is finite when `τA` fixes `𝔽_q[X]` and `τ_k` is a `Q`-power map, `Q > 1`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.ResPt
  RamanujanPetersson.EtCompact.GenPt RamanujanPetersson.EtCompact.SpecLift RamanujanPetersson.EtSpecial
  RamanujanPetersson.EtArithP

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK] (φ : Pi1 Fq[X] (RatFunc Fq)) (hφ : CurveCoh.IsFrobLift Fq[X] (RatFunc Fq) (Fintype.card Fq) φ) (τA : k[X] ≃+* k[X]) (τK : FK ≃+* FK) (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a)) (τk : k ≃+* k) (Λ : Type) [CommRing Λ] [Finite Λ] (G : EtSh Λ (Spec (CommRingCat.of k[X]))) (φG : (pull (EtArithA.specAut τA).hom Λ).obj G ≅ G) (hG : IsLisse Λ G)

theorem charpoly_units_conj {M : Type} [AddCommGroup M] [Module Λ M] [Module.Free Λ M] [Module.Finite Λ M]
    {a b : (Module.End Λ M)ˣ} (h : IsConj a b) :
    LinearMap.charpoly (a : Module.End Λ M) = LinearMap.charpoly (b : Module.End Λ M) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  have e : ((c * a * c⁻¹ : (Module.End Λ M)ˣ) : Module.End Λ M) =
      (LinearMap.GeneralLinearGroup.toLinearEquiv c).conj (a : Module.End Λ M) :=
    LinearMap.ext fun v => rfl
  rw [e, LinearEquiv.charpoly_conj]

end RamanujanPetersson.EtArithB1

end


end


