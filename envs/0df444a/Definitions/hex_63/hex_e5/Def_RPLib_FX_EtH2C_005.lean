-- Prove2me | Definitions.hex_63.hex_e5.Def_RPLib_FX_EtH2C_005
-- name    : RPLib_FX_EtH2C_005
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T07:52:33.035477+00:00
-- url     : https://prove2.me/theorems/63e50684-2207-5f89-b2b4-fd1e1ac00625
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 005
-- statement:
--   File 005 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_TmL`: S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic
--   * `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
--   * `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
--   * `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
--   * `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
--   * `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
--   * `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
--   * `S4.Def_RP_EtPi1Geo_DescH`: S4-EtPi1Geo, G3a (DescH): helpers for the descent of unramified extensions
--   * `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
--   * `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
--   * `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
--   * `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
--   * `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
--   * `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_InfS`: S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient
--   * `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
--   * `S4.Def_RP_EtH2C_Fin1`: S4-EtH2-C (F7, generic part): cocycles on cyclic-by-`K` groups and on pro-(unit) subgroups
--   * `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
--   * `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
--   * `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
--   * `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
--   * `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
--   * `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_e1.hex_89.Def_RPLib_F2_032
import Definitions.hex_b5.hex_af.Def_RPLib_FX_EtH2W_013

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 005

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_TmL`: S4-EtH2-C phase T (TmL): finite-level tame quotients are cyclic
* `S4.Def_RP_EtPi1Geo_Den`: S4-EtPi1Geo, part (2): clearing denominators at `∞`
* `S4.Def_RP_EtPi1Geo_BS`: S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`
* `S4.Def_RP_EtPi1Geo_Ev`: S4-EtPi1Geo, part (2): denominators of the pro-chart at `∞` of `𝔽_q(T)`
* `S4.Def_RP_EtPi1Geo_Fm`: S4-EtPi1Geo, part (2): the prime matching at `∞`
* `S4.Def_RP_EtPi1Geo_Gen`: S4-EtPi1Geo, G2 (Gen): one constant generates finitely many constants; inertia through a polynomial
* `S4.Def_RP_EtPi1Geo_Disc`: S4-EtPi1Geo, G1 (Disc): adjoining a constant does not enlarge integral closures
* `S4.Def_RP_EtPi1Geo_DescH`: S4-EtPi1Geo, G3a (DescH): helpers for the descent of unramified extensions
* `S4.Def_RP_EtPi1Geo_DescM`: S4-EtPi1Geo, G3b (DescM): descent of unramified extensions along a constant field extension
* `S4.Def_RP_EtPi1Geo_Cmp`: S4-EtPi1Geo, G4 (Cmp): `π₁(A'_K) ≅ π₁^geo(A')` as conjugation by a field identification
* `S4.Def_RP_EtPi1Geo_InstF`: S4-EtPi1Geo, G5 (InstF): the hypotheses of `cmp` from an algebraically closed field of constants
* `S4.Def_RP_EtPi1Geo_InstA1`: S4-EtPi1Geo, G6 (InstA1): `cmp` for `A¹`: `π₁(k[X], FK) ≃ₜ* π₁^geo(𝔽_q[X], 𝔽_q(X))`
* `S4.Def_RP_EtPi1Geo_Asm1`: S4-EtPi1Geo, part (2): the prime at `∞` for `A¹`
* `S4.Def_RP_EtPi1Geo_Asm2`: S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_InfS`: S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient
* `S4.Def_RP_EtH2C_TrK`: S4-EtH2-C FL (e), base part: `H¹(stab Q, (j∞* G|U∞)_η̄) ↪ H1K` for a prime `Q` over `t∞`
* `S4.Def_RP_EtH2C_Fin1`: S4-EtH2-C (F7, generic part): cocycles on cyclic-by-`K` groups and on pro-(unit) subgroups
* `S4.Def_RP_EtPi1Geo_HTr`: S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups
* `S4.Def_RP_EtH2C_H2KTr`: S4-EtH2-C (K1): transport of the cone `H²` (`PerfectCx.H2K`) along an isomorphism of groups
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_ExtC`: S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`
* `S4.Def_RP_EtH2C_ImA`: S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count
* `S4.Def_RP_EtH2C_EpiC`: S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi
* `S4.Def_RP_EtH2C_H2KCj`: S4-EtH2-C (K2): the cone `H²` (`PerfectCx.H2K`) under conjugation and reindexing of the inertia family
* `S4.Def_RP_EtH2C_Io1`: S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`
-/

set_option autoImplicit false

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

theorem hres_L : ∀ x : L, 0 ≤ (locData k h0 hk L).v x →
    ∃ c : k, 1 ≤ (locData k h0 hk L).v (x - ((algebraMap A L).comp (algebraMap k A)) c) := by
  intro x hx
  rw [locData_v] at hx ⊢
  obtain ⟨r, hr⟩ := exists_one_le_adicAdd_sub (QLh h0 L) hx
  obtain ⟨a, ha⟩ := res_QL k h0 hk L r
  obtain ⟨c, hc⟩ := hk a
  refine ⟨c, ?_⟩
  have h1 : algebraMap A (integralClosure A L) (a - algebraMap k A c) ∈ QL Q L := by
    rw [← Ideal.mem_comap, QL_under Q L]
    exact hc
  have hmem : r - algebraMap A (integralClosure A L) (algebraMap k A c) ∈ QL Q L := by
    have h2 := (QL Q L).add_mem ha h1
    rwa [map_sub, sub_add_sub_cancel] at h2
  have h3 : 1 ≤ adicAdd (QLh h0 L)
      (algebraMap (integralClosure A L) L (r - algebraMap A (integralClosure A L) (algebraMap k A c))) := by
    rw [one_le_adicAdd_algebraMap_iff, QLh_asIdeal]
    exact hmem
  have e : x - ((algebraMap A L).comp (algebraMap k A)) c = (x - algebraMap (integralClosure A L) L r) +
      algebraMap (integralClosure A L) L (r - algebraMap A (integralClosure A L) (algebraMap k A c)) := by
    rw [map_sub]
    have e2 : algebraMap (integralClosure A L) L (algebraMap A (integralClosure A L) (algebraMap k A c)) =
        ((algebraMap A L).comp (algebraMap k A)) c := rfl
    rw [e2]
    ring
  rw [e]
  exact le_trans (le_min hr h3) (AddValuation.map_add _ _ _)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPi1Geo_Den =====
section

/-!
# S4-EtPi1Geo, part (2): clearing denominators at `∞`

* `exists_isIntegralElem_mul` (generic): if every `a : A` has a denominator `s ∈ M` over `φ : R →+* A`
  (`φ s * a ∈ φ(R)`), then every `y` integral over `A` has `s ∈ M` with `φ s * y` integral over `R`.
* `exists_den_Oinf`: every `z ∈ O_∞ ⊂ 𝔽_q(T)` is `n(1/T) / s(1/T)` with `s(0) ≠ 0` (`evI` = evaluation at `1/T`).
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial

section Den

variable {R A L : Type} [CommRing R] [CommRing A] [CommRing L] [Algebra A L] (φ : R →+* A) (M : Submonoid R)
  (hsurj : ∀ a : A, ∃ s ∈ M, ∃ x : R, φ s * a = φ x)

include hsurj in
theorem exists_common_den (T : Finset A) : ∃ s ∈ M, ∀ a ∈ T, ∃ x : R, φ s * a = φ x := by
  classical
  refine Finset.induction_on T ⟨1, M.one_mem, fun a ha => by simp at ha⟩ ?_
  intro b T _ ih
  obtain ⟨s, hs, h⟩ := ih
  obtain ⟨t, ht, y, hy⟩ := hsurj b
  refine ⟨s * t, M.mul_mem hs ht, fun a ha => ?_⟩
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact ⟨s * y, by rw [map_mul, map_mul, mul_assoc, hy]⟩
  · obtain ⟨x, hx⟩ := h a ha
    exact ⟨t * x, by rw [map_mul, map_mul, ← hx]; ring⟩

end Den

section Oinf

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)]

/-- Evaluation at `1/T`: `𝔽_q[u] → 𝔽_q(T)`, `u ↦ 1/T`. -/
def evI : Fq[X] →+* RatFunc Fq := eval₂RingHom (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹

omit [DecidableEq (RatFunc Fq)] in
theorem evI_apply (s : Fq[X]) : evI Fq s = eval₂ (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹ s := rfl

omit [DecidableEq (RatFunc Fq)] in
theorem eval₂_X_eq (p : Fq[X]) : eval₂ (algebraMap Fq (RatFunc Fq)) RatFunc.X p = algebraMap Fq[X] (RatFunc Fq) p := by
  have := eval₂_algebraMap_X p (IsScalarTower.toAlgHom Fq Fq[X] (RatFunc Fq))
  rwa [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply, RatFunc.algebraMap_X] at this

/-- **`O_∞` is `𝔽_q[u]` localized away from `u`**, in the form needed: `z = n(1/T)/s(1/T)`, `s(0) ≠ 0`. -/
theorem exists_den_Oinf (z : RatFunc Fq) (hz : z ∈ Places.Oinf Fq) :
    ∃ s n : Fq[X], s.coeff 0 ≠ 0 ∧ z * evI Fq s = evI Fq n := by
  by_cases h0 : z = 0
  · exact ⟨1, 0, by simp, by rw [h0, zero_mul, map_zero]⟩
  have hdeg := (Places.mem_Oinf_iff' Fq h0).1 hz
  rw [RatFunc.intDegree] at hdeg
  have hle : z.num.natDegree ≤ z.denom.natDegree := by omega
  letI : Invertible (RatFunc.X : RatFunc Fq) := invertibleOfNonzero RatFunc.X_ne_zero
  refine ⟨reflect z.denom.natDegree z.denom, reflect z.denom.natDegree z.num, ?_, ?_⟩
  · rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
    have h1 : z.denom.leadingCoeff = 1 := (RatFunc.monic_denom z).leadingCoeff
    rw [Polynomial.leadingCoeff] at h1
    rw [h1]
    exact one_ne_zero
  · have h1 := eval₂_reflect_mul_pow (algebraMap Fq (RatFunc Fq)) RatFunc.X _ z.denom le_rfl
    have h2 := eval₂_reflect_mul_pow (algebraMap Fq (RatFunc Fq)) RatFunc.X _ z.num hle
    rw [invOf_eq_inv] at h1 h2
    have hX : (RatFunc.X : RatFunc Fq) ^ z.denom.natDegree ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    apply mul_right_cancel₀ hX
    rw [evI_apply, evI_apply, mul_assoc, h1, h2, eval₂_X_eq, eval₂_X_eq]
    have hd : algebraMap Fq[X] (RatFunc Fq) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero z)
    exact ((div_eq_iff hd).1 (RatFunc.num_div_denom z)).symm

end Oinf

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_BS =====
section

/-!
# S4-EtPi1Geo, part (2): `𝔽_q(T)` has one geometric point over `∞`

For `F = 𝔽_q(T)` the residue field of `R_∞` at `∞` is `𝔽_q` (`exists_sub_mem_span_piInf`), so every `r ∈ R_∞` has
the constant residue `a ∈ 𝔽_q` at every boundary prime (`hres_inf`); `exists_pi1geo_smul` (S4-CP4a) then makes any
two boundary primes `π₁^geo`-conjugate: **`bdryS_subsingleton`**, and with `nonempty_bdryS` the boundary type
`BdryS` of `bdryInf` is a singleton.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open Polynomial Places CurveCoh CP4a
open scoped Pointwise

variable (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq (RatFunc Fq)] {p e : ℕ} [Fact p.Prime]
  [CharP (RatFunc Fq) p] (hq : Fintype.card Fq = p ^ e) (he : 0 < e)

omit [Fintype Fq] in
theorem mem_Oinf_of_rinf (r : Rinf Fq (RatFunc Fq)) : (r : RatFunc Fq) ∈ Oinf Fq := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 r.2
  rw [← hy]
  exact y.2

set_option synthInstance.maxHeartbeats 200000 in
include hq in
theorem const_rinf_mem (a : Fq) :
    algebraMap (Rinf Fq (RatFunc Fq)) (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))
      (algebraMap Fq _ a) ∈ constSub (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)) p e := by
  rw [mem_constSub]
  refine ⟨1, one_pos, ?_⟩
  show (algebraMap (Rinf Fq (RatFunc Fq)) (maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq))
    (algebraMap Fq _ a)) ^ (p ^ e) ^ 1 = _
  rw [← algebraMap_Fq_maxUnram, pow_one, ← map_pow, ← hq, FiniteField.pow_card]
  exact algebraMap_Fq_maxUnram a

set_option synthInstance.maxHeartbeats 200000 in
/-- At every boundary prime, `r - a ∈ Q` for the residue `a ∈ 𝔽_q` of `r` at `∞`. -/
theorem sub_const_mem (r : Oinf Fq) (a : Fq) (ha : r - algebraMap Fq (Oinf Fq) a ∈ Ideal.span {piInf Fq})
    (Q0 : Ideal (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))))
    (hQ0 : IsBdryPrime (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)) Q0) :
    algebraMap (Rinf Fq (RatFunc Fq)) _ (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) r) -
      algebraMap (Rinf Fq (RatFunc Fq)) _ (algebraMap Fq (Rinf Fq (RatFunc Fq)) a) ∈ Q0 := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ha
  have hpi := Ideal.mem_comap.1 (piInf_mem Q0 hQ0)
  rw [IsScalarTower.algebraMap_apply Fq (Oinf Fq) (Rinf Fq (RatFunc Fq)) a]
  have e : algebraMap (Rinf Fq (RatFunc Fq)) (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))
        (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) r) -
      algebraMap (Rinf Fq (RatFunc Fq)) (proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq)))
        (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) (algebraMap Fq (Oinf Fq) a)) =
      algebraMap (Rinf Fq (RatFunc Fq)) _ (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) w) *
        algebraMap (Rinf Fq (RatFunc Fq)) _ (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq)) (piInf Fq)) := by
    rw [← map_mul, ← map_mul, hw, map_sub, map_sub]
  rw [e]
  exact Q0.mul_mem_left _ hpi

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

/-- Polynomials with nonzero constant term. -/
def M0 (k : Type) [Field k] : Submonoid (Polynomial k) where
  carrier := {P | P.coeff 0 ≠ 0}
  mul_mem' {a b} ha hb := by
    show (a * b).coeff 0 ≠ 0
    rw [Polynomial.mul_coeff_zero]
    exact mul_ne_zero ha hb
  one_mem' := by simp

theorem mem_M0 {k : Type} [Field k] {P : Polynomial k} : P ∈ M0 k ↔ P.coeff 0 ≠ 0 := Iff.rfl

variable (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)]

/-- Evaluation at `π_∞ = 1/T` into `O_∞`. -/
def evO : Fq[X] →+* Oinf Fq := eval₂RingHom (algebraMap Fq (Oinf Fq)) (piInf Fq)

theorem coe_evO (s : Fq[X]) : ((evO Fq s : Oinf Fq) : RatFunc Fq) = evI Fq s := by
  have h : (Oinf Fq).subtype.comp (evO Fq) = evI Fq := by
    apply Polynomial.ringHom_ext
    · intro a
      show ((eval₂ (algebraMap Fq (Oinf Fq)) (piInf Fq) (C a) : Oinf Fq) : RatFunc Fq) =
        eval₂ (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹ (C a)
      rw [eval₂_C, eval₂_C]
      rfl
    · show ((eval₂ (algebraMap Fq (Oinf Fq)) (piInf Fq) X : Oinf Fq) : RatFunc Fq) =
        eval₂ (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹ X
      rw [eval₂_X, eval₂_X, coe_piInf, one_div]
  exact RingHom.congr_fun h s

/-- `𝔽_q[u] → R_∞`, `u ↦ 1/T`. -/
def phiR : Fq[X] →+* Rinf Fq (RatFunc Fq) := (algebraMap (Oinf Fq) (Rinf Fq (RatFunc Fq))).comp (evO Fq)

theorem coe_phiR (s : Fq[X]) : ((phiR Fq s : Rinf Fq (RatFunc Fq)) : RatFunc Fq) = evI Fq s := coe_evO Fq s

omit [DecidableEq (RatFunc Fq)] in
theorem evI_injective : Function.Injective (evI Fq) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  letI : Invertible ((RatFunc.X : RatFunc Fq)⁻¹) := invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have h := eval₂_reflect_mul_pow (algebraMap Fq (RatFunc Fq)) (RatFunc.X)⁻¹ s.natDegree s le_rfl
  rw [invOf_eq_inv, inv_inv, eval₂_X_eq, ← evI_apply, hs] at h
  have h2 : algebraMap Fq[X] (RatFunc Fq) (reflect s.natDegree s) = 0 := by
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
  exact reflect_eq_zero_iff.1 ((map_eq_zero_iff _ (IsFractionRing.injective Fq[X] (RatFunc Fq))).1 h2)

theorem phiR_injective : Function.Injective (phiR Fq) := fun a b h =>
  evI_injective Fq (by rw [← coe_phiR, ← coe_phiR, h])

theorem hsurj_phiR (a : Rinf Fq (RatFunc Fq)) : ∃ s ∈ M0 Fq, ∃ x : Fq[X], phiR Fq s * a = phiR Fq x := by
  obtain ⟨s, n, hs, h⟩ := exists_den_Oinf Fq (a : RatFunc Fq) (mem_Oinf_of_rinf Fq a)
  refine ⟨s, hs, n, Subtype.ext ?_⟩
  show (phiR Fq s : RatFunc Fq) * a = phiR Fq n
  rw [coe_phiR, coe_phiR, mul_comm]
  exact h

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.PushBC RamanujanPetersson.EtCompact.GenPt Polynomial CurveCoh Places

attribute [local instance] GenBr.genAlg GenBr.genAlgSep GenBr.genTower

/-- The `𝔽_q`-pro-chart at `∞`. -/
abbrev BInf (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] : Type :=
  proChart (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Rinf Fq (RatFunc Fq))

variable {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsDomain A] (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] (j : Spec (CommRingCat.of A) ⟶ P1 k) [IsOpenImmersion j] [Algebra (Polynomial k) (GenBr.genField A)] [Algebra (Polynomial k) K] [Algebra (Polynomial k) (maxUnram A K)] [IsScalarTower (Polynomial k) K (maxUnram A K)] [Algebra (Polynomial k) (SeparableClosure (GenBr.genField A))] [IsScalarTower (Polynomial k) K (SeparableClosure (GenBr.genField A))] [IsScalarTower (Polynomial k) (GenBr.genField A) (SeparableClosure (GenBr.genField A))] (Fq : Type) [Field Fq] [DecidableEq (RatFunc Fq)] [Algebra Fq k]

/-- The denominators `S = {s ∈ k[X] : s(0) ≠ 0}` in the `K`-pro-chart. -/
abbrev SmInf : Submonoid (proChart A K (Polynomial k)) :=
  (M0 k).map (algebraMap (Polynomial k) (proChart A K (Polynomial k)))

end RamanujanPetersson.EtPi1Geo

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

theorem pow_pow_mul_eq_self {L : Type} [Monoid L] {x : L} {q n : ℕ} (h : x ^ q ^ n = x) (k : ℕ) :
    x ^ q ^ (n * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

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

variable {B B' : Type} [CommRing B] [CommRing B']

theorem eval_mem_of_coeff_mem (I : Ideal B) (g : B[X]) (h : ∀ n, g.coeff n ∈ I) (z : B) : g.eval z ∈ I := by
  rw [eval_eq_sum, sum_def]
  exact I.sum_mem fun n _ => I.mul_mem_right _ (h n)

/-- `τ (f(z)) - f(z) ∈ Q` when `τ` fixes `z` and acts on the coefficients (through `ι'`) by an inertia element. -/
theorem sub_mem_of_eval_map (ι' : B' →+* B) (τ : B →+* B) (s : B' →+* B') (hcomm : ∀ b, τ (ι' b) = ι' (s b))
    (Q : Ideal B) (hs : ∀ b, ι' (s b - b) ∈ Q) (f : B'[X]) (z : B) (hz : τ z = z) :
    τ ((f.map ι').eval z) - (f.map ι').eval z ∈ Q := by
  have h1 : τ.comp ι' = ι'.comp s := RingHom.ext hcomm
  rw [eval_map, hom_eval₂, h1, hz, ← eval₂_map, ← eval₂_sub, ← eval_map]
  refine eval_mem_of_coeff_mem Q _ (fun n => ?_) z
  rw [coeff_map, coeff_sub, coeff_map]
  exact hs _

end Eval

end

end EtPi1Geo
end RamanujanPetersson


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

theorem isIntegral_of_pow_eq_self {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ} (hn : 0 < n)
    {ζ : S} (hζ : ζ ^ p ^ n = ζ) : IsIntegral R ζ := by
  have h1 : 1 < p ^ n := Nat.one_lt_pow hn.ne' hp.out.one_lt
  refine ⟨X ^ p ^ n - X, monic_X_pow_sub (lt_of_le_of_lt degree_X_le (by exact_mod_cast h1)), ?_⟩
  rw [eval₂_sub, eval₂_X_pow, eval₂_X, hζ, sub_self]

theorem discr_pow_eq_self {ζ : Ω} {n : ℕ} (hζ : ζ ^ p ^ n = ζ) (hi : IsIntegral L' ζ)
    [Algebra.IsSeparable L' L'⟮ζ⟯] :
    Algebra.discr L' (adjoin.powerBasis hi).basis ^ p ^ n = Algebra.discr L' (adjoin.powerBasis hi).basis := by
  set pb := adjoin.powerBasis hi
  have : CharP (AlgebraicClosure L') p := charP_of_injective_algebraMap (algebraMap L' _).injective p
  have : FiniteDimensional L' L'⟮ζ⟯ := adjoin.finiteDimensional hi
  have hc : Fintype.card (L'⟮ζ⟯ →ₐ[L'] AlgebraicClosure L') = pb.dim := by
    rw [AlgHom.card, pb.finrank]
  let e : Fin pb.dim ≃ (L'⟮ζ⟯ →ₐ[L'] AlgebraicClosure L') := (Fintype.equivFinOfCardEq hc).symm
  have hd := Algebra.discr_powerBasis_eq_prod L' (AlgebraicClosure L') pb e
  have hg : pb.gen ^ p ^ n = pb.gen := by
    apply Subtype.ext
    rw [adjoin.powerBasis_gen]
    simpa using hζ
  have hfix : ∀ i, iterateFrobenius (AlgebraicClosure L') p n (e i pb.gen) = e i pb.gen := fun i => by
    rw [iterateFrobenius_def, ← map_pow, hg]
  apply (algebraMap L' (AlgebraicClosure L')).injective
  rw [map_pow, ← iterateFrobenius_def (R := AlgebraicClosure L') p n, hd, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, map_sub, hfix, hfix]

end Disc

end

end EtPi1Geo
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtPi1Geo_DescH =====
section

/-!
# S4-EtPi1Geo, G3a (DescH): helpers for the descent of unramified extensions

`F = Frac A'` of characteristic `p`, `FK ⊇ F` generated by constants, `FK` acting on `F̄ = AlgebraicClosure F`.
**`mem_maxUnram_of_unrIn_const`**: every finite Galois `L/FK` inside `F̄`, unramified over `A'`, lies in
`maxUnram A' F`. (Primitive element `α`; finitely many coefficients in `F⟮ζ⟯`, `ζ` constant; `L' = E⟮α⟯` over
`E = F⟮ζ⟯` is Galois; an inertia element `σ` of `L'/E` extends to `τ ∈ Gal(L/FK)`, which is inertial because
adjoining a constant does not enlarge integral closures (G1); so `τ = 1`, `σ = 1`.)
-/

set_option autoImplicit false

namespace RamanujanPetersson
namespace EtPi1Geo

open Polynomial IntermediateField CurveCoh GalCover Lefschetz

noncomputable section

section Helpers

variable {K W : Type} [Field K] [Field W] [Algebra K W]

theorem exists_eq_adjoin_simple (L : IntermediateField K W) [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ α : W, L = K⟮α⟯ := by
  obtain ⟨α₀, h⟩ := Field.exists_primitive_element K L
  refine ⟨(α₀ : W), ?_⟩
  have h1 : (K⟮α₀⟯).map L.val = K⟮L.val α₀⟯ := by rw [adjoin_map, Set.image_singleton]
  rw [h, ← AlgHom.fieldRange_eq_map, fieldRange_val] at h1
  exact h1

theorem exists_aeval_eq {α : W} (hα : IsIntegral K α) {y : W} (hy : y ∈ K⟮α⟯) : ∃ h : K[X], aeval α h = y := by
  rw [← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hα.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  exact (AlgHom.mem_range _).1 hy

theorem aeval_mem_of_coeffs {σ : Type} [SetLike σ W] [SubsemiringClass σ W] (S : σ) {α : W} (hα : α ∈ S)
    (h : K[X]) (hc : ∀ c ∈ h.coeffs, algebraMap K W c ∈ S) : aeval α h ∈ S := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  by_cases hi : h.coeff i = 0
  · rw [hi, map_zero, zero_mul]; exact zero_mem S
  · exact mul_mem (hc _ (coeff_mem_coeffs hi)) (pow_mem hα i)

theorem exists_map_eq {F' : Type} [Field F'] [Algebra F' W] (E : IntermediateField F' W) (h : K[X])
    (hc : ∀ c ∈ h.coeffs, algebraMap K W c ∈ E) :
    ∃ h' : Polynomial E, h'.map (algebraMap E W) = h.map (algebraMap K W) := by
  have hl : h.map (algebraMap K W) ∈ lifts (algebraMap E W) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ?_
    rw [coeff_map]
    by_cases hn : h.coeff n = 0
    · rw [hn, map_zero]; exact ⟨0, map_zero _⟩
    · exact ⟨⟨_, hc _ (coeff_mem_coeffs hn)⟩, rfl⟩
  exact (mem_lifts _).1 hl

theorem algebraMap_mem_adjoin {F' : Type} [Field F'] [Algebra F' K] [Algebra F' W] [IsScalarTower F' K W]
    {ζ c : K} (hc : c ∈ F'⟮ζ⟯) : algebraMap K W c ∈ F'⟮algebraMap K W ζ⟯ := by
  have h1 : (F'⟮ζ⟯).map (IsScalarTower.toAlgHom F' K W) = F'⟮algebraMap K W ζ⟯ := by
    rw [adjoin_map, Set.image_singleton]; rfl
  rw [← h1]
  exact ⟨c, hc, rfl⟩

theorem isIntegral_coe_iff {R : Type} [CommRing R] [Algebra R K] [Algebra R W] [IsScalarTower R K W]
    (S : IntermediateField K W) (x : S) : IsIntegral R x ↔ IsIntegral R (x : W) :=
  (isIntegral_algHom_iff (S.val.restrictScalars R) S.val.toRingHom.injective).symm

end Helpers

end

end EtPi1Geo
end RamanujanPetersson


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

theorem isIntegral_of_algebraMap_comp {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] (h : ∀ r, algebraMap S T (algebraMap R S r) = algebraMap R T r) {x : T}
    (hx : IsIntegral R x) : IsIntegral S x := by
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r => (h r).symm
  exact hx.tower_top

section Descent

variable (p : ℕ) [hp : Fact p.Prime] (A' F FK : Type) [CommRing A'] [IsDomain A'] [Field F] [Algebra A' F]
  [IsFractionRing A' F] [CharP F p] [Field FK] [Algebra F FK] [Algebra A' FK] [IsScalarTower A' F FK]
  [Algebra FK (AlgebraicClosure F)] [IsScalarTower F FK (AlgebraicClosure F)]

instance isScalarTower_A'_FK : IsScalarTower A' FK (AlgebraicClosure F) :=
  IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A' F FK a, ← IsScalarTower.algebraMap_apply F FK (AlgebraicClosure F),
      IsScalarTower.algebraMap_apply A' F (AlgebraicClosure F) a]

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

/-- The chosen `F`-embedding `FK → F̄`. -/
def phiFK : FK →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift

/-- `F̄` as an `FK`-algebra through `phiFK` (not an instance). -/
def algFK : Algebra FK (AlgebraicClosure F) := (phiFK F FK).toRingHom.toAlgebra

theorem towerFK : @IsScalarTower F FK (AlgebraicClosure F) _ (algFK F FK).toSMul _ := by
  letI := algFK F FK
  exact IsScalarTower.of_algebraMap_eq fun c => ((phiFK F FK).commutes c).symm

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

theorem charP_k (Fq k : Type) [Field Fq] [Field k] [Algebra Fq k] (p : ℕ) [CharP Fq p] : CharP k p :=
  charP_of_injective_algebraMap (algebraMap Fq k).injective p

theorem charP_RF (Fq : Type) [Field Fq] (p : ℕ) [CharP Fq p] : CharP (RatFunc Fq) p :=
  charP_of_injective_algebraMap (algebraMap Fq (RatFunc Fq)).injective p

section A1

variable (Fq k FK : Type) [Field Fq] [Field k] [Algebra Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- `𝔽_q[X] → k[X]` coefficientwise (local use only). -/
abbrev algPK : Algebra Fq[X] k[X] := (mapRingHom (algebraMap Fq k)).toAlgebra

/-- `𝔽_q[X] → FK` through `k[X]` (local use only). -/
abbrev algPF : Algebra Fq[X] FK := ((algebraMap k[X] FK).comp (mapRingHom (algebraMap Fq k))).toAlgebra

theorem injective_PF : Function.Injective ((algebraMap k[X] FK).comp (mapRingHom (algebraMap Fq k))) :=
  (IsFractionRing.injective k[X] FK).comp (map_injective _ (algebraMap Fq k).injective)

/-- `𝔽_q(X) → FK` (local use only). -/
abbrev algRF : Algebra (RatFunc Fq) FK :=
  (IsFractionRing.lift (K := RatFunc Fq) (injective_PF Fq k FK)).toAlgebra

/-- `k → FK` (local use only). -/
abbrev algKF : Algebra k FK := ((algebraMap k[X] FK).comp C).toAlgebra

theorem tower_PRF : letI := algRF Fq k FK; letI := algPF Fq k FK; IsScalarTower Fq[X] (RatFunc Fq) FK := by
  letI := algRF Fq k FK; letI := algPF Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap _ a).symm

omit [IsFractionRing k[X] FK] in
theorem tower_PKF : letI := algPK Fq k; letI := algPF Fq k FK; IsScalarTower Fq[X] k[X] FK := by
  letI := algPK Fq k; letI := algPF Fq k FK
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem algRF_X : letI := algRF Fq k FK
    algebraMap (RatFunc Fq) FK RatFunc.X = algebraMap k[X] FK X := by
  letI := algRF Fq k FK
  show IsFractionRing.lift (K := RatFunc Fq) (injective_PF Fq k FK) RatFunc.X = _
  rw [← RatFunc.algebraMap_X, IsFractionRing.lift_algebraMap, RingHom.comp_apply, coe_mapRingHom, map_X]

variable (p : ℕ) [Fact p.Prime] [Finite Fq] [CharP Fq p]

omit [Fact p.Prime] in
theorem isConst_A1 [Algebra.IsAlgebraic Fq k] (c : k) : IsConst p c :=
  haveI := charP_k Fq k p
  isConst_of_isIntegral p (Fq := Fq) (Algebra.IsAlgebraic.isAlgebraic c).isIntegral

include p in
theorem isIntegral_A1 [Algebra.IsAlgebraic Fq k] : letI := algPK Fq k; Algebra.IsIntegral Fq[X] k[X] :=
  isIntegral_polyMap p (isConst_A1 Fq k p)

omit [IsFractionRing k[X] FK] in
theorem hcl_A1 [IsAlgClosed k] :
    ∀ x : AlgebraicClosure FK, IsConst p x → ∃ c : FK, algebraMap FK _ c = x :=
  letI := algKF k FK
  hcl_of_isAlgClosed p FK k

omit [Fact p.Prime] [Finite Fq] in
theorem hq_A1 [Fintype Fq] : ∃ e, 0 < e ∧ Fintype.card Fq = p ^ e := by
  obtain ⟨n, -, hn⟩ := FiniteField.card Fq p
  exact ⟨n, n.pos, hn⟩

end A1

section CmpA1

end CmpA1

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.Lefschetz Polynomial CurveCoh Places

section Asm1

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

omit [DecidableEq (RatFunc Fq)] in
/-- `K_U(𝔽_q[X]) = K_U(R_fin)`. -/
theorem hU : maxUnram Fq[X] (RatFunc Fq) = maxUnram (Rfin Fq (RatFunc Fq)) (RatFunc Fq) :=
  (maxUnram_rfin Fq (RatFunc Fq)).symm

end Asm1

end RamanujanPetersson.EtPi1Geo

end


end

-- ===== S4.Def_RP_EtPi1Geo_Asm2 =====
section

/-!
# S4-EtPi1Geo, part (2): the transport data for `A¹` at `∞`

**`cmpR : π₁(k[X], FK) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))`** (`cmpA1` and `geoCongr`), `phiG = subtype ∘ cmpR`
(`= rA1`), `eTop : ⊤ ≃ₜ* π₁^geo(R_fin)`, the boundary bijection **`bdA1 : Bd (chartA1 k) ≃ BdryS`** (one point
`∞` on each side), the inertia matching **`hI_A1`** (`inertP1 FK (chartA1 k) ∞` against `I(primeA1)` along
`phiG`) and the conjugation data **`gamInf`**, **`hJ_A1`** from `I(primeA1)` to the inertia family of `bdryInf`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.Lefschetz RamanujanPetersson.CP4a Polynomial CurveCoh Places

section GenConj

variable {A K R0 : Type} [CommRing A] [Field K] [Algebra A K] [CommRing R0] [Algebra R0 K]
  [Algebra R0 (maxUnram A K)] [IsScalarTower R0 K (maxUnram A K)]

/-- **Conjugating an inertia family**: if `Q = γ_s⁻¹ • P_s` then `g ∈ I(P_s) ↔ γ_s⁻¹ g γ_s ∈ I(Q)`. -/
theorem hJ_of {S : Type} (Γ : Subgroup (Pi1 A K)) (P : S → Ideal (proChart A K R0))
    (Q : Ideal (proChart A K R0)) (γ : S → Γ) (hγ : ∀ s, Q = ((γ s : Pi1 A K))⁻¹ • P s) (s : S) (g : Γ) :
    (g : Pi1 A K) ∈ (P s).inertia (Pi1 A K) ↔
      (((γ s)⁻¹ * g * γ s : Γ) : Pi1 A K) ∈ Q.inertia (Pi1 A K) := by
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  constructor
  · intro h
    have h' := CurveCoh.conj_mem_inertia_smul A K R0 ((γ s : Pi1 A K))⁻¹ h
    rwa [inv_inv, ← hγ s] at h'
  · intro h
    have h' := CurveCoh.inv_conj_mem_inertia A K R0 (hγ s) h
    rw [inv_inv] at h'
    convert h' using 1
    group

end GenConj

section Asm2

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

/-- `π₁^geo(𝔽_q[X], 𝔽_q(T)) ≃ₜ* π₁^geo(R_fin, 𝔽_q(T))` (`pi1Congr` restricted). -/
def geoCongr : pi1geo Fq[X] (RatFunc Fq) (Fintype.card Fq) ≃ₜ*
    pi1geo (Rfin Fq (RatFunc Fq)) (RatFunc Fq) (Fintype.card Fq) where
  toFun g := ⟨pi1Congr (hU Fq) (g : Pi1 Fq[X] (RatFunc Fq)),
    (pi1Congr_mem_pi1geo_iff (hU Fq) _ (g : Pi1 Fq[X] (RatFunc Fq))).2 g.2⟩
  invFun g := ⟨(pi1Congr (hU Fq)).symm (g : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)),
    (pi1Congr_mem_pi1geo_iff (hU Fq) _ _).1 (by rw [ContinuousMulEquiv.apply_symm_apply]; exact g.2)⟩
  left_inv g := Subtype.ext ((pi1Congr (hU Fq)).symm_apply_apply (g : Pi1 Fq[X] (RatFunc Fq)))
  right_inv g := Subtype.ext ((pi1Congr (hU Fq)).apply_symm_apply (g : Pi1 (Rfin Fq (RatFunc Fq)) (RatFunc Fq)))
  map_mul' a b := Subtype.ext (map_mul (pi1Congr (hU Fq)) (a : Pi1 Fq[X] (RatFunc Fq)) b)
  continuous_toFun := ((pi1Congr (hU Fq)).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((pi1Congr (hU Fq)).symm.continuous.comp continuous_subtype_val).subtype_mk _

omit [IsAlgClosed k] in
theorem infPt_notMem : P1.infPt k ∉ Set.range (chartA1 k) := fun h =>
  ((P1.mem_range_chartA1_iff k (P1.infPt k)).1 h) rfl

end Asm2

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W Polynomial

section Psi

end Psi

section Tame

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [DecidableEq (RatFunc Fq)]
  [Field k] [IsAlgClosed k] [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK]
  [IsFractionRing k[X] FK]

theorem cast_pow_ne_zero_RF {l : ℕ} (hl : l.Prime) (hlp : l ≠ p) (a : ℕ) :
    (((l ^ a : ℕ) : ℕ) : RatFunc Fq) ≠ 0 := by
  have : CharP (RatFunc Fq) p := EtPi1Geo.charP_RF Fq p
  rw [Nat.cast_pow]
  refine pow_ne_zero _ fun h => hlp ?_
  rw [CharP.cast_eq_zero_iff (RatFunc Fq) p] at h
  exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hl).1 h).symm

end Tame

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_InfS =====
section

/-!
# S4-EtH2-C phase T (InfS): tame vanishing for cocycles on a subgroup, and descent along a quotient

* **`z1_eq_zero_of_tame`**: `G` profinite, `c ∈ Z1 ρ I` (locally constant cocycle on the subgroup `I`), `ρ` with open
  kernel, `P ≤ I` pro-(unit in `Λ`). If `ρ n = 1` and every open normal `V` contains `n ^ u · π⁻¹` for a unit `u` and
  `π ∈ P`, then `c n = 0`.
* **`exists_desc`**: `I ≤ G` closed (`G` compact), `ψ : G →* H` continuous (`H` T2), `c : I → M` locally constant and
  constant on the fibres of `ψ`: it descends to a locally constant `c̄` on `I.map ψ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Van

end Van

section Desc

variable {G H M : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H] [TopologicalSpace H]
  [T2Space H]

/-- **Descent of locally constant functions** along a continuous homomorphism, from a closed subgroup. -/
theorem exists_desc (I : Subgroup G) (hI : IsClosed (I : Set G)) (ψ : G →* H) (hψ : Continuous ψ)
    {c : I → M} (hcl : IsLocallyConstant c) (hfib : ∀ σ τ : I, ψ σ = ψ τ → c σ = c τ) :
    ∃ cb : I.map ψ → M, IsLocallyConstant cb ∧ ∀ σ : I, cb ⟨ψ σ, Subgroup.mem_map_of_mem ψ σ.2⟩ = c σ := by
  have hpre : ∀ τ : I.map ψ, ∃ σ : I, ψ σ = τ := fun τ => by
    obtain ⟨σ, hσ, he⟩ := Subgroup.mem_map.1 τ.2
    exact ⟨⟨σ, hσ⟩, he⟩
  let cb : I.map ψ → M := fun τ => c (hpre τ).choose
  have hcb : ∀ σ : I, cb ⟨ψ σ, Subgroup.mem_map_of_mem ψ σ.2⟩ = c σ := fun σ =>
    hfib _ _ (hpre ⟨ψ σ, Subgroup.mem_map_of_mem ψ σ.2⟩).choose_spec
  refine ⟨cb, ?_, hcb⟩
  have : CompactSpace I := isCompact_iff_compactSpace.1 hI.isCompact
  let f : I → I.map ψ := fun σ => ⟨ψ σ, Subgroup.mem_map_of_mem ψ σ.2⟩
  have hf : Continuous f := (hψ.comp continuous_subtype_val).subtype_mk _
  have hfs : Function.Surjective f := fun τ => ⟨(hpre τ).choose, Subtype.ext (hpre τ).choose_spec⟩
  have hfib' : ∀ m : M, cb ⁻¹' {m} = f '' (c ⁻¹' {m}) := by
    intro m
    ext τ
    obtain ⟨σ, rfl⟩ := hfs τ
    constructor
    · intro h
      refine ⟨σ, ?_, rfl⟩
      have h' : cb (f σ) = m := h
      rw [show cb (f σ) = c σ from hcb σ] at h'
      exact h'
    · rintro ⟨σ', h', he⟩
      show cb (f σ) = m
      rw [← he, show cb (f σ') = c σ' from hcb σ']
      exact h'
  have hcl' : ∀ m : M, IsClosed (cb ⁻¹' {m}) := fun m => by
    rw [hfib' m]
    exact ((hcl.isClosed_fiber m).isCompact.image hf).isClosed
  have hfin : (Set.range cb).Finite := by
    have h1 : Set.range cb ⊆ Set.range c := by
      rintro _ ⟨τ, rfl⟩
      exact ⟨_, rfl⟩
    exact (hcl.range_finite).subset h1
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro m
  have hcomp : (cb ⁻¹' {m})ᶜ = ⋃ m' ∈ (Set.range cb) \ {m}, cb ⁻¹' {m'} := by
    ext τ
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_sdiff,
      Set.mem_range, exists_prop]
    constructor
    · intro h
      exact ⟨cb τ, ⟨⟨τ, rfl⟩, h⟩, rfl⟩
    · rintro ⟨m', ⟨-, hm'⟩, h⟩
      rw [h]
      exact hm'
  rw [← isClosed_compl_iff, hcomp]
  exact (hfin.sdiff).isClosed_biUnion fun m' _ => hcl' m'

end Desc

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

section Gen

variable {Λ : Type} [CommRing Λ] {Γ : Type} [Group Γ] {M : Type} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ Γ M)

/-- `ρ g` as a linear equivalence. -/
def repEquiv (g : Γ) : M ≃ₗ[Λ] M :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (by
      ext m
      show ρ g (ρ g⁻¹ m) = m
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply])
    (by
      ext m
      show ρ g⁻¹ (ρ g m) = m
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])

theorem repEquiv_apply (g : Γ) (m : M) : repEquiv ρ g m = ρ g m := rfl

end Gen

variable (k : Type) [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
theorem PP_tInf_comap :
    (GenPt.PP k[X] (tInf k)).comap (algebraMap k[X] (integralClosure k[X] (GenPt.genS k[X]).Ω)) =
      (tInf k).asIdeal := by
  ext a
  rw [Ideal.mem_comap, ← Ideal.mem_comap, ← GenPt.PP_ker, RingHom.mem_ker, EtPi1Geo.chi_eq_zero_iff]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Fin1 =====
section

/-!
# S4-EtH2-C (F7, generic part): cocycles on cyclic-by-`K` groups and on pro-(unit) subgroups

* `zeroSub`: the zero set of a cocycle `c ∈ Z1 ρ I` is a subgroup of `I`;
* **`z1_eq_zero_of_gen`**: if `I ⧸ K` is generated by the class of `g`, a cocycle vanishing on `K` and at `g` is `0`;
* **`exists_cobdry_pro`**: (`G` profinite) a locally constant cocycle on `I` is a coboundary on every pro-(unit in `Λ`)
  subgroup `P ≤ I`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh

variable {Λ : Type} [CommRing Λ] {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M]
  [Module Λ M] (ρ : Representation Λ G M)

/-- The zero set of a cocycle is a subgroup. -/
def zeroSub (I : Subgroup G) {c : I → M} (hc : c ∈ Z1 ρ I) : Subgroup I where
  carrier := {x | c x = 0}
  one_mem' := Z1_one ρ I hc
  mul_mem' := fun {a b} ha hb => by
    have ha' : c a = 0 := ha
    have hb' : c b = 0 := hb
    show c (a * b) = 0
    rw [((mem_Z1 ρ I c).1 hc).2, ha', hb', map_zero, add_zero]
  inv_mem' := fun {a} ha => by
    have ha' : c a = 0 := ha
    show c a⁻¹ = 0
    have h := ((mem_Z1 ρ I c).1 hc).2 a a⁻¹
    rw [mul_inv_cancel, Z1_one ρ I hc, ha', zero_add] at h
    have h2 := congrArg (ρ ((a : G)⁻¹)) h
    rw [map_zero, ρ.inv_self_apply] at h2
    exact h2.symm

theorem mem_zeroSub (I : Subgroup G) {c : I → M} (hc : c ∈ Z1 ρ I) (x : I) :
    x ∈ zeroSub ρ I hc ↔ c x = 0 := Iff.rfl

/-- A cocycle vanishing on `K` and at a generator of `I ⧸ K` vanishes. -/
theorem z1_eq_zero_of_gen (I : Subgroup G) {c : I → M} (hc : c ∈ Z1 ρ I) (K : Subgroup I) [K.Normal] (g : I)
    (hg : ∀ x : I ⧸ K, x ∈ Subgroup.zpowers (QuotientGroup.mk g : I ⧸ K))
    (hK : ∀ x ∈ K, c x = 0) (hcg : c g = 0) (x : I) : c x = 0 := by
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg (QuotientGroup.mk x))
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
  have hZ : g ^ n ∈ zeroSub ρ I hc := (zeroSub ρ I hc).zpow_mem hcg n
  have hx : x = g ^ n * ((g ^ n)⁻¹ * x) := (mul_inv_cancel_left _ _).symm
  have h : x ∈ zeroSub ρ I hc := by
    rw [hx]
    exact (zeroSub ρ I hc).mul_mem hZ (hK _ hn)
  exact h

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Pro-(unit) coboundary**: a cocycle on `I` is a coboundary on every pro-(unit in `Λ`) subgroup `P ≤ I`. -/
theorem exists_cobdry_pro (I : Subgroup G) {c : I → M} (hc : c ∈ Z1 ρ I) (P : Subgroup G) (hPI : P ≤ I)
    (hP : ProUnit Λ P) : ∃ m : M, ∀ (π : G) (hπ : π ∈ P), c ⟨π, hPI hπ⟩ = ρ π m - m := by
  obtain ⟨hcl, hcc⟩ := hc
  have hcoc : IsCocycle (ρ.comp I.subtype) c := hcc
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hcl.isOpen_fiber 0)
  have h1U : (1 : G) ∈ U := by
    have h : (1 : I) ∈ (Subtype.val ⁻¹' U : Set I) := by
      rw [hUe]
      exact hcoc.map_one
    exact h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
  have hcV : ∀ x : I, (x : G) ∈ V → c x = 0 := fun x hx => by
    have h : x ∈ (Subtype.val ⁻¹' U : Set I) := hV hx
    rw [hUe] at h
    exact h
  have hcP : IsCocycle (ρ.comp P.subtype) (fun π : P => c ⟨π, hPI π.2⟩) :=
    fun a b => hcoc ⟨a, hPI a.2⟩ ⟨b, hPI b.2⟩
  have hd : IsUnit ((((V.toSubgroup.subgroupOf P).subgroupOf ⊤).index : ℕ) : Λ) := by
    show IsUnit ((((V.toSubgroup.subgroupOf P).relIndex ⊤ : ℕ)) : Λ)
    rw [Subgroup.relIndex_top_right]
    exact hP V.toSubgroup V.isOpen' V.isNormal'
  obtain ⟨m, hm⟩ := exists_cobdry_on ⊤ (V.toSubgroup.subgroupOf P) hd hcP
    (fun n hn => hcV ⟨n, hPI n.2⟩ (Subgroup.mem_subgroupOf.1 hn))
  exact ⟨m, fun π hπ => hm ⟨π, hπ⟩ (Subgroup.mem_top _)⟩

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtPi1Geo_HTr =====
section

/-!
# S4-EtPi1Geo, part (2): transport of `H⁰`, `H¹_c`, `H²_c` along an isomorphism of geometric groups

For `φ : G' →* G`, subgroups `Γ' ≤ G'`, `Γ ≤ G`, a topological isomorphism `e : Γ' ≃ₜ* Γ` with `e g = φ g`, an index
bijection `σ : S' ≃ S` and inertia families with `g ∈ I' s' ↔ φ g ∈ I (σ s')` on `Γ'`: **`h0Tr`**, **`h1cTr`**,
**`h2cTr`** identify the cohomology of `ρ ∘ φ` on `(Γ', I')` with that of `ρ` on `(Γ, I)`, Λ-linearly; `h1cTr_mk`
gives it on cocycles and `h0Tr_mapH0`, `h1cTr_mapH1c` give the naturality in `ρ`.
-/

set_option autoImplicit false

noncomputable section

namespace RamanujanPetersson.EtPi1Geo

open CurveCoh

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)

include he in
theorem h0_eq : H0 (ρ.comp φ) Γ' = H0 ρ Γ := by
  ext m
  rw [mem_H0, mem_H0]
  constructor
  · intro h g
    have h1 := h (e.symm g)
    rwa [MonoidHom.comp_apply, ← he, ContinuousMulEquiv.apply_symm_apply] at h1
  · intro h g
    rw [MonoidHom.comp_apply, ← he]
    exact h (e g)

/-- **`H⁰` transport.** -/
def h0Tr : H0 (ρ.comp φ) Γ' ≃ₗ[k] H0 ρ Γ := LinearEquiv.ofEq _ _ (h0_eq ρ φ e he)

theorem coe_h0Tr (m : H0 (ρ.comp φ) Γ') : (h0Tr ρ φ e he m : M) = m := rfl

include he in
theorem coinvKer_eq : Representation.Coinvariants.ker ((ρ.comp φ).comp Γ'.subtype) =
    Representation.Coinvariants.ker (ρ.comp Γ.subtype) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    refine Representation.Coinvariants.mem_ker_of_eq (e g) x _ ?_
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, he]
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨g, x⟩, rfl⟩
    refine Representation.Coinvariants.mem_ker_of_eq (e.symm g) x _ ?_
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, ← he, ContinuousMulEquiv.apply_symm_apply]

/-- **`H²_c` transport.** -/
def h2cTr : H2c (ρ.comp φ) Γ' ≃ₗ[k] H2c ρ Γ := Submodule.quotEquivOfEq _ _ (coinvKer_eq ρ φ e he)

theorem h2cTr_mk (m : M) :
    h2cTr ρ φ e he (Representation.Coinvariants.mk _ m) = Representation.Coinvariants.mk _ m := rfl

variable {S S' : Type} (σ : S' ≃ S) (I : S → Subgroup G) (I' : S' → Subgroup G')
  (hI : ∀ (s' : S') (g : Γ'), (g : G') ∈ I' s' ↔ φ g ∈ I (σ s'))

include he in
theorem ambTr_mem_Z1 (c : Γ' → M) :
    (fun g => c (e.symm g)) ∈ Z1 ρ Γ ↔ c ∈ Z1 (ρ.comp φ) Γ' := by
  rw [mem_Z1, mem_Z1]
  refine and_congr ⟨fun h => ?_, fun h => h.comp_continuous e.symm.continuous⟩ ⟨fun h g g' => ?_, fun h g g' => ?_⟩
  · have h2 : IsLocallyConstant ((fun g => c (e.symm g)) ∘ e) := h.comp_continuous e.continuous
    have h3 : ((fun g => c (e.symm g)) ∘ e) = c := funext fun x => congrArg c (e.symm_apply_apply x)
    rwa [h3] at h2
  · have h1 := h (e g) (e g')
    rw [← map_mul, ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply,
      ContinuousMulEquiv.symm_apply_apply, he] at h1
    exact h1
  · rw [map_mul]
    have h1 := h (e.symm g) (e.symm g')
    rw [MonoidHom.comp_apply, ← he, ContinuousMulEquiv.apply_symm_apply] at h1
    exact h1

end Tr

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

variable {k : Type} [CommRing k] {M : Type} [AddCommGroup M] [Module k M]
  {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
  (ρ₁ : Representation k G₁ M) (ρ₂ : Representation k G₂ M) {A₁ : Subgroup G₁} {A₂ : Subgroup G₂}

/-- Pull back cocycles along a continuous hom of subgroups compatible with the actions. -/
def z1Pull (f : A₁ →* A₂) (hf : Continuous f) (hρf : ∀ a : A₁, ρ₂ (f a) = ρ₁ a) :
    Z1 ρ₂ A₂ →ₗ[k] Z1 ρ₁ A₁ where
  toFun c := ⟨fun a => (c : A₂ → M) (f a), (mem_Z1 ρ₁ A₁ _).2
    ⟨((mem_Z1 ρ₂ A₂ _).1 c.2).1.comp_continuous hf, fun a b => by
      show (c : A₂ → M) (f (a * b)) = (c : A₂ → M) (f a) + ρ₁ a ((c : A₂ → M) (f b))
      rw [map_mul, ((mem_Z1 ρ₂ A₂ _).1 c.2).2, hρf]⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Pull

section Tr

variable {k : Type} [CommRing k] {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G']
  {M : Type} [AddCommGroup M] [Module k M] (ρ : Representation k G M) (φ : G' →* G)
  {Γ : Subgroup G} {Γ' : Subgroup G'} (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g)
  {S : Type} (I : S → Subgroup G) (I' : S → Subgroup G')
  (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s)

/-- `Γ ⊓ I s → Γ' ⊓ I' s`, `g ↦ e⁻¹ g`. -/
def iotS (φ : G' →* G) (e : Γ' ≃ₜ* Γ) (he : ∀ g : Γ', ((e g : Γ) : G) = φ g) (I : S → Subgroup G)
    (I' : S → Subgroup G') (hI : ∀ (s : S) (g : Γ'), (g : G') ∈ I' s ↔ φ g ∈ I s) (s : S) :
    (Γ ⊓ I s : Subgroup G) →* (Γ' ⊓ I' s : Subgroup G') where
  toFun g := ⟨(e.symm ⟨g, (Subgroup.mem_inf.1 g.2).1⟩ : Γ'), Subgroup.mem_inf.2 ⟨(e.symm _).2,
    (hI s _).2 (by rw [← he, ContinuousMulEquiv.apply_symm_apply]; exact (Subgroup.mem_inf.1 g.2).2)⟩⟩
  map_one' := Subtype.ext (by exact congrArg (fun x : Γ' => (x : G')) (map_one e.symm))
  map_mul' a b := Subtype.ext (by exact (congrArg (fun x : Γ' => (x : G'))
    (map_mul e.symm ⟨a, (Subgroup.mem_inf.1 a.2).1⟩ ⟨b, (Subgroup.mem_inf.1 b.2).1⟩)))

theorem continuous_iotS (s : S) : Continuous (iotS φ e he I I' hI s) :=
  (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- The transported degree-1 term. -/
def trP (p : Z1 (ρ.comp φ) Γ' × (S → M)) : Z1 ρ Γ × (S → M) :=
  (⟨fun g => (p.1 : Γ' → M) (e.symm g), (ambTr_mem_Z1 ρ φ e he p.1).2 p.1.2⟩, p.2)

end Tr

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2W RamanujanPetersson.CurveCoh RamanujanPetersson.PerfectCx Polynomial

section Gen

end Gen

section Pull

end Pull

section A1

variable (k : Type) [Field k] [IsAlgClosed k] (FK : Type) [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]
  {Λ M : Type} [CommRing Λ] [AddCommGroup M] [Module Λ M]

theorem bdA1_eq_inf (b : {b : P1 k // b ∉ Set.range (chartA1 k)}) : b.1 = P1.infPt k := by
  by_contra h
  exact b.2 ((P1.mem_range_chartA1_iff k b.1).2 h)

instance finite_bdA1 : Finite {b : P1 k // b ∉ Set.range (chartA1 k)} :=
  have : Subsingleton {b : P1 k // b ∉ Set.range (chartA1 k)} :=
    ⟨fun a b => Subtype.ext ((bdA1_eq_inf k a).trans (bdA1_eq_inf k b).symm)⟩
  Finite.of_subsingleton

end A1

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ExtC =====
section

/-!
# S4-EtH2-C (F8a): the Leray boundary at `X` restricts to the injective-presentation boundary at `U`

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`,
`0 → j_* G → j_* I → J → 0` (`presA`, `J = im(j_* I → j_* Q)`).
* `flatU j a : Λ_U ⟶ F` for `a : Λ_X ⟶ j_* F` (restriction, `Λ_U ≅ j^* Λ_X`, counit);
* **`resPush_deltaA`**: `resPush (δ_A y) = δ_U (flatU (y ≫ ι_J))` for `y : Λ_X ⟶ J`
  (`Ext.mapExactFunctor_extClass`, `extClass_naturality` along the counit map `j^*(presA) ⟶ injPres G`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

/-- `a : Λ_X ⟶ j_* F` seen on `U`: `Λ_U ≅ j^* Λ_X ⟶ j^* j_* F ⟶ F`. -/
abbrev flatU {F : EtSh Λ U} (a : unitSh Λ X ⟶ (push j Λ).obj F) : unitSh Λ U ⟶ F :=
  (resUnitIsoOf (Λ := Λ) j).inv ≫ (res j Λ).map a ≫ (resAdj j Λ).counit.app F

theorem flatU_comp {F F' : EtSh Λ U} (a : unitSh Λ X ⟶ (push j Λ).obj F) (φ : F ⟶ F') :
    flatU j (a ≫ (push j Λ).map φ) = flatU j a ≫ φ := by
  have h := (resAdj j Λ).counit.naturality φ
  simp only [Functor.comp_map, Functor.id_map] at h
  simp only [flatU, Functor.map_comp, Category.assoc]
  rw [h]

theorem flatU_add {F : EtSh Λ U} (a b : unitSh Λ X ⟶ (push j Λ).obj F) :
    flatU j (a + b) = flatU j a + flatU j b := by
  simp only [flatU, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

/-- Generic bookkeeping: `((a ∘ b ∘ E) ∘ c) = (a ≫ b ≫ t) ∘ E'` from `E ∘ c = t ∘ E'`. -/
theorem ext_comp_key {C : Type*} [Category C] [Abelian C] [HasExt C] {P Q R S T R' : C}
    (a : P ⟶ Q) (b : Q ⟶ R) (E : Ext R S 1) (c : S ⟶ T) (t : R ⟶ R') (E' : Ext R' T 1)
    (f : P ⟶ R') (h : E.comp (Ext.mk₀ c) (add_zero 1) = (Ext.mk₀ t).comp E' (zero_add 1))
    (hf : a ≫ b ≫ t = f) :
    ((Ext.mk₀ a).comp ((Ext.mk₀ b).comp E (zero_add 1)) (zero_add 1)).comp (Ext.mk₀ c) (add_zero 1) =
      (Ext.mk₀ f).comp E' (zero_add 1) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, h,
    ← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀, Category.assoc, hf]

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_ImA =====
section

/-!
# S4-EtH2-C (F8b, part A): the boundary `dUf : Γ(X, j_* Q) → Ext¹(Λ_U, G)` and a generic count

`j : U ⟶ X` an open immersion, `G` an etale sheaf on `U`, `I = Injective.under G`, `Q = I/G`.
* `card_range_eq_quot`: a generic counting lemma for abelian groups (all the quotient algebra happens here, so the
  kernel never unfolds the `Ext` group structure);
* `flatU` is a bijection `Γ(X, j_* F) ≃ Γ(U, F)`;
* `dUf G a := δ_U (flatU a) ∈ Ext¹(Λ_U, G)`, additive (`dUf_add`). `EtH2C_ImB`: onto, kernel; `EtH2C_ImC`:
  `card_im_eq`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

/-- **Generic count**: `c` and `ψ = [dU]` have the same kernel `range ι`, and `ψ : A → E / range r` is onto. -/
theorem card_range_eq_quot {A B E Ep J : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    [AddCommGroup Ep] [AddCommGroup J] (c : A →+ B) (ι : J →+ A) (dU : A → E) (r : Ep →+ E)
    (hadd : ∀ a b, dU (a + b) = dU a + dU b) (hdU : ∀ e, ∃ a, dU a = e)
    (h1 : ∀ e, ∃ y, dU (ι y) = r e) (h2 : ∀ y, ∃ e, dU (ι y) = r e)
    (h3 : ∀ a, dU a = 0 → ∃ y, ι y = a) (hc : ∀ a, c a = 0 ↔ ∃ y, ι y = a) :
    Nat.card c.range = Nat.card (E ⧸ r.range) := by
  let ψ : A →+ E ⧸ r.range := (QuotientAddGroup.mk' r.range).comp (AddMonoidHom.mk' dU hadd)
  have hψ : Function.Surjective ψ := by
    intro q
    obtain ⟨e, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    obtain ⟨a, rfl⟩ := hdU e
    exact ⟨a, rfl⟩
  have hker : c.ker = ψ.ker := by
    ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, hc]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨e, he⟩ := h2 y
      show (QuotientAddGroup.mk' r.range) (dU (ι y)) = 0
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, he]
      exact ⟨e, rfl⟩
    · intro h
      change (QuotientAddGroup.mk' r.range) (dU a) = 0 at h
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at h
      obtain ⟨e, he⟩ := h
      obtain ⟨y, hy⟩ := h1 e
      have hm : dU (a - ι y) = 0 := by
        have h4 := hadd (a - ι y) (ι y)
        rw [sub_add_cancel, hy, he] at h4
        simpa using h4
      obtain ⟨y', hy'⟩ := h3 _ hm
      exact ⟨y' + y, by rw [map_add, hy', sub_add_cancel]⟩
  exact Nat.card_congr ((QuotientAddGroup.quotientKerEquivRange c).symm.toEquiv.trans
    ((QuotientAddGroup.quotientAddEquivOfEq hker).toEquiv.trans
      (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ).toEquiv))

universe u

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] {Λ : Type u} [CommRing Λ]

theorem flatU_eq {F : EtSh Λ U} (a : unitSh Λ X ⟶ (push j Λ).obj F) :
    flatU j a = (resUnitIsoOf (Λ := Λ) j).inv ≫ ((resAdj j Λ).homEquiv _ _).symm a := by
  simp only [flatU, Adjunction.homEquiv_counit]

theorem flatU_surjective (F : EtSh Λ U) : Function.Surjective (flatU j (F := F)) := by
  intro b
  refine ⟨(resAdj j Λ).homEquiv _ _ ((resUnitIsoOf (Λ := Λ) j).hom ≫ b), ?_⟩
  rw [flatU_eq, Equiv.symm_apply_apply, Iso.inv_hom_id_assoc]

theorem flatU_injective (F : EtSh Λ U) : Function.Injective (flatU j (F := F)) := by
  intro a b h
  rw [flatU_eq, flatU_eq] at h
  exact ((resAdj j Λ).homEquiv _ _).symm.injective ((cancel_epi _).1 h)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_EpiC =====
section

/-!
# S4-EtH2-C (S, part 4a): a map from a lisse sheaf to a constant sheaf that is onto on the generic stalk is epi

`epi_toConst`: for `F` lisse on `Spec A` and `φ : F ⟶ N_X` (constant, `N` finite) with `φ_η̄` onto, `φ` is an
epimorphism (`F ≅ F_V` and `N_X ≅ F_{triv}` over one Galois cover, `FV_full`, `epi_FVMap_of_surjective`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.TorSec RamanujanPetersson.EtCompact
  RamanujanPetersson.EtArtinVan.Lisse GenBr

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

theorem iso_hom_surj {Λ : Type} [CommRing Λ] {M N : ModuleCat.{0} Λ} (e : M ≅ N) :
    Function.Surjective e.hom.hom := fun y =>
  ⟨e.inv.hom y, by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.inv_hom_id]; rfl⟩

variable (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] {Λ : Type} [CommRing Λ]

theorem iso_hom_inj {M N : ModuleCat.{0} Λ} (e : M ≅ N) : Function.Injective e.hom.hom := fun a b h => by
  have h2 := congrArg e.inv.hom h
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id] at h2

/-- The Galois action on the generic stalk of `F_V` for the trivial representation is trivial. -/
theorem galRep_FV_trivN (L : IntermediateField K (AlgebraicClosure K)) (hL : L ∈ unramSet A K)
    {V : Type} [AddCommGroup V] [Module Λ V] (σ : Gal (genPt A))
    (y : stalk Λ (FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G V)) (genPt A)) :
    galRep Λ (FV (coverOf A K L hL) Λ (Representation.trivial Λ (coverOf A K L hL).G V)) (genPt A) σ y = y := by
  have h := stalkFVGen_galRep A K L hL Λ (Representation.trivial Λ (coverOf A K L hL).G V) σ y
  rw [Representation.trivial_apply] at h
  exact iso_hom_inj _ h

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

/-- Reindexing the boundary terms along `σ : S' ≃ S`. -/
abbrev reE : ((s' : S') → Z1 ρ (Γ ⊓ I (σ s'))) ≃ₗ[k] ((s : S) → Z1 ρ (Γ ⊓ I s)) :=
  LinearEquiv.piCongrLeft k (fun s => Z1 ρ (Γ ⊓ I s)) σ

theorem reE_symm_apply (x : (s : S) → Z1 ρ (Γ ⊓ I s)) (s' : S') : (reE ρ Γ σ I).symm x s' = x (σ s') := rfl

end Re

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_Io1 =====
section

/-!
# S4-EtH2-C (S, part 2): `ι_M : M ≃ T(M)` for a right exact `Λ`-linear functor `T` with `T(Λ) ≃ Λ`

`HcFun Λ` packages a `Λ`-linear functor `T` on `Λ`-modules (`map_id`, `map_comp`, `map_add`, `map_smul`) that is
onto along onto maps (`surj`) and exact in the middle at `ker g ↪ M ↠ N` (`exact`); the instance used is
`H²_c(A¹, -)` on constant sheaves (`Def_RP_EtH2C_HcFn`). For `t ∈ T(Λ)`, `iota t M m := T(1 ↦ m) t` is
`Λ`-linear and natural. If `t = tr⁻¹ 1` for `tr : T(Λ) ≃ₗ[Λ] Λ`, then `ι` is bijective on `Λ^ι` and, by
right exactness, on every finite `M` over a finite `Λ`: **`iotaEquiv`** `M ≃ₗ[Λ] T(M)` (Eilenberg-Watts).
Abstract on purpose: no sheaf cohomology types here, so the kernel checks stay cheap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtH2C

namespace HcFun

variable {Λ : Type} [CommRing Λ]

section Free

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The coordinate projections and inclusions of `Λ^ι`. -/
abbrev prj (i : ι) : ModuleCat.of Λ (ι → Λ) ⟶ ModuleCat.of Λ Λ := ModuleCat.ofHom (LinearMap.proj i)

abbrev sng (i : ι) : ModuleCat.of Λ Λ ⟶ ModuleCat.of Λ (ι → Λ) :=
  ModuleCat.ofHom (LinearMap.single Λ (fun _ : ι => Λ) i)

end Free

end HcFun

end RamanujanPetersson.EtH2C

end

end


