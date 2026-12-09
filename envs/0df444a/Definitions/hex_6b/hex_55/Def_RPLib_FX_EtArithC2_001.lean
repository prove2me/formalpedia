-- Prove2me | Definitions.hex_6b.hex_55.Def_RPLib_FX_EtArithC2_001
-- name    : RPLib_FX_EtArithC2_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T22:15:02.563747+00:00
-- url     : https://prove2.me/theorems/6b550ce8-3f7e-5cae-9138-1dcb945ffcd7
-- title:
--   Grothendieck-Lefschetz trace formula on punctured affine lines, library file 001
-- statement:
--   File 001 of the library for the Grothendieck-Lefschetz trace formula on punctured affine lines: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
--   * `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
--   * `S4.Def_RP_HattoriStallings_Complex`: Hattori–Stallings traces, part B2: bounded complexes (Lefschetz numbers)
--   * `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
--   * `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
--   * `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
--   * `S4.Def_RP_Lefschetz_Pow`: S4-Lefschetz L0: the Lefschetz trace formula for the powers of the Frobenius
--   * `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
--   * `S4.Def_RP_EtArith_P_StkIso`: S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares
--   * `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
--
--   **Formalization note.** One file of a library formalizing the Grothendieck-Lefschetz trace formula for lisse Weil sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`, with a Frobenius structure) on punctured affine lines $U = \mathbb A^1_K \setminus Z(g)$ over the algebraic closure $K$ of a finite field $\mathbb F_q$: the monodromy representation $\rho_G$ of the étale fundamental group of the function field, the compactly supported cochain (cone) complex of $\rho_G$ with its Frobenius action, the Lefschetz formula for finite-level quotients, the Frobenius traces on the stalks at the $\mathbb F_{q^m}$-points, leading to `trace_formula_U` (the point sum of the stalk traces equals the alternating trace on the cone complex), and the specialization of the stalk of $j_* G$ at a puncture to the inertia invariants of the generic stalk, compatible with Frobenius (`kEquivH_arithPt`). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`, `RPLib_FX_EtArithB1_*`, `RPLib_FX_EtArithB2_*`, `RPLib_FX_EtArithB3_*`, `RPLib_FX_EtArithC1_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-3 and Sommes trig.; SGA 4, Exposé XVII (cohomology with compact support); SGA 1, Exposé V (étale fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8-§12

import Mathlib
import Definitions.hex_77.hex_03.Def_RPLib_FX_Lisse2D_054
import Definitions.hex_a2.hex_42.Def_RPLib_FX_Lisse2D_056

/-!
# Grothendieck-Lefschetz trace formula on punctured affine lines and inertia at the punctures, library file 001

Declarations of the formalization of the trace formula for a lisse Weil sheaf G of Λ-modules on
U = A^1 minus the zeros of a polynomial over the algebraic closure of a finite field, in fundamental-group
(cone complex) form: the sum over U(F_{q^m}) of the traces of Frobenius on the stalks of G equals the
alternating trace of Frobenius on the compactly supported cochain complex of the monodromy representation
(trace_formula_U), and of the Frobenius-equivariant identification of the stalk of j_* G at a puncture with
the inertia invariants of the generic stalk (kEquivH_arithPt), re-hosted declaration by declaration from
the library modules below, on top of the étale sheaf, compact support, proper base change, Weil sheaf and
closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtArithA_*, RPLib_FX_EtArithP_*,
RPLib_FX_EtArithB1_*, RPLib_FX_EtArithB2_*, RPLib_FX_EtArithB3_* and RPLib_FX_EtArithC1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_HattoriStallings_Core`: Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)
* `S4.Def_RP_HattoriStallings_Twisted`: Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change
* `S4.Def_RP_HattoriStallings_Complex`: Hattori–Stallings traces, part B2: bounded complexes (Lefschetz numbers)
* `S4.Def_RP_PerfectCx_Tri`: S4-PD (5), E3: three-term complexes as `ℕ`-indexed families
* `S4.Def_RP_PerfectCx_Pkg`: S4-PD (5), E3: the perfect complex as a Hattori–Stallings package
* `S4.Def_RP_PerfectCx_FrobIso`: S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula
* `S4.Def_RP_Lefschetz_Pow`: S4-Lefschetz L0: the Lefschetz trace formula for the powers of the Frobenius
* `S4.Def_RP_EtArith_B1_GalTr`: S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime
* `S4.Def_RP_EtArith_P_StkIso`: S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares
* `S4.Def_RP_EtArith_B1_SpTwA`: S4-EtArith-B1 (8) FrobW, step F2b-4a: the σ-twisted specialization on fibres
-/

set_option autoImplicit false

-- ===== S4.Def_RP_HattoriStallings_Core =====
section

/-!
# Hattori–Stallings traces over `R[G]` (unit S4-HattoriStallings, part A: core)

A `R[G]`-module is a representation `ρ : Representation R G P` on a free finite `R`-module `P`.
Projectivity over `R[G]` is expressed by Higman's criterion (`IsHigman ρ E`:
`∑ h, ρ h ∘ E ∘ ρ h⁻¹ = id`). The Hattori–Stallings trace of an equivariant `φ` is the class function
`hs ρ φ c = ∑_{g ∈ c} Tr_R (ρ g⁻¹ ∘ φ ∘ E)`; it is independent of `E` and is the vector of class-sum
coordinates of the classical HS trace in `R[G]/[R[G], R[G]]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap

section ClassSum

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]

/-- Pairing a function with a class function through class sums. -/
lemma sum_mul_eq_sum_classSum (a b : G → R) (χ : ConjClasses G → R)
    (hχ : ∀ g, χ (ConjClasses.mk g) = b g) [Fintype (ConjClasses G)] :
    ∑ g, a g * b g = ∑ c, classSum a c * χ c := by
  classical
  simp only [classSum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single (ConjClasses.mk g)]
  · simp [hχ]
  · intro c _ hc; simp [Ne.symm hc]
  · simp

end ClassSum

section Higman

end Higman

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_HattoriStallings_Twisted =====
section

/-!
# Hattori–Stallings traces, part B1: trace relations, the twisted-trace formula, base change

* `trace_inv_comp_eq_sum`, `trace_inv_comp_eq_card_mul_hs`:
  `Tr_R (ρ γ⁻¹ ∘ φ) = ∑_h hsFun (h⁻¹ γ h) = |Z(γ)| · hs φ [γ]` (`trace_eq_card_mul_hs_one` for `γ = 1`).
* `trace_coinvMap_tprod` (SGA 4½ *Rapport*, twisted trace formula): on the coinvariants
  `(P ⊗ M)_G = P ⊗_{R[G]} M`, `Tr (φ ⊗ ψ) = ∑_g hsFun E φ g · Tr (τ g⁻¹ ∘ ψ) = ∑_c hs φ c · χ_ψ c`.
* `hs_baseChange`: `hs` commutes with base change `R → A` (e.g. reduction `ZMod (ℓ^n) → ZMod (ℓ^m)`).
* `hs_conj`: invariance under equivariant isomorphisms.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section TraceRel

end TraceRel

section Coinv

end Coinv

section Twisted

lemma sum_comp' {R : Type*} [CommRing R] {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {ι : Type*} (s : Finset ι)
    (f : ι → B →ₗ[R] C) (g : A →ₗ[R] B) : (∑ i ∈ s, f i) ∘ₗ g = ∑ i ∈ s, f i ∘ₗ g :=
  LinearMap.ext fun x => by simp [LinearMap.sum_apply]

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : Type*} [AddCommGroup P] [Module R P] {ρ : Representation R G P}
variable {M : Type*} [AddCommGroup M] [Module R M] {τ : Representation R G M}

lemma isEquivariant_tensorMap {φ : P →ₗ[R] P} {ψ : M →ₗ[R] M} (hφ : IsEquivariant ρ ρ φ)
    (hψ : IsEquivariant τ τ ψ) :
    IsEquivariant (Representation.tprod ρ τ) (Representation.tprod ρ τ) (TensorProduct.map φ ψ) :=
  fun g => by
    rw [Representation.tprod_apply, ← TensorProduct.map_comp, ← TensorProduct.map_comp, hφ g, hψ g]

/-- The right-invariant map `(E ⊗ 1) ∘ ∑_h θ h` that induces a section of the coinvariants. -/
noncomputable def twSec (ρ : Representation R G P) (τ : Representation R G M) (E : P →ₗ[R] P) :
    P ⊗[R] M →ₗ[R] P ⊗[R] M :=
  ∑ h : G, TensorProduct.map E LinearMap.id ∘ₗ Representation.tprod ρ τ h

lemma twSec_comp (E : P →ₗ[R] P) (g : G) :
    twSec ρ τ E ∘ₗ Representation.tprod ρ τ g = twSec ρ τ E := by
  refine LinearMap.ext fun x => ?_
  simp only [twSec, comp_apply, LinearMap.sum_apply]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => ?_)
  rw [Equiv.coe_mulRight, map_mul, Module.End.mul_apply]

lemma mk_twSec {E : P →ₗ[R] P} (hE : IsHigman ρ E) (x : P ⊗[R] M) :
    Representation.Coinvariants.mk (Representation.tprod ρ τ) (twSec ρ τ E x) =
      Representation.Coinvariants.mk (Representation.tprod ρ τ) x := by
  have key := LinearMap.congr_fun (sum_tw_eq_id (τ := τ) hE) x
  rw [LinearMap.id_apply] at key
  conv_rhs => rw [← key]
  simp only [twSec, LinearMap.sum_apply, comp_apply, id_apply, map_sum,
    Representation.Coinvariants.mk_self_apply]

/-- The section `s : (P ⊗ M)_G → P ⊗ M` of the quotient map, for a Higman datum `E`. -/
noncomputable def coinvSec (ρ : Representation R G P) (τ : Representation R G M) (E : P →ₗ[R] P) :
    Representation.Coinvariants (Representation.tprod ρ τ) →ₗ[R] P ⊗[R] M :=
  Representation.Coinvariants.lift _ (twSec ρ τ E) (twSec_comp E)

lemma mk_comp_coinvSec {E : P →ₗ[R] P} (hE : IsHigman ρ E) :
    Representation.Coinvariants.mk (Representation.tprod ρ τ) ∘ₗ coinvSec ρ τ E = LinearMap.id := by
  refine Representation.Coinvariants.hom_ext (LinearMap.ext fun x => ?_)
  simp only [comp_apply, coinvSec, Representation.Coinvariants.lift_mk, id_apply]
  exact mk_twSec hE x

variable [Module.Free R P] [Module.Finite R P] [Module.Free R M] [Module.Finite R M]

/-- **Twisted trace formula** (SGA 4½, *Rapport*), density form: on `(P ⊗ M)_G = P ⊗_{R[G]} M`,
`Tr (φ ⊗ ψ) = ∑_g hsFun E φ g · Tr_R (τ g⁻¹ ∘ ψ)`. -/
theorem trace_coinvMap_tprod
    [Module.Free R (Representation.Coinvariants (Representation.tprod ρ τ))]
    [Module.Finite R (Representation.Coinvariants (Representation.tprod ρ τ))]
    {E : P →ₗ[R] P} (hE : IsHigman ρ E) {φ : P →ₗ[R] P} (hφ : IsEquivariant ρ ρ φ)
    {ψ : M →ₗ[R] M} (hψ : IsEquivariant τ τ ψ) :
    trace R _ (coinvMap (Representation.tprod ρ τ) (TensorProduct.map φ ψ)
        (isEquivariant_tensorMap hφ hψ)) =
      ∑ g : G, hsFun ρ E φ g * trace R M (τ g⁻¹ ∘ₗ ψ) := by
  set q := Representation.Coinvariants.mk (Representation.tprod ρ τ)
  set s := coinvSec ρ τ E
  set FC := coinvMap (Representation.tprod ρ τ) (TensorProduct.map φ ψ)
    (isEquivariant_tensorMap hφ hψ)
  have hqs : q ∘ₗ s = LinearMap.id := mk_comp_coinvSec hE
  have hFq : FC ∘ₗ q = q ∘ₗ TensorProduct.map φ ψ := rfl
  have hsq : s ∘ₗ q = twSec ρ τ E := rfl
  have e1 : trace R _ FC = trace R _ (twSec ρ τ E ∘ₗ TensorProduct.map φ ψ) := by
    calc trace R _ FC = trace R _ (FC ∘ₗ (q ∘ₗ s)) := by rw [hqs, LinearMap.comp_id]
      _ = trace R _ ((q ∘ₗ TensorProduct.map φ ψ) ∘ₗ s) := by
          rw [← LinearMap.comp_assoc, hFq]
      _ = trace R _ (s ∘ₗ (q ∘ₗ TensorProduct.map φ ψ)) := trace_comp_comm' _ _
      _ = trace R _ (twSec ρ τ E ∘ₗ TensorProduct.map φ ψ) := by
          rw [← LinearMap.comp_assoc, hsq]
  rw [e1, twSec, sum_comp', map_sum]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun h => ?_)
  rw [Representation.tprod_apply, ← TensorProduct.map_comp, ← TensorProduct.map_comp,
    trace_tensorProduct', Equiv.inv_apply, hsFun, inv_inv, LinearMap.id_comp]
  congr 1
  rw [LinearMap.comp_assoc, trace_comp_comm' (ρ h ∘ₗ φ) E, LinearMap.comp_assoc]

omit [Module.Free R P] [Module.Finite R P] in
lemma trace_inv_comp_conj {ψ : M →ₗ[R] M} (hψ : IsEquivariant τ τ ψ) (k g : G) :
    trace R M (τ (k * g * k⁻¹)⁻¹ ∘ₗ ψ) = trace R M (τ g⁻¹ ∘ₗ ψ) := by
  have e : τ (k * g * k⁻¹)⁻¹ ∘ₗ ψ = τ k ∘ₗ ((τ g⁻¹ ∘ₗ ψ) ∘ₗ τ k⁻¹) := by
    rw [show (k * g * k⁻¹)⁻¹ = k * g⁻¹ * k⁻¹ by group, map_mul, map_mul]
    refine LinearMap.ext fun v => ?_
    simp only [Module.End.mul_apply, comp_apply]
    rw [hψ.apply]
  rw [e, trace_comp_comm' ((τ g⁻¹ ∘ₗ ψ) ∘ₗ τ k⁻¹) (τ k)]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp only [comp_apply, rep_inv_apply_apply]

omit [Module.Free R P] [Module.Finite R P] in
lemma twChar_mk {ψ : M →ₗ[R] M} (hψ : IsEquivariant τ τ ψ) (g : G) :
    twChar τ ψ (ConjClasses.mk g) = trace R M (τ g⁻¹ ∘ₗ ψ) := by
  have hc := (ConjClasses.mk_surjective (ConjClasses.mk g)).choose_spec
  obtain ⟨k, hk⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 hc)
  show trace R M (τ (ConjClasses.mk_surjective (ConjClasses.mk g)).choose⁻¹ ∘ₗ ψ) = _
  rw [← trace_inv_comp_conj hψ k, hk]

/-- **Twisted trace formula**, class form: `Tr (φ ⊗ ψ | P ⊗_{R[G]} M) = ∑_c hs φ c · Tr (c⁻¹ ∘ ψ)`. -/
theorem trace_coinvMap_tprod_eq_sum_hs [Fintype (ConjClasses G)]
    [Module.Free R (Representation.Coinvariants (Representation.tprod ρ τ))]
    [Module.Finite R (Representation.Coinvariants (Representation.tprod ρ τ))]
    (hρ : IsProj ρ) {φ : P →ₗ[R] P} (hφ : IsEquivariant ρ ρ φ)
    {ψ : M →ₗ[R] M} (hψ : IsEquivariant τ τ ψ) :
    trace R _ (coinvMap (Representation.tprod ρ τ) (TensorProduct.map φ ψ)
        (isEquivariant_tensorMap hφ hψ)) =
      ∑ c : ConjClasses G, hs ρ φ c * twChar τ ψ c := by
  obtain ⟨E, hE⟩ := hρ
  rw [trace_coinvMap_tprod hE hφ hψ, hs_eq hE hφ]
  exact sum_mul_eq_sum_classSum _ _ _ (fun g => twChar_mk hψ g)

omit [Module.Free R M] [Module.Finite R M] in
/-- Over a local ring the coinvariants `P ⊗_{R[G]} M` of a projective `P` and a free finite `M` are
free and finite (they are a retract of `P ⊗ M`). -/
theorem coinv_free_finite [IsLocalRing R] [Module.Free R M] [Module.Finite R M]
    {E : P →ₗ[R] P} (hE : IsHigman ρ E) :
    Module.Free R (Representation.Coinvariants (Representation.tprod ρ τ)) ∧
      Module.Finite R (Representation.Coinvariants (Representation.tprod ρ τ)) :=
  free_finite_of_retract (P := P ⊗[R] M) (mk_comp_coinvSec hE)

end Twisted

section BaseChange

end BaseChange

section Conj

end Conj

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_HattoriStallings_Complex =====
section

/-!
# Hattori–Stallings traces, part B2: bounded complexes (Lefschetz numbers)

A bounded complex of projective `R[G]`-modules is a family `ρ i : Representation R G (P i)`
(`i ∈ ℕ`, only `i ≤ N` matters) with equivariant differentials `d i : P i → P (i+1)`.
The Lefschetz number of an endomorphism `φ` is the alternating sum of Hattori–Stallings traces
`lefschetz ρ N φ = ∑_{i ≤ N} (-1)^i hs (φ i)`.

* `lefschetz_sub_eq`, `lefschetz_homotopy`: homotopic maps have the same Lefschetz number.
* `lefschetz_eq_zero_of_contractible`: contractible complexes have Lefschetz number `0`.
* `lefschetz_ses`: additivity on termwise short exact sequences of complexes.
* `lefschetz_coinv`: the twisted trace formula for complexes (SGA 4½ *Rapport*).
* `lefschetz_baseChange`: compatibility with base change (reduction mod `ℓ^m`).
* `lefschetz_trace_inv_comp`, `lefschetz_trace`: `∑ (-1)^i Tr (γ⁻¹ ∘ φ i) = |Z(γ)| · L(φ)[γ]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson.HattoriStallings

open LinearMap TensorProduct

section Complex

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G]
variable {P : ℕ → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable [∀ i, Module.Free R (P i)] [∀ i, Module.Finite R (P i)]

variable {ρ : ∀ i, Representation R G (P i)}

/-- **Twisted trace formula for complexes** (SGA 4½ *Rapport*): for a bounded complex of
projectives `P` and an `R[G]`-module `M` with endomorphism `ψ`,
`∑ (-1)^i Tr (φ i ⊗ ψ | P i ⊗_{R[G]} M) = ∑_c L(φ)[c] · Tr (c⁻¹ ∘ ψ | M)`. -/
theorem lefschetz_coinv [Fintype (ConjClasses G)]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {τ : Representation R G M}
    [∀ i, Module.Free R (Representation.Coinvariants (Representation.tprod (ρ i) τ))]
    [∀ i, Module.Finite R (Representation.Coinvariants (Representation.tprod (ρ i) τ))]
    (hρ : ∀ i, IsProj (ρ i)) {φ : ∀ i, P i →ₗ[R] P i}
    (hφ : ∀ i, IsEquivariant (ρ i) (ρ i) (φ i)) {ψ : M →ₗ[R] M} (hψ : IsEquivariant τ τ ψ)
    (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i *
        trace R _ (coinvMap (Representation.tprod (ρ i) τ) (TensorProduct.map (φ i) ψ)
          (isEquivariant_tensorMap (hφ i) hψ)) =
      ∑ c : ConjClasses G, lefschetz ρ N φ c * twChar τ ψ c := by
  have key : ∀ i, trace R _ (coinvMap (Representation.tprod (ρ i) τ) (TensorProduct.map (φ i) ψ)
      (isEquivariant_tensorMap (hφ i) hψ)) = ∑ c : ConjClasses G, hs (ρ i) (φ i) c * twChar τ ψ c :=
    fun i => trace_coinvMap_tprod_eq_sum_hs (hρ i) (hφ i) hψ
  simp only [key, lefschetz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
  ring

end Complex

end RamanujanPetersson.HattoriStallings


end

-- ===== S4.Def_RP_PerfectCx_Tri =====
section

/-!
# S4-PD (5), E3: three-term complexes as `ℕ`-indexed families

The Hattori–Stallings Lefschetz formalism (`HattoriStallings.lefschetz`) consumes a family `P : ℕ → Type` of
representations. `Tri V0 V1 V2` is the family `V0, V1, V2, 0, 0, …`, with its module structure, representation
(`triRep`), projectivity (`isProj_tri`) and freeness/finiteness instances. Over a local ring the twisted trace formula
holds with no extra hypotheses on the coinvariants (`lefschetz_coinv_of_local`, via `coinv_free_finite`), and the
Lefschetz number of a three-term complex is `hs₀ - hs₁ + hs₂` (`lefschetz_tri`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open HattoriStallings Representation LinearMap

section Tri

end Tri

/-- `∑_{i ≤ 2} (-1)^i f i = f 0 - f 1 + f 2`. -/
theorem sum_range_three_alt {R : Type} [CommRing R] (f : ℕ → R) :
    ∑ i ∈ Finset.range (2 + 1), (-1 : R) ^ i * f i = f 0 - f 1 + f 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mul,
    neg_one_mul, neg_one_sq, sub_eq_add_neg]

section Local

variable {R : Type} [CommRing R] [IsLocalRing R] {G : Type} [Group G] [Fintype G]
variable {P : ℕ → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable [∀ i, Module.Free R (P i)] [∀ i, Module.Finite R (P i)]

/-- Over a local ring the coinvariants `P i ⊗_{R[G]} M` of a projective complex and a free finite `M` are free and
finite, so the twisted trace formula `lefschetz_coinv` needs no further hypotheses. -/
theorem lefschetz_coinv_of_local [Fintype (ConjClasses G)] {ρ : ∀ i, Representation R G (P i)}
    {M : Type} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
    {τ : Representation R G M} (hρ : ∀ i, IsProj (ρ i)) {φ : ∀ i, P i →ₗ[R] P i}
    (hφ : ∀ i, IsEquivariant (ρ i) (ρ i) (φ i)) {ψ : M →ₗ[R] M} (hψ : IsEquivariant τ τ ψ)
    (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (-1 : R) ^ i *
        trace R _ (coinvMap (Representation.tprod (ρ i) τ) (TensorProduct.map (φ i) ψ)
          (isEquivariant_tensorMap (hφ i) hψ)) =
      ∑ c : ConjClasses G, lefschetz ρ N φ c * twChar τ ψ c := by
  have : ∀ i, Module.Free R (Representation.Coinvariants (Representation.tprod (ρ i) τ)) :=
    fun i => (coinv_free_finite (τ := τ) (hρ i).choose_spec).1
  have : ∀ i, Module.Finite R (Representation.Coinvariants (Representation.tprod (ρ i) τ)) :=
    fun i => (coinv_free_finite (τ := τ) (hρ i).choose_spec).2
  exact lefschetz_coinv hρ hφ hψ N

end Local

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_Pkg =====
section

/-!
# S4-PD (5), E3: the perfect complex as a Hattori–Stallings package

`PC Λ π Γ I = [A → E_Γ × A^S → Π_s E_s]` (`A = Λ[Gf]`, `E_Δ = Z¹(Δ; A)`) as the `ℕ`-indexed family consumed by
`HattoriStallings.lefschetz`, with its `Gf`-representations `ρPC`, projectivity (`isProj_ρPC`, from a Sylow subgroup:
`isProj_ρPC_of_sylow`), freeness and finiteness (`pc_free_finite`), the identifications `(PC i ⊗ M)_{Gf} ≅ K^i(M)`
(`pcIso0`, `pcIso1`, `pcIso2`) and the twisted trace formula (`lefschetz_PC`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh hiding IsEquivariant
open MonoidAlgebra HattoriStallings Representation TensorProduct IsLocalRing LinearMap

noncomputable section

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) {S : Type} (I : S → Subgroup G)

section Hyps

end Hyps

section Iso

end Iso

/-- **Twisted trace formula for the perfect complex** (SGA 4½, *Rapport*): for a free finite `Λ`-module `M` with a
`Gf`-action `τ`, an equivariant endomorphism `φ` of `PC` and an equivariant endomorphism `ψ` of `M`,
`Σ (-1)^i Tr(φ i ⊗ ψ | (PC i ⊗ M)_{Gf}) = Σ_c L(φ)[c] · Tr(c⁻¹ ∘ ψ | M)`. -/
theorem lefschetz_PC [IsLocalRing Λ] [Fintype Gf] [Fintype (ConjClasses Gf)]
    [∀ i, Module.Free Λ (PC Λ π Γ I i)] [∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    (hρ : ∀ i, IsProj (ρPC Λ π Γ I i)) {M : Type} [AddCommGroup M] [Module Λ M] [Module.Free Λ M]
    [Module.Finite Λ M] {τ : Representation Λ Gf M} {φ : ∀ i, PC Λ π Γ I i →ₗ[Λ] PC Λ π Γ I i}
    (hφ : ∀ i, IsEquivariant (ρPC Λ π Γ I i) (ρPC Λ π Γ I i) (φ i)) {ψ : M →ₗ[Λ] M}
    (hψ : IsEquivariant τ τ ψ) :
    trace Λ _ (coinvMap ((ρPC Λ π Γ I 0).tprod τ) (TensorProduct.map (φ 0) ψ) (isEquivariant_tensorMap (hφ 0) hψ)) -
      trace Λ _ (coinvMap ((ρPC Λ π Γ I 1).tprod τ) (TensorProduct.map (φ 1) ψ)
        (isEquivariant_tensorMap (hφ 1) hψ)) +
      trace Λ _ (coinvMap ((ρPC Λ π Γ I 2).tprod τ) (TensorProduct.map (φ 2) ψ)
        (isEquivariant_tensorMap (hφ 2) hψ)) =
      ∑ c : ConjClasses Gf, lefschetz (ρPC Λ π Γ I) 2 φ c * twChar τ ψ c := by
  have h := lefschetz_coinv_of_local hρ hφ hψ 2
  rw [sum_range_three_alt] at h
  exact h

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_PerfectCx_FrobIso =====
section

/-!
# S4-PD (5), E3: the Frobenius on the perfect complex and its trace formula

The cone Frobenius (`frob1`, `frob2` of `Def_RP_PerfectCx_Frob`) preserves `ker d¹` (`frobKer`), where it is the
`twistc` operator of `CurveCoh_Pair` (`kerEquivZ1c_frobKer`), so it induces `frobH1c` on `H¹_c` (`frobH1c_kerEquiv`);
it also induces `frobH2K` on `H²(K) = coker d¹`. On the perfect complex `PC` the Frobenius `frobPC` is
`Gf`-equivariant (`frobPC_equiv`) and the identifications `(PC i ⊗ M)_{Gf} ≅ K^i(M)` carry `frobPC i ⊗ id` to the
cone Frobenius with coefficients `τ ∘ π` (`pcIso0_frob`, `pcIso1_frob`, `pcIso2_frob`). Hence (`lefschetz_frob`)
`Tr(F | M) - Tr(F | K¹(M)) + Tr(F | K²(M)) = Σ_c L(frobPC)[c] · Tr(τ(c)⁻¹ | M)` (SGA 4½, *Rapport*).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace PerfectCx

open CurveCoh MonoidAlgebra HattoriStallings Representation TensorProduct

noncomputable section

section H

end H

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)
  (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)

variable [Finite Λ] [Fintype Gf] {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] (τ : Representation Λ Gf M)
  {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)
  (hπ : IsOpen (π.ker : Set G))

theorem coinvA_frob_mk (a : MonoidAlgebra Λ Gf) (m : M) :
    coinvA τ (Coinvariants.mk _ (regRep Λ π ψ a ⊗ₜ m)) = τ (π ψ) (coinvA τ (Coinvariants.mk _ (a ⊗ₜ m))) := by
  rw [coinvA_mk_tmul, coinvA_mk_tmul, regRep_apply, act_single_mul]

theorem iso1_frob_mk [Fintype S] [DecidableEq S] (p : Z1 (regRep Λ π) Γ × (S → MonoidAlgebra Λ Gf)) (m : M) :
    iso1 π Γ S hπ τ hΛ hall (Coinvariants.mk _ (frob1 (regRep Λ π) Γ ψ t h p ⊗ₜ m)) =
      frob1 (τ.comp π) Γ ψ t h (iso1 π Γ S hπ τ hΛ hall (Coinvariants.mk _ (p ⊗ₜ m))) := by
  refine Prod.ext (Subtype.ext (funext fun g => ?_)) (funext fun s => ?_)
  · simp only [iso1_mk_tmul, frob1_fst, conjMap_apply, Phi_mk_tmul, regRep_apply, act_single_mul,
      MonoidHom.comp_apply]
  · simp only [iso1_mk_tmul, frob1_snd, Phi_mk_tmul, regRep_apply, act_single_mul, map_sub, LinearMap.sub_apply,
      MonoidHom.comp_apply]

/-- Degree 0: `(P⁰ ⊗ M)_{Gf} ≃ M` carries `frobPC 0 ⊗ id` to `τ (π ψ)`. -/
theorem pcIso0_frob (u : Coinvariants ((ρPC Λ π Γ I 0).tprod τ)) :
    pcIso0 π Γ I τ (coinvMap ((ρPC Λ π Γ I 0).tprod τ) (TensorProduct.map (frobPC Λ π Γ I ψ t h hI 0) LinearMap.id)
      (isEquivariant_tensorMap (frobPC_equiv π Γ I ψ t h hI 0) (isEquivariant_id (ρ := τ))) u) =
      τ (π ψ) (pcIso0 π Γ I τ u) := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ u
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a m =>
    rw [coinvMap_mk, TensorProduct.map_tmul, LinearMap.id_apply]
    exact coinvA_frob_mk (π := π) (ψ := ψ) τ a m
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Degree 1: `(P¹ ⊗ M)_{Gf} ≃ Z¹(Γ; M) × M^S` carries `frobPC 1 ⊗ id` to `frob1`. -/
theorem pcIso1_frob [Fintype S] [DecidableEq S] (u : Coinvariants ((ρPC Λ π Γ I 1).tprod τ)) :
    pcIso1 π Γ I τ hΛ hall hπ (coinvMap ((ρPC Λ π Γ I 1).tprod τ)
      (TensorProduct.map (frobPC Λ π Γ I ψ t h hI 1) LinearMap.id)
      (isEquivariant_tensorMap (frobPC_equiv π Γ I ψ t h hI 1) (isEquivariant_id (ρ := τ))) u) =
      frob1 (τ.comp π) Γ ψ t h (pcIso1 π Γ I τ hΛ hall hπ u) := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ u
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul p m =>
    rw [coinvMap_mk, TensorProduct.map_tmul, LinearMap.id_apply]
    exact iso1_frob_mk (π := π) (Γ := Γ) (ψ := ψ) (t := t) (h := h) (τ := τ) (hΛ := hΛ) (hall := hall)
      (hπ := hπ) p m
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Degree 2: `(P² ⊗ M)_{Gf} ≃ Π_s Z¹(Γ ⊓ I s; M)` carries `frobPC 2 ⊗ id` to `frob2`. -/
theorem pcIso2_frob [Fintype S] [DecidableEq S] (u : Coinvariants ((ρPC Λ π Γ I 2).tprod τ)) :
    pcIso2 π Γ I τ hΛ hallI hπ (coinvMap ((ρPC Λ π Γ I 2).tprod τ)
      (TensorProduct.map (frobPC Λ π Γ I ψ t h hI 2) LinearMap.id)
      (isEquivariant_tensorMap (frobPC_equiv π Γ I ψ t h hI 2) (isEquivariant_id (ρ := τ))) u) =
      frob2 (τ.comp π) Γ I ψ t h hI (pcIso2 π Γ I τ hΛ hallI hπ u) := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ u
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul p m =>
    rw [coinvMap_mk, TensorProduct.map_tmul, LinearMap.id_apply]
    exact iso2_frob_mk (π := π) (Γ := Γ) (I := I) (ψ := ψ) (t := t) (h := h) (hI := hI) (τ := τ) (hΛ := hΛ)
      (hallI := hallI) (hπ := hπ) p m
  | add x y hx hy => simp only [map_add, hx, hy]

end Model

end

end PerfectCx
end RamanujanPetersson


end

-- ===== S4.Def_RP_Lefschetz_Pow =====
section

/-!
# S4-Lefschetz L0: the Lefschetz trace formula for the powers of the Frobenius

`lefschetz_frob` (S4-PD) is the twisted trace formula for the Frobenius `F` itself. Here it is extended to every power
`F^m`: equivariance is stable under powers (`isEquivariant_pow`), intertwinings iterate (`intertwine_pow`), the map
induced on coinvariants by `φ^m ⊗ id` is the `m`-th power of the map induced by `φ ⊗ id` (`coinvMap_tensor_pow`), so
`Tr(F^m | M) - Tr(F^m | K¹(M)) + Tr(F^m | K²(M)) = Σ_c L(frobPC^m)[c] · Tr(τ(c)⁻¹ | M)` (`lefschetz_frob_pow`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RamanujanPetersson
namespace Lefschetz

open CurveCoh hiding IsEquivariant
open MonoidAlgebra HattoriStallings Representation TensorProduct PerfectCx

noncomputable section

section Gen

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G] {P : Type*} [AddCommGroup P] [Module R P]

/-- An intertwining `e ∘ f = g ∘ e` iterates: `e ∘ f^m = g^m ∘ e`. -/
theorem intertwine_pow {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (e : V → W)
    {f : V →ₗ[R] V} {g : W →ₗ[R] W} (hfg : ∀ v, e (f v) = g (e v)) : ∀ (m : ℕ) (v : V), e ((f ^ m) v) = (g ^ m) (e v)
  | 0, v => by simp only [pow_zero, Module.End.one_apply]
  | m + 1, v => by
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, intertwine_pow e hfg m, hfg]

variable {V : Type*} [AddCommGroup V] [Module R V]

theorem coinvMap_congr (θ : Representation R G V) {F F' : V →ₗ[R] V} (hF : IsEquivariant θ θ F)
    (hF' : IsEquivariant θ θ F') (e : F = F') : coinvMap θ F hF = coinvMap θ F' hF' := by
  subst e; rfl

/-- The map induced on coinvariants by `F^m` is the `m`-th power of the map induced by `F`. -/
theorem coinvMap_pow (θ : Representation R G V) {F : V →ₗ[R] V} (hF : IsEquivariant θ θ F) (m : ℕ)
    (hFm : IsEquivariant θ θ (F ^ m)) : coinvMap θ (F ^ m) hFm = coinvMap θ F hF ^ m := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective θ u
  rw [coinvMap_mk]
  exact intertwine_pow (⇑(Coinvariants.mk θ)) (fun v => (coinvMap_mk θ F hF v).symm) m x

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- `(φ^m ⊗ id)_G = ((φ ⊗ id)_G)^m` on the coinvariants of `P ⊗ M`. -/
theorem coinvMap_tensor_pow (ρ : Representation R G P) (τ : Representation R G M) {φ : P →ₗ[R] P}
    (hφ : IsEquivariant ρ ρ φ) (m : ℕ)
    (h : IsEquivariant (ρ.tprod τ) (ρ.tprod τ) (TensorProduct.map (φ ^ m) LinearMap.id)) :
    coinvMap (ρ.tprod τ) (TensorProduct.map (φ ^ m) LinearMap.id) h =
      coinvMap (ρ.tprod τ) (TensorProduct.map φ LinearMap.id) (isEquivariant_tensorMap hφ isEquivariant_id) ^ m := by
  rw [← coinvMap_pow (ρ.tprod τ) (isEquivariant_tensorMap hφ isEquivariant_id) m
    (isEquivariant_pow (isEquivariant_tensorMap hφ isEquivariant_id) m)]
  exact coinvMap_congr _ _ _ (by rw [TensorProduct.map_pow, Module.End.id_pow])

end Gen

section Model

variable {Λ : Type} [CommRing Λ] {Gf : Type} [Group Gf] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (π : G →* Gf) (Γ : Subgroup G) [Γ.Normal] {S : Type} (I : S → Subgroup G)
  (ψ : G) (t : S → S) (h : S → Γ) (hI : BdryCompat Γ I ψ t h)
  [Finite Λ] [Fintype Gf] {M : Type} [AddCommGroup M] [Module Λ M] [Finite M] (τ : Representation Λ Gf M)
  {l N : ℕ} (hΛ : ((l ^ N : ℕ) : Λ) = 0) (hall : H2All Λ G Γ l N) (hallI : ∀ s, H2All Λ G (Γ ⊓ I s) l N)
  (hπ : IsOpen (π.ker : Set G))

variable (m : ℕ)

theorem trace_pow0 :
    LinearMap.trace Λ _ (coinvMap ((ρPC Λ π Γ I 0).tprod τ) (TensorProduct.map (frobPC Λ π Γ I ψ t h hI 0 ^ m)
      LinearMap.id) (isEquivariant_tensorMap (isEquivariant_pow (frobPC_equiv π Γ I ψ t h hI 0) m)
        isEquivariant_id)) = LinearMap.trace Λ M (τ (π ψ) ^ m) := by
  rw [coinvMap_tensor_pow _ τ (frobPC_equiv π Γ I ψ t h hI 0) m]
  exact trace_eq_of_intertwine _ _ _ (intertwine_pow _ (pcIso0_frob (π := π) (Γ := Γ) (I := I) (ψ := ψ) (t := t)
    (h := h) (hI := hI) (τ := τ)) m)

include hΛ hall hπ in
theorem trace_pow1 [Fintype S] [DecidableEq S] :
    LinearMap.trace Λ _ (coinvMap ((ρPC Λ π Γ I 1).tprod τ) (TensorProduct.map (frobPC Λ π Γ I ψ t h hI 1 ^ m)
      LinearMap.id) (isEquivariant_tensorMap (isEquivariant_pow (frobPC_equiv π Γ I ψ t h hI 1) m)
        isEquivariant_id)) = LinearMap.trace Λ _ (frob1 (τ.comp π) Γ ψ t h ^ m) := by
  rw [coinvMap_tensor_pow _ τ (frobPC_equiv π Γ I ψ t h hI 1) m]
  exact trace_eq_of_intertwine _ _ _ (intertwine_pow _ (pcIso1_frob (π := π) (Γ := Γ) (I := I) (ψ := ψ) (t := t)
    (h := h) (hI := hI) (τ := τ) (hΛ := hΛ) (hall := hall) (hπ := hπ)) m)

include hΛ hallI hπ in
theorem trace_pow2 [Fintype S] [DecidableEq S] :
    LinearMap.trace Λ _ (coinvMap ((ρPC Λ π Γ I 2).tprod τ) (TensorProduct.map (frobPC Λ π Γ I ψ t h hI 2 ^ m)
      LinearMap.id) (isEquivariant_tensorMap (isEquivariant_pow (frobPC_equiv π Γ I ψ t h hI 2) m)
        isEquivariant_id)) = LinearMap.trace Λ _ (frob2 (τ.comp π) Γ I ψ t h hI ^ m) := by
  rw [coinvMap_tensor_pow _ τ (frobPC_equiv π Γ I ψ t h hI 2) m]
  exact trace_eq_of_intertwine _ _ _ (intertwine_pow _ (pcIso2_frob (π := π) (Γ := Γ) (I := I) (ψ := ψ) (t := t)
    (h := h) (hI := hI) (τ := τ) (hΛ := hΛ) (hallI := hallI) (hπ := hπ)) m)

include hΛ hall hallI hπ in
/-- **Lefschetz trace formula for the powers of the Frobenius** on the cone complex:
`Tr(F^m | M) - Tr(F^m | K¹(M)) + Tr(F^m | K²(M)) = Σ_c L(frobPC^m)[c] · Tr(τ(c)⁻¹ | M)`. -/
theorem lefschetz_frob_pow [IsLocalRing Λ] [Fintype (ConjClasses Gf)] [Fintype S] [DecidableEq S]
    [∀ i, Module.Free Λ (PC Λ π Γ I i)] [∀ i, Module.Finite Λ (PC Λ π Γ I i)]
    (hρ : ∀ i, IsProj (ρPC Λ π Γ I i)) [Module.Free Λ M] [Module.Finite Λ M] :
    LinearMap.trace Λ M (τ (π ψ) ^ m) - LinearMap.trace Λ _ (frob1 (τ.comp π) Γ ψ t h ^ m) +
      LinearMap.trace Λ _ (frob2 (τ.comp π) Γ I ψ t h hI ^ m) =
      ∑ c : ConjClasses Gf, lefschetz (ρPC Λ π Γ I) 2 (fun i => frobPC Λ π Γ I ψ t h hI i ^ m) c *
        twChar τ LinearMap.id c := by
  have H := lefschetz_PC π Γ I hρ (M := M) (τ := τ) (φ := fun i => frobPC Λ π Γ I ψ t h hI i ^ m)
    (fun i => isEquivariant_pow (frobPC_equiv π Γ I ψ t h hI i) m) (ψ := LinearMap.id) (isEquivariant_id (ρ := τ))
  beta_reduce at H
  rw [trace_pow0 π Γ I ψ t h hI τ m, trace_pow1 π Γ I ψ t h hI τ hΛ hall hπ m,
    trace_pow2 π Γ I ψ t h hI τ hΛ hallI hπ m] at H
  exact H

end Model

end

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B1_GalTr =====
section

/-!
# S4-EtArith-B1 (8) FrobW, step F1: `Gal(Ω/K)` acts transitively on the primes of `integralClosure A Ω` over a prime

`A` an integrally closed domain with fraction field `K`, `Ω/K` Galois (e.g. `Ω = K^sep`, infinite). With the Krull
topology on `Gal(Ω/K)` (profinite) and the restriction action on `B = integralClosure A Ω` (discrete), `A = B^G`, so
Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite` applies:
* **`exists_galB_conj`**: two primes `P`, `Q` of `B` over the same prime of `A` are conjugate by an
  `A`-automorphism `σ` of `Ω`: `b ∈ P ↔ galB σ b ∈ Q` (EtCompact SpecLift's `galB`).
Used to compare the specialization morphisms `spHom t s 𝔓` for different primes `𝔓` over a closed point `t`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace RamanujanPetersson
namespace EtArithB1

open RamanujanPetersson.EtCompact.SpecLift IntermediateField

noncomputable section

section GalTr

variable (A K Ω : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Field Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]

/-- The restriction action of `Gal(Ω/K)` on `B = integralClosure A Ω` (Mathlib's AKLB action). -/
abbrev galAct : MulSemiringAction Gal(Ω/K) (integralClosure A Ω) :=
  IsIntegralClosure.MulSemiringAction A K Ω (integralClosure A Ω)

omit [IsDomain A] [IsIntegrallyClosed A] in
theorem galAct_coe (g : Gal(Ω/K)) (b : integralClosure A Ω) :
    letI := galAct A K Ω
    ((g • b : integralClosure A Ω) : Ω) = g (b : Ω) :=
  algebraMap_galRestrict_apply (A := A) (K := K) (L := Ω) (B := integralClosure A Ω) g b

theorem galAct_smulComm : letI := galAct A K Ω
    SMulCommClass Gal(Ω/K) A (integralClosure A Ω) := by
  letI := galAct A K Ω
  refine ⟨fun g a b => Subtype.ext ?_⟩
  rw [galAct_coe, Subalgebra.coe_smul, Subalgebra.coe_smul, galAct_coe, Algebra.smul_def, Algebra.smul_def,
    map_mul, IsScalarTower.algebraMap_apply A K Ω a, AlgEquiv.commutes]

theorem galAct_invariant : letI := galAct A K Ω
    Algebra.IsInvariant A (integralClosure A Ω) Gal(Ω/K) := by
  letI := galAct A K Ω
  refine ⟨fun b hb => ?_⟩
  have hfix : ∀ g : Gal(Ω/K), g (b : Ω) = (b : Ω) := fun g => by
    rw [← galAct_coe, hb g]
  have hbot := (InfiniteGalois.mem_bot_iff_fixed (b : Ω)).2 hfix
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hbot
  have hint : IsIntegral A (algebraMap K Ω c) := hc ▸ b.2
  have hint' : IsIntegral A c :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K Ω) (algebraMap K Ω).injective).1 hint
  obtain ⟨a, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  refine ⟨a, Subtype.ext ?_⟩
  rw [← hc, ← IsScalarTower.algebraMap_apply]
  rfl

theorem galAct_continuous : letI := galAct A K Ω; letI : TopologicalSpace (integralClosure A Ω) := ⊥
    ContinuousSMul Gal(Ω/K) (integralClosure A Ω) := by
  letI := galAct A K Ω
  letI : TopologicalSpace (integralClosure A Ω) := ⊥
  haveI : DiscreteTopology (integralClosure A Ω) := ⟨rfl⟩
  refine ⟨continuous_prod_of_discrete_right.2 fun b => continuous_discrete_rng.2 fun c => ?_⟩
  haveI : FiniteDimensional K K⟮(b : Ω)⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (b : Ω))
  have hU := IntermediateField.fixingSubgroup_isOpen K⟮(b : Ω)⟯
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(g * ·) '' (K⟮(b : Ω)⟯.fixingSubgroup : Set Gal(Ω/K)), ?_, (Homeomorph.mulLeft g).isOpenMap _ hU,
    ⟨1, Subgroup.one_mem _, mul_one g⟩⟩
  rintro _ ⟨u, hu, rfl⟩
  have hub : u (b : Ω) = b := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _
    (IntermediateField.mem_adjoin_simple_self K (b : Ω))
  show (g * u) • b = c
  have : (g * u) • b = g • b := Subtype.ext (by rw [galAct_coe, galAct_coe, AlgEquiv.mul_apply, hub])
  rw [this]
  exact hg

include K in
/-- **Transitivity**: primes `P`, `Q` of `integralClosure A Ω` over the same prime of `A` are conjugate by an
`A`-automorphism of `Ω`. -/
theorem exists_galB_conj (P Q : Ideal (integralClosure A Ω)) [P.IsPrime] [Q.IsPrime]
    (h : P.comap (algebraMap A (integralClosure A Ω)) = Q.comap (algebraMap A (integralClosure A Ω))) :
    ∃ σ : Ω ≃ₐ[A] Ω, ∀ b, b ∈ P ↔ galB σ b ∈ Q := by
  letI := galAct A K Ω
  letI : TopologicalSpace (integralClosure A Ω) := ⊥
  haveI : DiscreteTopology (integralClosure A Ω) := ⟨rfl⟩
  haveI := galAct_smulComm A K Ω
  haveI := galAct_invariant A K Ω
  haveI := galAct_continuous A K Ω
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := Gal(Ω/K)) P Q h
  refine ⟨g.restrictScalars A, fun b => ?_⟩
  have hb : galB (g.restrictScalars A) b = g • b := Subtype.ext (by rw [galB_coe, galAct_coe]; rfl)
  rw [hb, hg, Ideal.smul_mem_pointwise_smul_iff]

end GalTr

end

end EtArithB1
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_P_StkIso =====
section

/-!
# S4-EtArith-P, part Pa4: functoriality of the stalk maps along `σ`; `stalkTr` is an iso for iso squares

S4-EtPBC-C1's `ptMor s t σ hσ : t.point ⟶ s.point` and `stalkMor s t σ hσ = (ptMor ..).sheafFiber` are
functorial in `σ`:

* `ptMor_comp`, `ptMor_id`; `stalkMor_comp`, `stalkMor_id`, `stalkMor_congr`;
* `isIso_stalkMor`: `stalkMor` is an isomorphism when `σ` is;
* `isIso_stalkTr`: the stalk transport `SqMor.stalkTr` along a morphism of squares whose `σ` is an isomorphism
  is an isomorphism (e.g. `EtArithA.sigSqMor`, where `σ = σ_K(τ)`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1

universe u

section Pt

variable {S : Scheme.{u}} (s t w : GeomPt S)

theorem ptMor_comp (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hσ : σ ≫ s.pt = t.pt)
    (σ' : Spec (CommRingCat.of w.Ω) ⟶ Spec (CommRingCat.of t.Ω)) (hσ' : σ' ≫ t.pt = w.pt) :
    ptMor t w σ' hσ' ≫ ptMor s t σ hσ =
      ptMor s w (σ' ≫ σ) (by rw [Category.assoc, hσ, hσ']) := by
  apply GrothendieckTopology.Point.hom_ext
  rw [GrothendieckTopology.Point.comp_hom]
  unfold ptMor
  dsimp only
  rw [← Functor.whiskerLeft_comp, ← Functor.map_comp, ← op_comp]
  have h : ((Over.homMk σ' hσ' : Over.mk w.pt ⟶ Over.mk t.pt) ≫
      (Over.homMk σ hσ : Over.mk t.pt ⟶ Over.mk s.pt)) =
      (Over.homMk (σ' ≫ σ) (by simp [hσ, hσ']) : Over.mk w.pt ⟶ Over.mk s.pt) :=
    Over.OverMorphism.ext rfl
  simp only [h]

theorem ptMor_id : ptMor s s (𝟙 _) (Category.id_comp _) = 𝟙 s.point := by
  apply GrothendieckTopology.Point.hom_ext
  rw [GrothendieckTopology.Point.id_hom]
  unfold ptMor
  dsimp only
  have h : (Over.homMk (𝟙 (Spec (CommRingCat.of s.Ω))) (Category.id_comp _) :
      Over.mk s.pt ⟶ Over.mk s.pt) = 𝟙 _ := Over.OverMorphism.ext rfl
  simp only [h, op_id]
  rfl

variable (Λ : Type u) [CommRing Λ]

theorem stalkMor_congr {σ₁ σ₂ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)} (h : σ₁ = σ₂)
    (h₁ : σ₁ ≫ s.pt = t.pt) (h₂ : σ₂ ≫ s.pt = t.pt) : stalkMor s t σ₁ h₁ Λ = stalkMor s t σ₂ h₂ Λ := by
  subst h
  rfl

theorem stalkMor_comp (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)) (hσ : σ ≫ s.pt = t.pt)
    (σ' : Spec (CommRingCat.of w.Ω) ⟶ Spec (CommRingCat.of t.Ω)) (hσ' : σ' ≫ t.pt = w.pt) :
    stalkMor s t σ hσ Λ ≫ stalkMor t w σ' hσ' Λ =
      stalkMor s w (σ' ≫ σ) (by rw [Category.assoc, hσ, hσ']) Λ := by
  unfold stalkMor
  rw [← GrothendieckTopology.Point.Hom.sheafFiber_comp, ptMor_comp]

theorem stalkMor_id : stalkMor s s (𝟙 _) (Category.id_comp _) Λ = 𝟙 _ := by
  unfold stalkMor
  rw [ptMor_id, GrothendieckTopology.Point.Hom.sheafFiber_id]
  rfl

/-- **`stalkMor` along an isomorphism is an isomorphism.** -/
theorem isIso_stalkMor (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)) [IsIso σ]
    (hσ : σ ≫ s.pt = t.pt) : IsIso (stalkMor s t σ hσ Λ) := by
  have h' : inv σ ≫ t.pt = s.pt := by rw [← hσ, IsIso.inv_hom_id_assoc]
  refine ⟨stalkMor t s (inv σ) h' Λ, ?_, ?_⟩
  · rw [stalkMor_comp, stalkMor_congr s s Λ (IsIso.inv_hom_id σ) _ (Category.id_comp _), stalkMor_id]
  · rw [stalkMor_comp, stalkMor_congr t t Λ (IsIso.hom_inv_id σ) _ (Category.id_comp _), stalkMor_id]

theorem isIso_stalkMor_app (σ : Spec (CommRingCat.of t.Ω) ⟶ Spec (CommRingCat.of s.Ω)) [IsIso σ]
    (hσ : σ ≫ s.pt = t.pt) (G : EtSh Λ S) : IsIso ((stalkMor s t σ hσ Λ).app G) := by
  have := isIso_stalkMor s t Λ σ hσ
  infer_instance

end Pt

section Sq

variable {Λ : Type u} [CommRing Λ]
variable {P₁ S₁ P₂ S₂ : Scheme.{u}} {g₁ : P₁ ⟶ S₁} {g₂ : P₂ ⟶ S₂} {s₁ : GeomPt S₁} {s₂ : GeomPt S₂}
  (m : SqMor g₁ g₂ s₁ s₂)

/-- **The stalk transport along a square with `σ` an isomorphism is an isomorphism.** -/
theorem isIso_stalkTr [IsIso m.σ] (G : EtSh Λ S₁) : IsIso (m.stalkTr G) := by
  have := isIso_stalkMor_app s₁ (s₂.map m.eS) Λ m.σ m.wσ.symm G
  unfold SqMor.stalkTr isoInvN
  infer_instance

end Sq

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

variable (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]

/-- **Primes of `integralClosure A Ω_genS` over one prime of `A` are conjugate by some `conj g`.** -/
theorem exists_conj_of_primes (P Q : Ideal (integralClosure A (SeparableClosure (κ0 A)))) [P.IsPrime] [Q.IsPrime]
    (h : P.comap (algebraMap A (integralClosure A (SeparableClosure (κ0 A)))) =
      Q.comap (algebraMap A (integralClosure A (SeparableClosure (κ0 A))))) :
    ∃ g : Gal (genPt A), ∀ b, b ∈ P ↔ galB (conj A g) b ∈ Q := by
  obtain ⟨σ', hσ'⟩ := exists_galB_conj A (κ0 A) (SeparableClosure (κ0 A)) P Q h
  have hf : ∀ x : κ0 A, σ' (algebraMap (κ0 A) (SeparableClosure (κ0 A)) x) =
      algebraMap (κ0 A) (SeparableClosure (κ0 A)) x := by
    have e := IsLocalization.ringHom_ext (nonZeroDivisors A) (S := κ0 A)
      (j := (σ' : SeparableClosure (κ0 A) →+* SeparableClosure (κ0 A)).comp
        (algebraMap (κ0 A) (SeparableClosure (κ0 A))))
      (k := algebraMap (κ0 A) (SeparableClosure (κ0 A))) (RingHom.ext fun a => by
        simp only [RingHom.comp_apply, RingHom.coe_coe]
        rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes])
    exact fun x => congrArg (fun f => f x) e
  obtain ⟨g, hg⟩ := conj_surj A (AlgEquiv.ofRingEquiv (f := σ'.toRingEquiv) hf)
  refine ⟨g, fun b => (hσ' b).trans ?_⟩
  have e : galB σ' b = galB (conj A g) b :=
    Subtype.ext ((galB_coe σ' b).trans ((hg (b : SeparableClosure (κ0 A))).symm.trans (galB_coe (conj A g) b).symm))
  exact Iff.of_eq (congrArg (· ∈ Q) e)

end Conj

section Pts

end Pts

end RamanujanPetersson.EtArithB1

end


end


