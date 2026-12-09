-- Prove2me | Definitions.hex_b7.hex_8c.Def_RPLib_FX_EtH2C_046
-- name    : RPLib_FX_EtH2C_046
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:41:09.240204+00:00
-- url     : https://prove2.me/theorems/b78c546d-1d55-5337-9ca7-8468a2c5c2b5
-- title:
--   H^2_c on the affine line as coinvariants of the generic stalk, library file 046
-- statement:
--   File 046 of the library for $H^2_c$ of a lisse sheaf on the affine line as coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtCompact_H2Pid`: S4-EtCompact, part 62: `H²(Spec A, Λ) = 0` for a PID with `cd(κ(η)) ≤ 1` (curve core, degree 2)
--   * `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
--   * `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
--   * `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
--   * `S4.Def_RP_EtH2C_IsoB`: S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`
--
--   **Formalization note.** One file of a library formalizing the isomorphism $H^2_c(\mathbb{A}^1_k, G) \cong (G_{\bar\eta})_{\pi_1}$ for an arithmetic lisse étale sheaf $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on the affine line over an algebraically closed field $k$ algebraic over a finite field, $\Lambda$ finite with $\ell^m \Lambda = 0$, $\ell \neq p$: compact supports through the chart $\mathbb{A}^1_k \subset \mathbb{P}^1_k$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{\mathbb{P}^1}, j_! G)$), excision and Leray sequences, Kummer theory and inertia at the boundary, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^2_c(\mathbb{A}^1_k, \Lambda) \cong \Lambda$. It builds on `RPLib_F2_*`, `RPLib_FX_GOSC_*`, `RPLib_FX_EtArtinVan_*` and `RPLib_FX_EtH2W_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension of curves) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_5d.hex_07.Def_RPLib_FX_EtH2C_039
import Definitions.hex_ec.hex_53.Def_RPLib_FX_EtH2C_042

/-!
# H^2_c on the affine line as coinvariants of the generic stalk, library file 046

Declarations of the formalization of H^2_c(A^1_k, G) = (G_η̄)_{π₁} for arithmetic lisse étale sheaves
G of Λ-modules on the affine line over an algebraically closed field k algebraic over a finite field
(Λ finite, l^m Λ = 0, l ≠ p): compact supports through the chart of P^1, Leray and excision sequences,
Kummer theory and inertia at the boundary, the canonical quotient to the constant sheaf on the
coinvariants and the trace H^2_c(A^1, Λ) ≃ Λ, re-hosted declaration by declaration from the library
modules below, on top of RPLib_F2_*, RPLib_FX_GOSC_*, RPLib_FX_EtArtinVan_* and RPLib_FX_EtH2W_*.
Each module contributes the declarations assigned to this file, copied verbatim with the module's own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtCompact_H2Pid`: S4-EtCompact, part 62: `H²(Spec A, Λ) = 0` for a PID with `cd(κ(η)) ≤ 1` (curve core, degree 2)
* `S4.Def_RP_EtH2C_InfC2`: S4-EtH2-C phase T (InfC2): the tame step at `∞`
* `S4.Def_RP_EtH2C_Fin3`: S4-EtH2-C (F7, transfer): `H1K` of `A¹` at `∞` is finite
* `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
* `S4.Def_RP_EtH2C_IsoB`: S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`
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

end Point

section P1

variable (K : Type u) [Field K] [IsAlgClosed K] (Λ : Type u) [CommRing Λ]

theorem P1.hc_diff_eq_zero (F : EtSh Λ (P1 K)) (n : ℕ)
    (e : HcSet Λ (Set.univ \ ((chartA1 K).opensRange : Set (P1 K))) F (n + 1)) : e = 0 := by
  revert e
  rw [P1.univ_diff_range_chartA1]
  exact P1.hc_inf_eq_zero K Λ F n

end P1

end RamanujanPetersson.EtCompact

end

end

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

/-- **`H²(A¹_k, Λ) = 0`** (`k` algebraically closed, `ℓ ≠ char k`, `ℓ^m = 0` in `Λ`). -/
theorem H_A1_two_eq_zero (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime]
    (hl : (l : k) ≠ 0) (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)
    (e : H Λ (unitSh Λ (Spec (CommRingCat.of k[X]))) 2) : e = 0 := by
  have : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  have hlm : ((l ^ m : ℕ) : k) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hl
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_ne k hlm
  have hdA : IsUnit ((l ^ m : ℕ) : k[X]) := by
    rw [← map_natCast (C : k →+* k[X])]
    exact isUnit_C.2 (isUnit_iff_ne_zero.2 hlm)
  exact H_two_eq_zero_of_root k[X] (fun M e => H_genPt_eq_zero k l hl m hΛ 0 M e) hdA
    (hζ.map_of_injective C_injective) hΛ e

end RamanujanPetersson.EtCompact.H2Pid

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

theorem continuous_psiII : Continuous (psiII k FK) :=
  ((continuous_psiInf k FK).comp continuous_subtype_val).subtype_mk _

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

theorem continuous_psiIIb (b : {b : P1 k // b ∉ Set.range (chartA1 k)}) : Continuous (psiIIb k FK b) :=
  (continuous_subtype_val.comp (continuous_psiII k FK)).subtype_mk _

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

/-- `H³_c(A¹, F) = 0`. -/
theorem h3_A1 {l m : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    ∀ (F : EtSh Λ (A1 k)) (e : (A1.cpt k).Hc Λ Set.univ F 3), e = 0 :=
  fun F e => CurveHn.A1.hc_add_three_eq_zero_all k l hl m hΛ Set.univ F 0 e

end Geo

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_IsoB =====
section

/-!
# S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`

`H²_c(A¹, q_G)` is onto (`q_G` epi, `H³_c = 0`); `cG` composes it with `hc2Equiv` and the Eilenberg-Watts
identification `HcFun.iotaEquiv` (trace `trA1`).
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

/-- `H²_c(A¹, q_G)` is onto (right exactness of `H²_c`, `q_G` epi). -/
theorem hcMapU_qG_surjective (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) {l m : ℕ} [Fact l.Prime]
    (hl : (l : k) ≠ 0) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    Function.Surjective (hcMapU Λ (A1.cpt k) (qG k FK G hG) 2) := by
  have := epi_qG k FK G hG
  have hS : (ShortComplex.mk (kernel.ι (qG k FK G hG)) (qG k FK G hG) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  exact hcMapU_surjective (A1.cpt k) hS 2 (h3_A1 k hl hΛ _)

end Geo

end RamanujanPetersson.EtH2C

end

end


