-- Prove2me | Definitions.hex_74.hex_52.Def_RPLib_FX_EtPBCC3_020
-- name    : RPLib_FX_EtPBCC3_020
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T09:23:53.31901+00:00
-- url     : https://prove2.me/theorems/7452db56-576f-5065-aa27-98c8cbf1f4e0
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 020
-- statement:
--   File 020 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtPBC_B_RshA`: S4-EtPBC-B, D2: `P4` for the relative affine line and the coordinate projections of `A^n`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_73.hex_c6.Def_RPLib_FX_EtPBCC3_015

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 020

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Pres`: S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`
* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtPBC_B_RshA`: S4-EtPBC-B, D2: `P4` for the relative affine line and the coordinate projections of `A^n`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Pres =====
section

/-!
# S4-EtCompact, part 8: presentations and the set-indexed `H^*_c`

`cutWV W V F` only depends on the locally closed set `W ∩ Vᶜ` (up to a canonical chain of stalkwise
isomorphisms). So `HcSet S F n := H^n(X, cut S F)` (`cut` from `Def_RP_EtSheaves_CutSet`, which is
`cutWV (cutOpen S) (cutCompl S)`) is computed by any presentation `S = W ∩ Vᶜ`, and the excision
long exact sequence holds for every locally closed `S` and open `O`:
`… → H^n_c(S ∩ O) → H^n_c(S) → H^n_c(S \ O) → H^(n+1)_c(S ∩ O) → …` (E0Probe P2 in subset form).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

section Pres

end Pres

section HcSet

end HcSet

section SetExc

variable (F : EtSh Λ X) {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)

/-- Restriction `H^n_c(S) → H^n_c(S \ O)`. -/
def resC (n : ℕ) : HcSet Λ S F n →+ HcSet Λ (S \ (O : Set X)) F n :=
  ((hcSetEquiv F (wvSet_Z hS O) n).symm.toAddMonoidHom.comp (Hmap Λ (excComplex (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F).g n)).comp
    (hcSetEquiv F (wvSet_cut hS) n).toAddMonoidHom

/-- The boundary map `H^n_c(S \ O) → H^(n+1)_c(S ∩ O)`. -/
def bdSet (n : ℕ) : HcSet Λ (S \ (O : Set X)) F n →+ HcSet Λ (S ∩ (O : Set X)) F (n + 1) :=
  ((hcSetEquiv F (wvSet_U hS O) (n + 1)).symm.toAddMonoidHom.comp
    (excδ (cutOpen S) (le_sup_left : cutCompl S ≤ cutCompl S ⊔ O) F n)).comp
    (hcSetEquiv F (wvSet_Z hS O) n).toAddMonoidHom

/-- **Excision (sets), exactness at `H^n_c(S)`.** -/
theorem extO_resC_exact (n : ℕ) : Function.Exact (extO F hS O n) (resC F hS O n) :=
  exact_conj (hcSetEquiv F (wvSet_U hS O) n) (hcSetEquiv F (wvSet_cut hS) n)
    (hcSetEquiv F (wvSet_Z hS O) n) (exc_exact₂ (cutOpen S) le_sup_left F n)

end SetExc

end RamanujanPetersson.EtCompact

end

end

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

theorem P1.hc_inf_eq_zero (F : EtSh Λ (P1 K)) (n : ℕ) (e : HcSet Λ {P1.infPt K} F (n + 1)) : e = 0 :=
  hc_closedPt_eq_zero (P1.infPt K) Λ (P1.isClosed_infPt K) F n e

theorem P1.hc_diff_eq_zero (F : EtSh Λ (P1 K)) (n : ℕ)
    (e : HcSet Λ (Set.univ \ ((chartA1 K).opensRange : Set (P1 K))) F (n + 1)) : e = 0 := by
  revert e
  rw [P1.univ_diff_range_chartA1]
  exact P1.hc_inf_eq_zero K Λ F n

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_B_RshA =====
section

/-!
# S4-EtPBC-B, D2: `P4` for the relative affine line and the coordinate projections of `A^n`

* `rshriek_stalk_A1`: `(R^q f_! F)_s ≃+ H^q_c(X_s, F|X_s)` for `f : A^1_S ⟶ S` with its compactification
  `A1.cptOver K gS` (`P^1_S`), at `K`-rational `s` (`good_qV`);
* instances `IsNoetherian (An K n)`, `LocallyOfFiniteType (An.toSpecK K n)`;
* **`rshriek_stalk_An`**: the same for the coordinate projection `A^(n+1) ⟶ A^n` (`An.projCpt`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.Z3

section A1

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] (s : GeomPt S) [IsIso (s.pt ≫ gS)]

include p l hl m hΛ in
/-- **`P4` for `A^1_S ⟶ S`** at a `K`-rational geometric point. -/
theorem rshriek_stalk_A1 (F : EtSh Λ (pullback (A1.toSpecK K) gS)) (q : ℕ) :
    Nonempty (ToType ((s.stalkF Λ).obj (((A1.cptOver K gS).Rshriek Λ q).obj F)) ≃+
      (fibCpt (A1.cptOver K gS) s).Hc Λ Set.univ ((pull (cptιX (A1.cptOver K gS) s) Λ).obj F) q) :=
  rshriek_stalk (A1.cptOver K gS) s Λ (good_cptOver K Λ p l hl m hΛ gS s) F q

end A1

section An

end An

section AnProj

end AnProj

end RamanujanPetersson.EtPBC

end

end


