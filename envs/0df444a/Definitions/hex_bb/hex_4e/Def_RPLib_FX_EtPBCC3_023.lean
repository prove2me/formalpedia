-- Prove2me | Definitions.hex_bb.hex_4e.Def_RPLib_FX_EtPBCC3_023
-- name    : RPLib_FX_EtPBCC3_023
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T14:49:24.960381+00:00
-- url     : https://prove2.me/theorems/bb4e22b3-edfd-55d7-8c76-cc31b6e73aed
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 023
-- statement:
--   File 023 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
--   * `S4.Def_RP_EtPBC_C3_SpkL2`: S4-EtPBC-C3, part 4c: `H^q_c` of the fibre at a point with `s.pt` an isomorphism, `Λ`-linearly
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_91.hex_00.Def_RPLib_FX_EtPBCC3_016
import Definitions.hex_74.hex_52.Def_RPLib_FX_EtPBCC3_020

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 023

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Exc`: S4-EtCompact, part 28: excision on `P^1_K` at `∞` (O8a, file 2)
* `S4.Def_RP_EtPBC_C3_SpkL2`: S4-EtPBC-C3, part 4c: `H^q_c` of the fibre at a point with `s.pt` an isomorphism, `Λ`-linearly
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

/-- `H^1_c(A^1 ⊆ P^1, F) → H^1(P^1, cut univ F)` is surjective. -/
theorem P1.extO_one_surjective (F : EtSh Λ (P1 K)) :
    Function.Surjective (extO F (P1.isLocallyClosed_univ K) (chartA1 K).opensRange 1) := by
  intro a
  exact (extO_resC_exact F (P1.isLocallyClosed_univ K) (chartA1 K).opensRange 1 a).mp
    (P1.hc_diff_eq_zero K Λ F 0 _)

end P1

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtPBC_C3_SpkL2 =====
section

/-!
# S4-EtPBC-C3, part 4c: `H^q_c` of the fibre at a point with `s.pt` an isomorphism, `Λ`-linearly

* **`nonempty_hcFibL`**: `H^q_c(X_s, F|X_s) ≃ₗ[Λ] H^q_c(X, F)` when `s.pt` is an isomorphism (`hcTr` along
  `isoFib`, made `Λ`-linear by `extPullEquiv_smul`).
One `Nonempty` theorem per file (kernel cost, `scratch/kb/kernel_tax_linear_chain_c3.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLin

universe u

section Stalk

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B) {Λ : Type u} [CommRing Λ]

/-- **`H^q_c(X_s, F|X_s) ≃ₗ[Λ] H^q_c(X, F)`** when `s.pt` is an isomorphism (`hcTr` along `isoFib c s`, made
`Λ`-linear by `extPullEquiv_smul`). -/
theorem nonempty_hcFibL [IsIso s.pt] (F : EtSh Λ X) (q : ℕ) :
    Nonempty ((fibCpt c s).Hc Λ Set.univ ((pull (cptιX c s) Λ).obj F) q ≃ₗ[Λ] c.Hc Λ Set.univ F q) := by
  refine ⟨((hcTr (isoFib c s) Λ F q).toLinearEquiv ?_).symm⟩
  intro r x
  unfold hcTr
  exact trans_smul' _ _ (fun r y => extPullEquiv_smul (R := Λ) _ _ _ _ r y)
    (fun r y => (HisoL Λ (cutTrIso (isoFib c s) Λ F) q).map_smul r y) r x

end Stalk

end RamanujanPetersson.EtPBC.C3

end

end


