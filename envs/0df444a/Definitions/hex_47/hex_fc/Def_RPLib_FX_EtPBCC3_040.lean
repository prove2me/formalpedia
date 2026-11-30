-- Prove2me | Definitions.hex_47.hex_fc.Def_RPLib_FX_EtPBCC3_040
-- name    : RPLib_FX_EtPBCC3_040
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T17:02:19.221301+00:00
-- url     : https://prove2.me/theorems/47fc7d30-cdaa-51f5-8037-ebcf875082d4
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 040
-- statement:
--   File 040 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_A1V`: S4-EtPBC-C3, part 7: `R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_2d.hex_69.Def_RPLib_FX_EtPBCC3_039

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 040

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_A1V`: S4-EtPBC-C3, part 7: `R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_A1V =====
section

/-!
# S4-EtPBC-C3, part 7: `R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`

`S` noetherian, locally of finite type over `K` (algebraically closed), `A^1_S ⊆ P^1_S` the compactification
`A1.cptOver K gS`. The stalk at a closed point `x` is `H^q_c` of the fibre (`rshriek_stalk_A1`), which is
`H^q_c(A^1_K, Λ)` (`fibA1Iso`, `hcTr`), zero for `q ≠ 2` (`A1.hc_unit_eq_zero`). This unit is the single owner of
this vanishing.

* **`A1.isZero_rshriek_unit`**: `R^q pr_! Λ = 0` for `q ≠ 2`;
* **`A1.isZero_rshriek_tw`**: `R^q pr_! Λ(n) = 0` for `q ≠ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtLin

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **`R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`.** -/
theorem A1.isZero_rshriek_unit (q : ℕ) (hq : q ≠ 2) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj (unitSh Λ (pullback (A1.toSpecK K) gS))) := by
  refine isZero_of_closed gS _ fun x hx => ?_
  show IsZero (stalk Λ _ x)
  have := isIso_geomPtAt gS x hx
  obtain ⟨e⟩ := rshriek_stalk_A1 K Λ p l hl m hΛ gS (geomPtAt x) (unitSh Λ (pullback (A1.toSpecK K) gS)) q
  have hz : ∀ z : (fibCpt (A1.cptOver K gS) (geomPtAt x)).Hc Λ Set.univ
      ((pull (fibA1Iso K gS (geomPtAt x)).eX.hom Λ).obj (unitSh Λ (A1 K))) q, z = 0 := fun z => by
    rw [← (hcTr (fibA1Iso K gS (geomPtAt x)) Λ (unitSh Λ (A1 K)) q).apply_symm_apply z,
      A1.hc_unit_eq_zero K Λ l hl m hΛ q hq ((hcTr (fibA1Iso K gS (geomPtAt x)) Λ (unitSh Λ (A1 K)) q).symm z),
      map_zero]
  have h0 : ∀ y : (fibCpt (A1.cptOver K gS) (geomPtAt x)).Hc Λ Set.univ
      ((pull (cptιX (A1.cptOver K gS) (geomPtAt x)) Λ).obj (unitSh Λ (pullback (A1.toSpecK K) gS))) q, y = 0 :=
    H_zero_of_iso (((fibCpt (A1.cptOver K gS) (geomPtAt x)).ext Λ).mapIso ((cutFunctor Λ Set.univ).mapIso
      ((pullUnit Λ (fibA1Iso K gS (geomPtAt x)).eX.hom).symm ≪≫
        pullUnit Λ (cptιX (A1.cptOver K gS) (geomPtAt x))))) hz
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => e.injective ((h0 _).trans (h0 _).symm)⟩

end RamanujanPetersson.EtPBC.C3

end

end


