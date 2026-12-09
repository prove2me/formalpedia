-- Prove2me | Definitions.hex_24.hex_eb.Def_RPLib_FX_EtPD2B_006
-- name    : RPLib_FX_EtPD2B_006
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:55:10.351434+00:00
-- url     : https://prove2.me/theorems/24ebc221-791e-5430-82ae-847ced5f1dc8
-- title:
--   H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 006
-- statement:
--   File 006 of the library for the natural surjection from $H^4_c$ of the affine plane onto the coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
--   * `S4.Def_RP_EtPD2_B_Van5A`: S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`
--   * `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
--   * `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
--
--   **Formalization note.** One file of a library formalizing a natural surjection $c_G\colon H^4_c(\mathbb{A}^2_K, G) \twoheadrightarrow (G_{\bar\eta})_{\pi_1}$ for lisse étale sheaves $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on $\operatorname{Spec} K[x, y]$, $K$ algebraically closed, $\Lambda$ finite with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$: compact supports through $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1)^2}, j_! G)$), the vanishing of $H^5_c(\mathbb{A}^2_K, -)$ through the Leray sequence of the projection to $\mathbb{A}^1_K$, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^4_c(\mathbb{A}^2_K, M) \cong M$. It builds on the published libraries `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1*`, `RPLib_FX_EtLerayHcL_*`, `RPLib_FX_EtArithA_*` and `RPLib_FX_EtPD2A_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension), Exposé XVII (cohomology with proper supports) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_96.hex_2a.Def_RPLib_FX_EtPD2B_004

/-!
# H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 006

Declarations of the formalization of the natural surjection c_G : H^4_c(A^2_K, G) ->> (G_η̄)_{π₁} for lisse
étale sheaves G of Λ-modules on Spec K[x, y], K algebraically closed, Λ finite with l^m Λ = 0 and l
invertible in K: the isomorphism A^2 = A^1 ×_K (A^1 ×_K K) ≅ Spec K[x, y], the vanishing of H^5_c(A^2, -)
through the Leray sequence of the projection to A^1, the canonical quotient of G onto the constant sheaf
on the coinvariants, and the trace H^4_c(A^2, M) ≅ M, re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support, proper base change and
trace libraries RPLib_FX_EtPBC*, RPLib_FX_EtP1*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtLerayHcL_*,
RPLib_FX_EtArithA_* and RPLib_FX_EtPD2A_*. Each module contributes the declarations assigned to this
file, copied verbatim with the module's own `namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
* `S4.Def_RP_EtPD2_B_Van5A`: S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`
* `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
* `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_AnInd =====
section

/-!
# S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`

By induction through the relative one-row Leray isomorphism `anRelIso` of `S4-EtLeray` (fibres of
`An.projCpt K n = A1.cptOver K (An.toSpecK K n)`: `A1.isZero_rshriek_unit`, `A1.rUnit`), starting from `an1RIso`:

* **`An.isZero_rshriek`**: `R^q pr_! Λ = 0` for `q ≠ 2n + 2` (`pr : A^(n+1)_K ⟶ Spec K`);
* **`An.rTrK n`**: `R^(2n+2) pr_! Λ ≅ Λ`; **`An.rTrTwK n`**: `R^(2n+2) pr_! Λ(n+1) ≅ Λ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtLeray

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- `R^q (A^(n+1) ⟶ A^n)_! Λ = 0` for `q ≠ 2`. -/
theorem An.isZero_rshriek_proj (n q : ℕ) (hq : q ≠ 2) :
    IsZero (((An.projCpt K n).Rshriek Λ q).obj (unitSh Λ (An K (n + 1)))) :=
  A1.isZero_rshriek_unit K Λ p l hl m hΛ (An.toSpecK K n) q hq

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_EtPD2_B_Van5A =====
section

/-!
# S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`

* `H_gt_two_eq_zero`: sheaves on a closed subscheme of `P^1` have no cohomology above degree `2`;
* **`A2.hc_eq_zero_of_gt`** (`A^2 = An K 2`) and `A1A1.hc_eq_zero_of_gt` (`(A1.cpt K).prod (A1.cpt K)`), from the
  generic `hc_eq_zero_of_gt` of part 1b.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLeray RamanujanPetersson.EtOrth RamanujanPetersson.EtArtinVan
  RamanujanPetersson.EtCompact.CurveHn

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- **`H^n_c(A^2, F) = 0` for `n > 4`** and every sheaf `F` on `A^2 = An K 2`. -/
theorem A2.hc_eq_zero_of_gt (F : EtSh Λ (An K 2)) (n : ℕ) (hn : 4 < n)
    (e : (An.cpt K 2).Hc Λ Set.univ F n) : e = 0 :=
  haveI := (anZ_noeth_loft K 1).1
  haveI := (anZ_noeth_loft K 1).2
  haveI : IsClosedImmersion (show (An.cpt K 1).P ⟶ P1 K from
      pullback.fst (A1.cpt K).fbar (𝟙 (Spec (CommRingCat.of K)))) :=
    (inferInstance : IsClosedImmersion (pullback.fst (A1.cpt K).fbar (𝟙 (Spec (CommRingCat.of K)))))
  EtPD2B.hc_eq_zero_of_gt K Λ p l hl m hΛ (An.cpt K 1)
    (H_gt_two_eq_zero K Λ l hl m hΛ (show (An.cpt K 1).P ⟶ P1 K from
      pullback.fst (A1.cpt K).fbar (𝟙 (Spec (CommRingCat.of K))))) F n hn e

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Fun =====
section

/-!
# S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves

* `A2.h5`: `H⁵_c(A², -) = 0` (part 1c, `Def_RP_EtPD2_B_Van5A`);
* **`hc4Fun : HcFun Λ`**, `M ↦ H⁴_c(A², M_{A²})` (S4-EtH2-C `hcCoh ∘ constantSheaf`), with `hc4Equiv` (definitional)
  and `hc4Equiv_map`. The trace `trA2` is in `Def_RP_EtPD2_B_Tr`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtH2C RamanujanPetersson.EtArithA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- `H⁵_c(A², F) = 0`. -/
theorem A2.h5 : ∀ (F : EtSh Λ (An K 2)) (e : (An.cpt K 2).Hc Λ Set.univ F 5), e = 0 :=
  fun F e => A2.hc_eq_zero_of_gt K Λ p l hl m hΛ F 5 (by norm_num) e

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Surj =====
section

/-!
# S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`

For `G` lisse on `Spec K[x, y]`, pulled back to the tower model `A² = An K 2` along `a2Iso`:
* `qA2`: `a2Iso^* q_G : a2Iso^* G ↠ (N_G)_{A²}` (`epi_qA2`, `qA2_natural`; `pullConst_natural`);
* `hcMapU_qA2_surjective`: `H⁴_c(A², qA2)` is onto (right exactness of `H⁴_c`, as `H⁵_c(A², -) = 0`);
* **`cA2`**: `H⁴_c(A², a2Iso^* G) →ₗ[Λ] N_G = (G_η̄)_{π₁}`, `H⁴_c(A², qA2)` followed by `hc4Equiv` and the
  Eilenberg-Watts identification `HcFun.iotaEquiv` (trace `trA2`).
`cA2_surjective` is in `Def_RP_EtPD2_B_SurjP`, `cA2_natural` in `Def_RP_EtPD2_B_Nat`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2C
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArtinVan.Lisse

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
  (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK] [IsFractionRing (MvPolynomial (Fin 2) K) FK]

theorem epi_qA2 (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G) :
    Epi (qA2 K Λ FK G hG) := by
  have := epi_qA (MvPolynomial (Fin 2) K) FK G hG
  have := Functor.preservesEpimorphisms_of_adjunction (pullAdj (a2Iso K).hom Λ)
  unfold qA2
  exact epi_comp _ _

include p l hl m hΛ in
/-- `H⁴_c(A², a2Iso^* q_G)` is onto (right exactness of `H⁴_c`, `q_G` epi). -/
theorem hcMapU_qA2_surjective (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K))))
    (hG : IsLisse Λ G) : Function.Surjective (hcMapU Λ (An.cpt K 2) (qA2 K Λ FK G hG) 4) := by
  have := epi_qA2 K Λ FK G hG
  have hS : (ShortComplex.mk (kernel.ι (qA2 K Λ FK G hG)) (qA2 K Λ FK G hG) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
  exact hcMapU_surjective (An.cpt K 2) hS 4 (A2.h5 K Λ p l hl m hΛ _)

end RamanujanPetersson.EtPD2B

end

end


