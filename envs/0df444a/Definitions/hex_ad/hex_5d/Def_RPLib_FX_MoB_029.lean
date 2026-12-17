-- Prove2me | Definitions.hex_ad.hex_5d.Def_RPLib_FX_MoB_029
-- name    : RPLib_FX_MoB_029
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:13:56.610266+00:00
-- url     : https://prove2.me/theorems/ad5dd866-b322-5983-be97-f7d6607b0f2b
-- title:
--   Katz's fourth-moment reduction, library file 029
-- statement:
--   File 029 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_B_Van5A`: S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`
--   * `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
--   * `S4.Def_RP_EtPD2_B_Tr`: S4-EtPD2-B, part 4b: a trace `H⁴_c(A², Λ) ≃ₗ Λ` for `hc4Fun`
--   * `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_23.hex_0e.Def_RPLib_FX_EtCupB_019
import Definitions.hex_48.hex_99.Def_RPLib_FX_MoB_009
import Definitions.hex_56.hex_99.Def_RPLib_FX_MoB_026

/-!
# Katz's fourth-moment bound, library file 029

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_B_Van5A`: S4-EtPD2-B, part 1c: `H^n_c(A^2, F) = 0` for `n > 4`
* `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
* `S4.Def_RP_EtPD2_B_Tr`: S4-EtPD2-B, part 4b: a trace `H⁴_c(A², Λ) ≃ₗ Λ` for `hc4Fun`
* `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
-/

set_option autoImplicit false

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

/-- **`H⁴_c(A², -)` on constant sheaves** as an `HcFun`. -/
def hc4Fun : HcFun Λ :=
  (hcCoh (An.cpt K 2) 4 (A2.h5 K Λ p l hl m hΛ)).toHcFun (cS2 K Λ)

theorem hc4Fun_map {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (x : (hc4Fun K Λ p l hl m hΛ).obj M) :
    (hc4Fun K Λ p l hl m hΛ).map g x = hcMapU Λ (An.cpt K 2) ((cS2 K Λ).map g) 4 x := rfl

/-- `(hc4Fun ..).obj M` is `H⁴_c(A², M_{A²})` (definitionally), as a named equivalence. -/
def hc4Equiv (M : ModuleCat.{0} Λ) :
    (hc4Fun K Λ p l hl m hΛ).obj M ≃ₗ[Λ] (An.cpt K 2).Hc Λ Set.univ ((cS2 K Λ).obj M) 4 :=
  LinearEquiv.refl Λ _

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_Tr =====
section

/-!
# S4-EtPD2-B, part 4b: a trace `H⁴_c(A², Λ) ≃ₗ Λ` for `hc4Fun`

* `A2.nonempty_hc4L`: `hc4Fun.obj Λ = H⁴_c(A², Λ) ≃ₗ[Λ] Λ` (`hc4Equiv`, then S4-EtPBC-C3's `An.rTrK` at the geometric
  point of `Spec K`, as C3's `An.nonempty_hcEquivL`; stated at `An K 2` and degree `4`, not `An K (1 + 1)` and
  `2 * 1 + 2`: that conversion costs the kernel ~6 s more);
* **`trA2 : hc4Fun.obj Λ ≃ₗ[Λ] Λ`** (a choice, as S4-EtH2-C's `trA1`; the twist `(2)` is trivialised over `K = K̄`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2B

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3 RamanujanPetersson.EtLin
  RamanujanPetersson.EtH2C RamanujanPetersson.EtArithA

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **`H⁴_c(A², Λ) ≃ₗ[Λ] Λ`** for `hc4Fun` (untwisted, `An.rTrK`). -/
theorem A2.nonempty_hc4L : Nonempty ((hc4Fun K Λ p l hl m hΛ).obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ) := by
  obtain ⟨e1⟩ := nonempty_stalkFibL (An.cpt K 2) (geomPtAt (specPt K))
    (IsTower.good K Λ p l hl m hΛ (𝟙 _) (geomPtAt (specPt K)) (isTower_An K 1)) (unitSh Λ (An K 2)) 4
  obtain ⟨e2⟩ := nonempty_hcFibL (An.cpt K 2) (geomPtAt (specPt K)) (unitSh Λ (An K 2)) 4
  exact ⟨(hc4Equiv K Λ p l hl m hΛ (ModuleCat.of Λ Λ)).trans ((e1.trans e2).symm.trans
    (((geomPtAt (specPt K)).stalkF Λ).mapIso (An.rTrK K Λ p l hl m hΛ 1) ≪≫
      constStalkIso Λ _ (ModuleCat.of Λ Λ)).toLinearEquiv)⟩

/-- **A trace `H⁴_c(A², Λ) ≃ₗ[Λ] Λ`** for `hc4Fun` (`A2.nonempty_hc4L`). -/
def trA2 : (hc4Fun K Λ p l hl m hΛ).obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ :=
  (A2.nonempty_hc4L K Λ p l hl m hΛ).some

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


