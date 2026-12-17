-- Prove2me | Definitions.hex_1d.hex_cf.Def_RPLib_FX_MoB_032
-- name    : RPLib_FX_MoB_032
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:49:51.657376+00:00
-- url     : https://prove2.me/theorems/1dcf1d68-5b06-5fce-9d4e-bbe44f85e88c
-- title:
--   Katz's fourth-moment reduction, library file 032
-- statement:
--   File 032 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
--   * `S4.Def_RP_EtPD2_B_SurjP`: S4-EtPD2-B, part 5b (P13-D2-SURJ): **`c_G : H⁴_c(A², G) ↠ (G_η̄)_{π₁}` is onto** (`cA2_surjective`)
--   * `S4.Def_RP_MomentB_Mo2`: S4-MomentB, item 6a (part c2): `M4 ≤ k` from `|H⁴_c(A², ((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)|`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_78.hex_0f.Def_RPLib_FX_MoB_018
import Definitions.hex_1a.hex_a4.Def_RPLib_FX_MoB_019
import Definitions.hex_ad.hex_5d.Def_RPLib_FX_MoB_029

/-!
# Katz's fourth-moment bound, library file 032

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
* `S4.Def_RP_EtPD2_B_SurjP`: S4-EtPD2-B, part 5b (P13-D2-SURJ): **`c_G : H⁴_c(A², G) ↠ (G_η̄)_{π₁}` is onto** (`cA2_surjective`)
* `S4.Def_RP_MomentB_Mo2`: S4-MomentB, item 6a (part c2): `M4 ≤ k` from `|H⁴_c(A², ((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)|`
-/

set_option autoImplicit false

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

/-- **P13-D2-SURJ: the canonical map `c_G : H⁴_c(A², G) → N_G = (G_η̄)_{π₁}`**. -/
def cA2 (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G) :
    (An.cpt K 2).Hc Λ Set.univ ((pull (a2Iso K).hom Λ).obj G) 4 →ₗ[Λ]
      coinvA (MvPolynomial (Fin 2) K) FK G hG :=
  haveI := finite_coinvA (MvPolynomial (Fin 2) K) FK G hG
  (HcFun.iotaEquiv (hc4Fun K Λ p l hl m hΛ) (trA2 K Λ p l hl m hΛ)
      (coinvA (MvPolynomial (Fin 2) K) FK G hG)).symm.toLinearMap ∘ₗ
    ((hc4Equiv K Λ p l hl m hΛ (coinvA (MvPolynomial (Fin 2) K) FK G hG)).symm.toLinearMap ∘ₗ
      hcMapUL (An.cpt K 2) (qA2 K Λ FK G hG) 4)

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_EtPD2_B_SurjP =====
section

/-!
# S4-EtPD2-B, part 5b (P13-D2-SURJ): **`c_G : H⁴_c(A², G) ↠ (G_η̄)_{π₁}` is onto** (`cA2_surjective`)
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

/-- **`c_G` is onto.** -/
theorem cA2_surjective (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G) :
    Function.Surjective (cA2 K Λ p l hl m hΛ FK G hG) := by
  have h1 : Function.Surjective (hcMapUL (An.cpt K 2) (qA2 K Λ FK G hG) 4) := fun y => by
    obtain ⟨x, hx⟩ := hcMapU_qA2_surjective K Λ p l hl m hΛ FK G hG y
    exact ⟨x, by rw [hcMapUL_apply]; exact hx⟩
  have := finite_coinvA (MvPolynomial (Fin 2) K) FK G hG
  exact (HcFun.iotaEquiv (hc4Fun K Λ p l hl m hΛ) (trA2 K Λ p l hl m hΛ)
      (coinvA (MvPolynomial (Fin 2) K) FK G hG)).symm.surjective.comp
    ((hc4Equiv K Λ p l hl m hΛ (coinvA (MvPolynomial (Fin 2) K) FK G hG)).symm.surjective.comp h1)

end RamanujanPetersson.EtPD2B

end

end

-- ===== S4.Def_RP_MomentB_Mo2 =====
section

/-!
# S4-MomentB, item 6a (part c2): `M4 ≤ k` from `|H⁴_c(A², ((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)|`

`G`, `Ḡ` lisse-projective on `A² = Spec K[x, y]` over `Λ = O/𝔪^n` with `Ḡ ≅ G^∨`, geometric
monodromy of `G` equal to `redGL Λ r` in a basis `b` of `G_η̄`. If
`H⁴_c(A², ((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)` is finite with at most `|O/𝔪|^(k n + c)` elements, `c < n`, then the
fourth moment of `r(π₁) ⊆ GL d L` is at most `k`. This is the sheaf of MomentA's `momentIso`
(`G = auxR F N e 1`, `Ḡ = auxRbar F N e`, `Ḡ ≅ G^∨` by `EtCupB.auxDualU`); the bound on `H⁴_c` is
item 6b. Chain: `card_coinvConj_le_moment` (Mo1), `EtPD2B.cA2_surjective`,
`M4_le_of_card_coinvEndEnd_add` (Slk).

* `M4_le_of_card_H4c_moment`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact
  IsLocalRing

variable (K : Type) [Field K] [IsAlgClosed K] {Λ : Type} [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)
  (FK : Type) [Field FK] [Algebra (MvPolynomial (Fin 2) K) FK]
  [IsFractionRing (MvPolynomial (Fin 2) K) FK]

include p l hl m hΛ in
/-- **Item 7 from the moment sheaf**: `M4 (r(π₁) ⊆ GL d L) ≤ kk` from
`|H⁴_c(A², ((G ⊗ G) ⊗ Ḡ) ⊗ Ḡ)| ≤ |κ_O|^(kk n + c)`, `c < n`, `Ḡ ≅ G^∨`. -/
theorem M4_le_of_card_H4c_moment {G Gb : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))}
    (hG : IsLisseProj Λ G) (hGb : IsLisseProj Λ Gb) (eb : Gb ≅ dualSh G)
    {O L : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field L] [Algebra O L]
    [IsFractionRing O L] [Finite (O ⧸ maximalIdeal O)] [Algebra O Λ]
    (hsur : Function.Surjective (algebraMap O Λ)) {n kk c : ℕ} (hc : c < n)
    (hkill : ∀ a ∈ maximalIdeal O ^ n, algebraMap O Λ a = 0)
    (hker : ∀ a, algebraMap O Λ a = 0 → a ∈ maximalIdeal O ^ n)
    {d : Type} [Fintype d] [DecidableEq d]
    (b : Module.Basis d Λ (stalk Λ G (genPt (MvPolynomial (Fin 2) K))))
    (r : Pi1 (MvPolynomial (Fin 2) K) FK →* GL d O)
    (hσ : ∀ γ, LinearMap.toMatrix b b (EssSurj.fibRep (MvPolynomial (Fin 2) K) FK G hG.isLisse γ) =
      (redGL Λ r γ : Matrix d d Λ))
    [Finite ((An.cpt K 2).Hc Λ Set.univ
      ((pull (EtPD2B.a2Iso K).hom Λ).obj (((G ⊗ G) ⊗ Gb) ⊗ Gb)) 4)]
    (hcard : Nat.card ((An.cpt K 2).Hc Λ Set.univ
      ((pull (EtPD2B.a2Iso K).hom Λ).obj (((G ⊗ G) ⊗ Gb) ⊗ Gb)) 4) ≤
      Nat.card (O ⧸ maximalIdeal O) ^ (kk * n + c)) :
    Larsen.M4 (redGL L r).range ≤ kk := by
  refine M4_le_of_card_coinvEndEnd_add hsur hc hkill hker r ?_
  have hF := EtPD2B.finite_coinvA (MvPolynomial (Fin 2) K) FK (((G ⊗ G) ⊗ Gb) ⊗ Gb)
    (((hG.tens hG).tens hGb).tens hGb).isLisse
  have : Finite (Representation.Coinvariants (EssSurj.fibRep (MvPolynomial (Fin 2) K) FK
      (((G ⊗ G) ⊗ Gb) ⊗ Gb) (((hG.tens hG).tens hGb).tens hGb).isLisse)) :=
    Module.finite_of_finite Λ
  refine le_trans (card_coinvConj_le_moment _ FK hG hGb eb b (redGL Λ r) hσ) (le_trans ?_ hcard)
  exact Nat.card_le_card_of_surjective _
    (EtPD2B.cA2_surjective K Λ p l hl m hΛ FK _ (((hG.tens hG).tens hGb).tens hGb).isLisse)

end RamanujanPetersson.MomentB

end

end


