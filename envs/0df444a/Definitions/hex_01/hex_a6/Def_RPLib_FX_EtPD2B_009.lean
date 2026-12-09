-- Prove2me | Definitions.hex_01.hex_a6.Def_RPLib_FX_EtPD2B_009
-- name    : RPLib_FX_EtPD2B_009
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:02:40.135891+00:00
-- url     : https://prove2.me/theorems/01a6f644-b9c5-5cd1-b4ed-5051dc2f82ca
-- title:
--   H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 009
-- statement:
--   File 009 of the library for the natural surjection from $H^4_c$ of the affine plane onto the coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
--   * `S4.Def_RP_EtPD2_B_Tr`: S4-EtPD2-B, part 4b: a trace `H⁴_c(A², Λ) ≃ₗ Λ` for `hc4Fun`
--   * `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
--   * `S4.Def_RP_EtPD2_B_NatE`: S4-EtPD2-B, part 5c (P13-D2-SURJ): `c_G` recovers `H⁴_c(A², qA2)` (`cA2_spec`)
--
--   **Formalization note.** One file of a library formalizing a natural surjection $c_G\colon H^4_c(\mathbb{A}^2_K, G) \twoheadrightarrow (G_{\bar\eta})_{\pi_1}$ for lisse étale sheaves $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on $\operatorname{Spec} K[x, y]$, $K$ algebraically closed, $\Lambda$ finite with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$: compact supports through $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1)^2}, j_! G)$), the vanishing of $H^5_c(\mathbb{A}^2_K, -)$ through the Leray sequence of the projection to $\mathbb{A}^1_K$, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^4_c(\mathbb{A}^2_K, M) \cong M$. It builds on the published libraries `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1*`, `RPLib_FX_EtLerayHcL_*`, `RPLib_FX_EtArithA_*` and `RPLib_FX_EtPD2A_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension), Exposé XVII (cohomology with proper supports) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_dd.hex_b9.Def_RPLib_FX_EtPD2B_008

/-!
# H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 009

Declarations of the formalization of the natural surjection c_G : H^4_c(A^2_K, G) ->> (G_η̄)_{π₁} for lisse
étale sheaves G of Λ-modules on Spec K[x, y], K algebraically closed, Λ finite with l^m Λ = 0 and l
invertible in K: the isomorphism A^2 = A^1 ×_K (A^1 ×_K K) ≅ Spec K[x, y], the vanishing of H^5_c(A^2, -)
through the Leray sequence of the projection to A^1, the canonical quotient of G onto the constant sheaf
on the coinvariants, and the trace H^4_c(A^2, M) ≅ M, re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support, proper base change and
trace libraries RPLib_FX_EtPBC*, RPLib_FX_EtP1*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtLerayHcL_*,
RPLib_FX_EtArithA_* and RPLib_FX_EtPD2A_*. Each module contributes the declarations assigned to this
file, copied verbatim with the module's own `namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
* `S4.Def_RP_EtPD2_B_Tr`: S4-EtPD2-B, part 4b: a trace `H⁴_c(A², Λ) ≃ₗ Λ` for `hc4Fun`
* `S4.Def_RP_EtPD2_B_Surj`: S4-EtPD2-B, part 5a (P13-D2-SURJ): the canonical map `c_G : H⁴_c(A², G) → (G_η̄)_{π₁}`
* `S4.Def_RP_EtPD2_B_NatE`: S4-EtPD2-B, part 5c (P13-D2-SURJ): `c_G` recovers `H⁴_c(A², qA2)` (`cA2_spec`)
-/

set_option autoImplicit false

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

/-- `hc4Equiv` carries `hc4Fun.map g` to `H⁴_c(A², g_{A²})`. -/
theorem hc4Equiv_map {M N : ModuleCat.{0} Λ} (g : M ⟶ N) (z : (hc4Fun K Λ p l hl m hΛ).obj M) :
    hc4Equiv K Λ p l hl m hΛ N ((hc4Fun K Λ p l hl m hΛ).map g z) =
      hcMapU Λ (An.cpt K 2) ((cS2 K Λ).map g) 4 (hc4Equiv K Λ p l hl m hΛ M z) :=
  hc4Fun_map K Λ p l hl m hΛ g z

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

-- ===== S4.Def_RP_EtPD2_B_NatE =====
section

/-!
# S4-EtPD2-B, part 5c (P13-D2-SURJ): `c_G` recovers `H⁴_c(A², qA2)` (`cA2_spec`)

`hc4Equiv (iotaEquiv (c_G x)) = H⁴_c(A², qA2) x`: the defining property of `cA2`, used for `cA2_natural`
(`Def_RP_EtPD2_B_Nat`).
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

/-- **The defining property of `c_G`**: `hc4Equiv (iotaEquiv (c_G x)) = H⁴_c(A², qA2) x`. -/
theorem cA2_spec (G : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))) (hG : IsLisse Λ G)
    [Module.Finite Λ (coinvA (MvPolynomial (Fin 2) K) FK G hG)]
    (x : (An.cpt K 2).Hc Λ Set.univ ((pull (a2Iso K).hom Λ).obj G) 4) :
    hc4Equiv K Λ p l hl m hΛ (coinvA (MvPolynomial (Fin 2) K) FK G hG)
      (HcFun.iotaEquiv (hc4Fun K Λ p l hl m hΛ) (trA2 K Λ p l hl m hΛ)
        (coinvA (MvPolynomial (Fin 2) K) FK G hG) (cA2 K Λ p l hl m hΛ FK G hG x)) =
      hcMapU Λ (An.cpt K 2) (qA2 K Λ FK G hG) 4 x := by
  rw [cA2, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hcMapUL_apply]

end RamanujanPetersson.EtPD2B

end

end


