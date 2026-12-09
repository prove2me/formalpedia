-- Prove2me | Definitions.hex_68.hex_a9.Def_RPLib_FX_EtPD2B_010
-- name    : RPLib_FX_EtPD2B_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:06:03.824889+00:00
-- url     : https://prove2.me/theorems/68a9d596-174a-58b2-8c8c-12423ecbf5ea
-- title:
--   H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 010
-- statement:
--   File 010 of the library for the natural surjection from $H^4_c$ of the affine plane onto the coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPD2_B_Nat`: S4-EtPD2-B, part 5d (P13-D2-SURJ): **`c_G` is natural in `G`** (`cA2_natural`)
--   * `S4.Def_RP_EtPD2_B_SurjP`: S4-EtPD2-B, part 5b (P13-D2-SURJ): **`c_G : H⁴_c(A², G) ↠ (G_η̄)_{π₁}` is onto** (`cA2_surjective`)
--
--   **Formalization note.** One file of a library formalizing a natural surjection $c_G\colon H^4_c(\mathbb{A}^2_K, G) \twoheadrightarrow (G_{\bar\eta})_{\pi_1}$ for lisse étale sheaves $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on $\operatorname{Spec} K[x, y]$, $K$ algebraically closed, $\Lambda$ finite with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$: compact supports through $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1)^2}, j_! G)$), the vanishing of $H^5_c(\mathbb{A}^2_K, -)$ through the Leray sequence of the projection to $\mathbb{A}^1_K$, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^4_c(\mathbb{A}^2_K, M) \cong M$. It builds on the published libraries `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1*`, `RPLib_FX_EtLerayHcL_*`, `RPLib_FX_EtArithA_*` and `RPLib_FX_EtPD2A_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension), Exposé XVII (cohomology with proper supports) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_01.hex_a6.Def_RPLib_FX_EtPD2B_009

/-!
# H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 010

Declarations of the formalization of the natural surjection c_G : H^4_c(A^2_K, G) ->> (G_η̄)_{π₁} for lisse
étale sheaves G of Λ-modules on Spec K[x, y], K algebraically closed, Λ finite with l^m Λ = 0 and l
invertible in K: the isomorphism A^2 = A^1 ×_K (A^1 ×_K K) ≅ Spec K[x, y], the vanishing of H^5_c(A^2, -)
through the Leray sequence of the projection to A^1, the canonical quotient of G onto the constant sheaf
on the coinvariants, and the trace H^4_c(A^2, M) ≅ M, re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support, proper base change and
trace libraries RPLib_FX_EtPBC*, RPLib_FX_EtP1*, RPLib_FX_EtPBCC1..C4, RPLib_FX_EtLerayHcL_*,
RPLib_FX_EtArithA_* and RPLib_FX_EtPD2A_*. Each module contributes the declarations assigned to this
file, copied verbatim with the module's own `namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPD2_B_Nat`: S4-EtPD2-B, part 5d (P13-D2-SURJ): **`c_G` is natural in `G`** (`cA2_natural`)
* `S4.Def_RP_EtPD2_B_SurjP`: S4-EtPD2-B, part 5b (P13-D2-SURJ): **`c_G : H⁴_c(A², G) ↠ (G_η̄)_{π₁}` is onto** (`cA2_surjective`)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPD2_B_Nat =====
section

/-!
# S4-EtPD2-B, part 5d (P13-D2-SURJ): **`c_G` is natural in `G`** (`cA2_natural`)

For `φ : G ⟶ G'` between lisse sheaves on `Spec K[x, y]`: `c_{G'} ∘ H⁴_c(a2Iso^* φ) = φ_* ∘ c_G`, from `qA2_natural`,
functoriality of `H⁴_c` (`hcMapU_comp`), `cA2_spec`, `hc4Equiv_map` and `HcFun.iota_natural`.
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

/-- **`c_G` is natural in `G`**: `c_{G'}(H⁴_c(a2Iso^* φ) x) = φ_*(c_G x)`. -/
theorem cA2_natural {G G' : EtSh Λ (Spec (CommRingCat.of (MvPolynomial (Fin 2) K)))} (hG : IsLisse Λ G)
    (hG' : IsLisse Λ G') (φ : G ⟶ G') (x : (An.cpt K 2).Hc Λ Set.univ ((pull (a2Iso K).hom Λ).obj G) 4) :
    cA2 K Λ p l hl m hΛ FK G' hG' (hcMapU Λ (An.cpt K 2) ((pull (a2Iso K).hom Λ).map φ) 4 x) =
      (coinvMapA (MvPolynomial (Fin 2) K) FK hG hG' φ).hom (cA2 K Λ p l hl m hΛ FK G hG x) := by
  have := finite_coinvA (MvPolynomial (Fin 2) K) FK G hG
  have := finite_coinvA (MvPolynomial (Fin 2) K) FK G' hG'
  have e2 : hcMapU Λ (An.cpt K 2) (qA2 K Λ FK G' hG') 4
      (hcMapU Λ (An.cpt K 2) ((pull (a2Iso K).hom Λ).map φ) 4 x) =
      hcMapU Λ (An.cpt K 2) ((cS2 K Λ).map (coinvMapA (MvPolynomial (Fin 2) K) FK hG hG' φ)) 4
        (hcMapU Λ (An.cpt K 2) (qA2 K Λ FK G hG) 4 x) := by
    rw [← hcMapU_comp, ← hcMapU_comp, qA2_natural]
  rw [cA2, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, hcMapUL_apply,
    e2, ← cA2_spec K Λ p l hl m hΛ FK G hG x, ← hc4Equiv_map, LinearEquiv.symm_apply_apply,
    HcFun.iotaEquiv_apply, HcFun.iota_natural, ← HcFun.iotaEquiv_apply, LinearEquiv.symm_apply_apply]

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


