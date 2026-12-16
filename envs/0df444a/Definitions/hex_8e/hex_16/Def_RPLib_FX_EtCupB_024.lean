-- Prove2me | Definitions.hex_8e.hex_16.Def_RPLib_FX_EtCupB_024
-- name    : RPLib_FX_EtCupB_024
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T11:11:31.925487+00:00
-- url     : https://prove2.me/theorems/8e165235-f4b9-5d0d-a25d-6ebbcd26e875
-- title:
--   Duality for the cup pairing on the affine line, library file 024
-- statement:
--   File 024 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
--   * `S4.Def_RP_EtH2C_IsoB`: S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_5a.hex_ab.Def_RPLib_FX_EtCupB_020
import Definitions.hex_4f.hex_d6.Def_RPLib_FX_EtCupB_022

/-!
# Duality for the cup pairing on the affine line, library file 024

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_IsoA`: S4-EtH2-C (S, part 5a): `H³_c(A¹) = 0`, `hc2Equiv`, the trace `trA1 : H²_c(A¹, Λ) ≃ₗ Λ`
* `S4.Def_RP_EtH2C_IsoB`: S4-EtH2-C (S, part 5b): the canonical surjection `c_G : H²_c(A¹, G) ↠ (G_η̄)_{π₁}`
-/

set_option autoImplicit false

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

/-- A trace `H²_c(A¹, Λ) ≃ₗ Λ` (`A1.nonempty_hc2EquivL`). -/
def trA1 {l m : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) :
    (hc2Fun k (h3_A1 k hl hΛ)).obj (ModuleCat.of Λ Λ) ≃ₗ[Λ] Λ :=
  (hc2Equiv k (h3_A1 k hl hΛ) (ModuleCat.of Λ Λ)).trans (EtPBC.C3.A1.nonempty_hc2EquivL k hm hl hΛ).some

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

variable [Finite Λ]

/-- **The canonical map `c_G : H²_c(A¹, G) → N_G = (G_η̄)_{π₁}`**. -/
def cG (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) {l m : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0) (hm : 0 < m)
    (hΛ : ((l ^ m : ℕ) : Λ) = 0) : (A1.cpt k).Hc Λ Set.univ G 2 →ₗ[Λ] coinvG k FK G hG :=
  haveI := finite_coinvG k FK G hG
  (HcFun.iotaEquiv (hc2Fun k (h3_A1 k hl hΛ)) (trA1 k hl hm hΛ) (coinvG k FK G hG)).symm.toLinearMap ∘ₗ
    ((hc2Equiv k (h3_A1 k hl hΛ) (coinvG k FK G hG)).symm.toLinearMap ∘ₗ hcMapUL (A1.cpt k) (qG k FK G hG) 2)

theorem cG_surjective (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G) {l m : ℕ} [Fact l.Prime] (hl : (l : k) ≠ 0)
    (hm : 0 < m) (hΛ : ((l ^ m : ℕ) : Λ) = 0) : Function.Surjective (cG k FK G hG hl hm hΛ) := by
  have h1 : Function.Surjective (hcMapUL (A1.cpt k) (qG k FK G hG) 2) := fun y => by
    obtain ⟨x, hx⟩ := hcMapU_qG_surjective k FK G hG hl hΛ y
    exact ⟨x, by rw [hcMapUL_apply]; exact hx⟩
  have := finite_coinvG k FK G hG
  exact (HcFun.iotaEquiv (hc2Fun k (h3_A1 k hl hΛ)) (trA1 k hl hm hΛ) (coinvG k FK G hG)).symm.surjective.comp
    ((hc2Equiv k (h3_A1 k hl hΛ) (coinvG k FK G hG)).symm.surjective.comp h1)

end Geo

end RamanujanPetersson.EtH2C

end

end


