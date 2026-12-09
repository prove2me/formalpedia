-- Prove2me | Definitions.hex_dd.hex_b9.Def_RPLib_FX_EtPD2B_008
-- name    : RPLib_FX_EtPD2B_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:58:12.327969+00:00
-- url     : https://prove2.me/theorems/ddb951d5-dfff-5607-860b-ec337b7f112b
-- title:
--   H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 008
-- statement:
--   File 008 of the library for the natural surjection from $H^4_c$ of the affine plane onto the coinvariants of the generic stalk: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
--   * `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
--
--   **Formalization note.** One file of a library formalizing a natural surjection $c_G\colon H^4_c(\mathbb{A}^2_K, G) \twoheadrightarrow (G_{\bar\eta})_{\pi_1}$ for lisse étale sheaves $G$ of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; `IsLisse`) on $\operatorname{Spec} K[x, y]$, $K$ algebraically closed, $\Lambda$ finite with $\ell^m \Lambda = 0$ and $\ell$ invertible in $K$: compact supports through $\mathbb{A}^2_K \subset (\mathbb{P}^1_K)^2$ ($H^n_c = \operatorname{Ext}^n(\Lambda_{(\mathbb{P}^1)^2}, j_! G)$), the vanishing of $H^5_c(\mathbb{A}^2_K, -)$ through the Leray sequence of the projection to $\mathbb{A}^1_K$, the canonical quotient of $G$ onto the constant sheaf on the coinvariants of the generic stalk, and the trace $H^4_c(\mathbb{A}^2_K, M) \cong M$. It builds on the published libraries `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1*`, `RPLib_FX_EtLerayHcL_*`, `RPLib_FX_EtArithA_*` and `RPLib_FX_EtPD2A_*`. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   M. Artin, A. Grothendieck, J.-L. Verdier, SGA 4, Exposé IX (constructible sheaves), Exposé X (cohomological dimension), Exposé XVII (cohomology with proper supports) and Exposé XVIII (the trace map), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Rapport]; N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Chapter 2

import Mathlib
import Definitions.hex_24.hex_eb.Def_RPLib_FX_EtPD2B_006
import Definitions.hex_f1.hex_e9.Def_RPLib_FX_EtPD2B_007

/-!
# H^4_c of the affine plane onto the coinvariants of the generic stalk, library file 008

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
* `S4.Def_RP_EtPD2_B_Fun`: S4-EtPD2-B, part 4a: `H⁴_c(A², -)` on constant sheaves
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

/-- **`R^(2n+2) (A^(n+1)_K ⟶ Spec K)_! Λ ≅ Λ`.** -/
def An.rTrK : (n : ℕ) →
    ((An.cpt K (n + 1)).Rshriek Λ (2 * n + 2)).obj (unitSh Λ (An K (n + 1))) ≅ unitSh Λ (Spec (CommRingCat.of K))
  | 0 => an1RIso K Λ 2 _ ≪≫ An.rProj K Λ p l hl m hΛ 0
  | n + 1 => anRelIso K Λ p l hl m hΛ (n + 1) _ 2
      (fun q' hq' => An.isZero_rshriek_proj K Λ p l hl m hΛ (n + 1) q' hq') (2 * n + 2) ≪≫
      ((An.cpt K (n + 1)).Rshriek Λ (2 * n + 2)).mapIso (An.rProj K Λ p l hl m hΛ (n + 1)) ≪≫ An.rTrK n

end RamanujanPetersson.EtPBC.C3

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


