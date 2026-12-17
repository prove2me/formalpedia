-- Prove2me | Definitions.hex_f9.hex_02.Def_RPLib_FX_MoB_027
-- name    : RPLib_FX_MoB_027
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:34:23.581295+00:00
-- url     : https://prove2.me/theorems/f902ef0f-d97a-54a2-994a-35d00f10ee69
-- title:
--   Katz's fourth-moment reduction, library file 027
-- statement:
--   File 027 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Top5`: S4-MomentB, top-corner Leray, part 5: `H^4_c(A^2, F) ≃+ H^2_c(A^1, R^2 pr_! F)`
--   * `S4.Def_RP_MomentB_Kb`: S4-MomentB, item 6b: `|H⁴_c(A², K₁ ⊠ K₂)| ≤ |H²_c(A¹, K₁) ⊗ H²_c(A¹, Λ ⊗ K₂)|`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_9e.hex_7d.Def_RPLib_FX_MoB_016
import Definitions.hex_58.hex_3c.Def_RPLib_FX_MoB_021

/-!
# Katz's fourth-moment bound, library file 027

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Top5`: S4-MomentB, top-corner Leray, part 5: `H^4_c(A^2, F) ≃+ H^2_c(A^1, R^2 pr_! F)`
* `S4.Def_RP_MomentB_Kb`: S4-MomentB, item 6b: `|H⁴_c(A², K₁ ⊠ K₂)| ≤ |H²_c(A¹, K₁) ⊗ H²_c(A¹, Λ ⊗ K₂)|`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentB_Top5 =====
section

/-!
# S4-MomentB, top-corner Leray, part 5: `H^4_c(A^2, F) ≃+ H^2_c(A^1, R^2 pr_! F)`

`K` algebraically closed, `Λ` finite Noetherian with `ℓ^m Λ = 0`, `ℓ ≠ char K`.
* `H_gt_two_of_P1`: `H^k(P, M) = 0` for `k > 2` when `P` is a closed subscheme of `P¹`;
* **`hc4Equiv`**: for every sheaf `F` on `A^2 = A^1 ×_K A^1`,
  `H^4_c(A^2, F) ≃+ H^2_c(A^1, R^2 pr_! F)` (`pr : A^2 ⟶ A^1`, computed by `An.projCpt K 1`),
  the top corner of the Leray spectral sequence (`R^(>2) pr_! = 0`, `H^(>2)(P¹, -) = 0`).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include hl hΛ in
/-- **Top-corner Leray on `A^2`**: `H^4_c(A^2, F) ≃+ H^2_c(A^1, R^2 pr_! F)` for every sheaf `F`. -/
def hc4Equiv (F : EtSh Λ (An K 2)) :
    (An.cpt K 2).Hc Λ Set.univ F 4 ≃+ (An.cpt K 1).Hc Λ Set.univ (((An.projCpt K 1).Rshriek Λ 2).obj F) 2 :=
  haveI := (anZ_noeth_loft K 1).2
  hcTopEquiv (A1.cpt K) (An.cpt K 1) ((An.cpt K 1).i ≫ (An.cpt K 1).fbar)
    (fun x hx _ => good_an K Λ p l hl m hΛ 1 x hx) F 2
    (fun q hq => by
      obtain ⟨n, rfl⟩ : ∃ n, q = n + 3 := ⟨q - 3, by omega⟩
      exact EtOrth.isZero_rshriek_A1_add_three K Λ p l hl m hΛ (An.toSpecK K 1) F n)
    2 (fun M k hk e => H_gt_two_of_P1 K Λ l hl m hΛ (an1P K) M k hk e)

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Kb =====
section

/-!
# S4-MomentB, item 6b: `|H⁴_c(A², K₁ ⊠ K₂)| ≤ |H²_c(A¹, K₁) ⊗ H²_c(A¹, Λ ⊗ K₂)|`

No freeness of `H²_c(A¹, K₁)` is needed (compare `Top6.hc4Kun`): top-corner Leray `Top5.hc4Equiv`, the
relative Künneth `C4.kunRelIso` (`K₂` with free closed stalks) and `Ew2.card_hc2_pullTens_le`.
`H²_c(A¹, K₁)` enters as the stalk of `R² f_! K₁` at the point of `Spec K`.

* **`card_hc4_boxT_le`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p hl hΛ in
/-- **`|H⁴_c(A², K₁ ⊠ K₂)| ≤ |(R² f_! K₁)_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`.** -/
theorem card_hc4_boxT_le (K1 : EtSh Λ (A1 K)) (K2 : EtSh Λ (An K 1)) (hK2 : C4.FreeClosedStalks Λ K2)
    [Module.Finite Λ (((geomPtAt (C1.specPt K)).stalkF Λ).obj (((A1.cpt K).Rshriek Λ 2).obj K1))]
    [Finite ((((geomPtAt (C1.specPt K)).stalkF Λ).obj (((A1.cpt K).Rshriek Λ 2).obj K1)) ⊗[Λ]
      (An.cpt K 1).Hc Λ Set.univ (unitSh Λ (An K 1) ⊗ K2) 2)] :
    Nat.card ((An.cpt K 2).Hc Λ Set.univ (C4.boxT Λ K1 K2) 4) ≤
      Nat.card ((((geomPtAt (C1.specPt K)).stalkF Λ).obj (((A1.cpt K).Rshriek Λ 2).obj K1)) ⊗[Λ]
        (An.cpt K 1).Hc Λ Set.univ (unitSh Λ (An K 1) ⊗ K2) 2) := by
  haveI : LocallyOfFiniteType (An.toSpecK K 1 ≫ 𝟙 (Spec (CommRingCat.of K))) := by
    rw [Category.comp_id]; infer_instance
  have e := (hc4Equiv K Λ p l hl m hΛ (C4.boxT Λ K1 K2)).trans
    (hcIso Λ (An.cpt K 1)
      (C4.kunRelIso Λ K p l hl m hΛ (𝟙 _) (A1.cpt K) (C2.isTower_A1 K) K1 K2 hK2 2) 2)
  rw [Nat.card_congr e.toEquiv]
  exact card_hc2_pullTens_le K Λ l hl m hΛ K2 hK2 _

end RamanujanPetersson.MomentB

end

end


