-- Prove2me | Definitions.hex_42.hex_61.Def_RPLib_FX_MoB_010
-- name    : RPLib_FX_MoB_010
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:52:03.929702+00:00
-- url     : https://prove2.me/theorems/426164eb-3fec-5bea-a798-61e8fff6d130
-- title:
--   Katz's fourth-moment reduction, library file 010
-- statement:
--   File 010 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Top5`: S4-MomentB, top-corner Leray, part 5: `H^4_c(A^2, F) ≃+ H^2_c(A^1, R^2 pr_! F)`
--   * `S4.Def_RP_MomentB_Ew2`: S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`
--   * `S4.Def_RP_MomentB_Exc`: S4-MomentB, part 3: excision on `Z = Z₁ ∪ Z₂ (∪ Z₀)` on S4-EtCompact's sequence
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_74.hex_e0.Def_RPLib_FX_FourC_003

/-!
# Katz's fourth-moment bound, library file 010

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Top5`: S4-MomentB, top-corner Leray, part 5: `H^4_c(A^2, F) ≃+ H^2_c(A^1, R^2 pr_! F)`
* `S4.Def_RP_MomentB_Ew2`: S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`
* `S4.Def_RP_MomentB_Exc`: S4-MomentB, part 3: excision on `Z = Z₁ ∪ Z₂ (∪ Z₀)` on S4-EtCompact's sequence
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

omit [IsNoetherianRing Λ] [Finite Λ] in
include l hl m hΛ in
/-- `H^k(P, M) = 0` for `k > 2` and every sheaf `M` on a closed subscheme `P` of `P¹`. -/
theorem H_gt_two_of_P1 {P : Scheme.{0}} (ι : P ⟶ P1 K) [IsClosedImmersion ι] (M : EtSh Λ P) (k : ℕ)
    (hk : 2 < k) (e : H Λ M k) : e = 0 := by
  have hΛ' : ((l ^ m : ℕ) : Λ) = 0 := by simpa using hΛ 1
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  apply (closedH Λ ι M (n + 3)).symm.injective
  rw [map_zero]
  exact CurveHn.P1.H_add_three_eq_zero_all K l hl m hΛ' _ n _

/-- The ambient of `A^1 = A^1 ×_K A^0` is a closed subscheme of `P¹`. -/
def an1P : (An.cpt K 1).P ⟶ P1 K :=
  pullback.fst (A1.cpt K).fbar (𝟙 (Spec (CommRingCat.of K)))

instance isClosedImmersion_an1P : IsClosedImmersion (an1P K) :=
  haveI : IsIso (an1P K) :=
    (inferInstance : IsIso (pullback.fst (A1.cpt K).fbar (𝟙 (Spec (CommRingCat.of K)))))
  IsClosedImmersion.instOfIsIsoScheme (an1P K)

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Ew2 =====
section

/-!
# S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`

`K` algebraically closed, `K₂` a sheaf on `A¹ = An K 1` with free stalks at closed points, `R` a sheaf on
`Spec K` with finite stalk `M`. `M ↦ H²_c(A¹, M_{A¹} ⊗ K₂)` is right exact and `Λ`-linear (S4-EtH2-C's
`CohFun.toHcFun`, `H³_c(A¹, -) = 0` from `Top5.H_gt_two_of_P1`), so `Ew.card_le_ew` bounds it by
`M ⊗ H²_c(A¹, Λ ⊗ K₂)`; `R` is the constant sheaf on its stalk (`ffSpec`).

* `an1_h3`, `cT`, `hc2T`; `specConstIso`;
* **`card_hc2_pullTens_le`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TensorProduct

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtH2C
  RamanujanPetersson.EtPBC

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

omit [IsNoetherianRing Λ] [Finite Λ] in
include hl hΛ in
theorem an1_h3 : ∀ (F : EtSh Λ (An K 1)) (e : (An.cpt K 1).Hc Λ Set.univ F 3), e = 0 :=
  fun F e => H_gt_two_of_P1 K Λ l hl m hΛ (an1P K) _ 3 (by norm_num) e

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Exc =====
section

/-!
# S4-MomentB, part 3: excision on `Z = Z₁ ∪ Z₂ (∪ Z₀)` on S4-EtCompact's sequence

Katz's K14 excision step (pp.33-34), re-proved (REMEDY v5) on S4-EtCompact's excision long exact
sequence `extOE / resCE / bdE` for `H^n_E(S) = H^n(E(cut S F))` (in particular `H^n_c = c.Hc`).
S4-EtCompact has no disjoint-union splitting (the old interface's P2(b)), so the step is proved in
the form the upper bound `M4 ≤ 2 (3)` uses: **sub-multiplicativity of the orders**.

* `card_le_of_exact`, `card_le_of_injective'`: orders along exact sequences of abelian groups.
* `heCongr`: `H^n_E` along an equality of sets.
* `exc_two`: for closed `Z₁, Z₂` with `H^n_E(Z₁ ∩ Z₂) = 0` and `H^(n+1)_E(Zᵢ)` finite,
  `H^(n+1)_E(Z₁ ∪ Z₂)` is finite of order `≤ |H^(n+1)_E(Z₁)| · |H^(n+1)_E(Z₂)|`.
* `exc_three`: the same for `Z₀ ∪ (Z₁ ∪ Z₂)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtSheaves

theorem card_le_of_exact {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hfg : Function.Exact f g) [Finite A] [Finite C] :
    Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  have hk : (g.ker : Set B) = Set.range f := by
    ext x; exact hfg x
  have e1 : (B ⧸ g.ker) ≃+ g.range := QuotientAddGroup.quotientKerEquivRange g
  have hfin1 : Finite g.ker := by
    have : Finite (Set.range f) := Set.finite_range f
    exact Finite.Set.subset (Set.range f) (by intro x hx; rw [← hk]; exact hx)
  have hfin2 : Finite (B ⧸ g.ker) := Finite.of_equiv _ e1.toEquiv.symm
  have eB := AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := g.ker)
  refine ⟨Finite.of_equiv _ eB.symm, ?_⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup g.ker, mul_comm]
  gcongr
  · have : Nat.card g.ker = Nat.card (Set.range f) := by
      rw [← hk]; rfl
    rw [this]
    exact Nat.card_le_card_of_surjective (Set.rangeFactorization f)
      Set.rangeFactorization_surjective
  · rw [Nat.card_congr e1.toEquiv]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective

universe u

end RamanujanPetersson.MomentB

end

end


