-- Prove2me | Definitions.hex_ee.hex_51.Def_RPLib_FX_MoB_028
-- name    : RPLib_FX_MoB_028
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T16:30:25.496019+00:00
-- url     : https://prove2.me/theorems/ee518dc8-b955-5a52-b835-0fafb5a5ab45
-- title:
--   Katz's fourth-moment reduction, library file 028
-- statement:
--   File 028 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Exc`: S4-MomentB, part 3: excision on `Z = Z₁ ∪ Z₂ (∪ Z₀)` on S4-EtCompact's sequence
--   * `S4.Def_RP_MomentB_Upb`: S4-MomentB, part 6b: the upper bound on the order of `H^m_c(A^2, E)` from the hypothesis
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_42.hex_61.Def_RPLib_FX_MoB_010
import Definitions.hex_78.hex_0f.Def_RPLib_FX_MoB_018
import Definitions.hex_1a.hex_a4.Def_RPLib_FX_MoB_019

/-!
# Katz's fourth-moment bound, library file 028

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Exc`: S4-MomentB, part 3: excision on `Z = Z₁ ∪ Z₂ (∪ Z₀)` on S4-EtCompact's sequence
* `S4.Def_RP_MomentB_Upb`: S4-MomentB, part 6b: the upper bound on the order of `H^m_c(A^2, E)` from the hypothesis
-/

set_option autoImplicit false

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

universe u

variable {Λ : Type u} [CommRing Λ] {X Y : Scheme.{u}} (E : EtSh Λ X ⥤ EtSh Λ Y) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (F : EtSh Λ X)

/-- **K14 excision step (orders).** -/
theorem exc_two {Z₁ Z₂ : Set X} (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂) (n : ℕ)
    (h0 : Subsingleton (HE E F (Z₁ ∩ Z₂) n)) [Finite (HE E F Z₁ (n + 1))]
    [Finite (HE E F Z₂ (n + 1))] :
    Finite (HE E F (Z₁ ∪ Z₂) (n + 1)) ∧
      Nat.card (HE E F (Z₁ ∪ Z₂) (n + 1)) ≤
        Nat.card (HE E F Z₁ (n + 1)) * Nat.card (HE E F Z₂ (n + 1)) := by
  set O := complO h₁ with hO
  have sU : (Z₁ ∪ Z₂) ∩ (O : Set X) = Z₂ ∩ (O : Set X) := by
    ext x; simp only [hO, Set.mem_inter_iff, Set.mem_union, TopologicalSpace.Opens.coe_mk,
      Set.mem_compl_iff]; tauto
  have sZ : (Z₁ ∪ Z₂) \ (O : Set X) = Z₁ := by
    ext x; simp only [hO, Set.mem_sdiff, Set.mem_union, TopologicalSpace.Opens.coe_mk,
      Set.mem_compl_iff, not_not]; tauto
  have sW : Z₂ \ (O : Set X) = Z₁ ∩ Z₂ := by
    ext x; simp only [hO, Set.mem_sdiff, Set.mem_inter_iff, TopologicalSpace.Opens.coe_mk,
      Set.mem_compl_iff, not_not]; tauto
  -- `H^(n+1)(Z₂ ∩ O) ↪ H^(n+1)(Z₂)`
  have hinj : Function.Injective (extOE E F h₂.isLocallyClosed O (n + 1)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (bdE_extOE_exact E F h₂.isLocallyClosed O n x).1 hx
    have : Subsingleton (HE E F (Z₂ \ (O : Set X)) n) :=
      (heCongr E F sW n).toEquiv.subsingleton_congr.mpr h0
    rw [Subsingleton.elim y 0, map_zero]
  obtain ⟨fU, cU⟩ := card_le_of_injective' _ hinj
  have fU' : Finite (HE E F ((Z₁ ∪ Z₂) ∩ (O : Set X)) (n + 1)) :=
    Finite.of_equiv _ (heCongr E F sU (n + 1)).toEquiv.symm
  have fZ' : Finite (HE E F ((Z₁ ∪ Z₂) \ (O : Set X)) (n + 1)) :=
    Finite.of_equiv _ (heCongr E F sZ (n + 1)).toEquiv.symm
  obtain ⟨fS, cS⟩ := card_le_of_exact _ _
    (extOE_resCE_exact E F (h₁.union h₂).isLocallyClosed O (n + 1))
  refine ⟨fS, cS.trans ?_⟩
  rw [Nat.card_congr (heCongr E F sU (n + 1)).toEquiv,
    Nat.card_congr (heCongr E F sZ (n + 1)).toEquiv, mul_comm]
  exact Nat.mul_le_mul_left _ cU

/-- **K14 excision on `Z = Z₀ ∪ (Z₁ ∪ Z₂)` (orders).** -/
theorem exc_three {Z₀ Z₁ Z₂ : Set X} (h₀ : IsClosed Z₀) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂)
    (n : ℕ) (a : Subsingleton (HE E F (Z₀ ∩ (Z₁ ∪ Z₂)) n))
    (b : Subsingleton (HE E F (Z₁ ∩ Z₂) n)) [Finite (HE E F Z₀ (n + 1))]
    [Finite (HE E F Z₁ (n + 1))] [Finite (HE E F Z₂ (n + 1))] :
    Finite (HE E F (Z₀ ∪ (Z₁ ∪ Z₂)) (n + 1)) ∧
      Nat.card (HE E F (Z₀ ∪ (Z₁ ∪ Z₂)) (n + 1)) ≤
        Nat.card (HE E F Z₀ (n + 1)) *
          (Nat.card (HE E F Z₁ (n + 1)) * Nat.card (HE E F Z₂ (n + 1))) := by
  obtain ⟨f12, c12⟩ := exc_two E F h₁ h₂ n b
  obtain ⟨f, c⟩ := exc_two E F h₀ (h₁.union h₂) n a
  exact ⟨f, c.trans (Nat.mul_le_mul_left _ c12)⟩

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Upb =====
section

/-!
# S4-MomentB, part 6b: the upper bound on the order of `H^m_c(A^2, E)` from the hypothesis

With S4-MomentA's reduction (the hypothesis `MomentAReduction`) to `H^(n+1)_c(A^4, cut Z W)` and
`Z = Z₁ ∪ Z₂` (`Z₀ ∪ (Z₁ ∪ Z₂)` in characteristic 2) closed, the excision order bounds of
`Def_RP_MomentB_Exc` give

  `|H^m_c(A^2, E)| ≤ |H^(n+1)_c(Z₁, W)| · |H^(n+1)_c(Z₂, W)|`   (`upper_two`)

and the three-piece form (`upper_three`). With `H^4_c(Zᵢ, W) ≅ Λ(-2)` this is the length bound
`length H^4_c(A^2, E_n) ≤ 2n (3n)` that, with the lattice bound, gives `M4 ≤ 2 (3)`.

* `hcCut`: `H^n_c(X, cut S F) ≃+ H^n_c(S, F)`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtSheaves

section Cut

end Cut

variable {K : Type} [Field K] {Λ : Type} [CommRing Λ]

/-- **Upper bound, two pieces.** -/
theorem upper_two {E : EtSh Λ (An K 2)} {Z₁ Z₂ : Set (An K 4)} {W : EtSh Λ (An K 4)} {m n : ℕ}
    (hA : MomentAReduction K Λ E (Z₁ ∪ Z₂) W m (n + 1))
    (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂)
    (h0 : Subsingleton ((An.cpt K 4).Hc Λ (Z₁ ∩ Z₂) W n))
    [Finite ((An.cpt K 4).Hc Λ Z₁ W (n + 1))] [Finite ((An.cpt K 4).Hc Λ Z₂ W (n + 1))] :
    Finite ((An.cpt K 2).Hc Λ Set.univ E m) ∧
      Nat.card ((An.cpt K 2).Hc Λ Set.univ E m) ≤
        Nat.card ((An.cpt K 4).Hc Λ Z₁ W (n + 1)) *
          Nat.card ((An.cpt K 4).Hc Λ Z₂ W (n + 1)) := by
  obtain ⟨e⟩ := hA
  have e2 := e.toAddEquiv.trans (hcCut (An.cpt K 4) (Z₁ ∪ Z₂) W (n + 1))
  obtain ⟨hf, hc⟩ := exc_two ((An.cpt K 4).ext Λ) W h₁ h₂ n h0
  exact ⟨Finite.of_equiv _ e2.toEquiv.symm, (Nat.card_congr e2.toEquiv).trans_le hc⟩

/-- **Upper bound, three pieces** (characteristic 2). -/
theorem upper_three {E : EtSh Λ (An K 2)} {Z₀ Z₁ Z₂ : Set (An K 4)} {W : EtSh Λ (An K 4)}
    {m n : ℕ}
    (hA : MomentAReduction K Λ E (Z₀ ∪ (Z₁ ∪ Z₂)) W m (n + 1))
    (h₀ : IsClosed Z₀) (h₁ : IsClosed Z₁) (h₂ : IsClosed Z₂)
    (a : Subsingleton ((An.cpt K 4).Hc Λ (Z₀ ∩ (Z₁ ∪ Z₂)) W n))
    (b : Subsingleton ((An.cpt K 4).Hc Λ (Z₁ ∩ Z₂) W n))
    [Finite ((An.cpt K 4).Hc Λ Z₀ W (n + 1))]
    [Finite ((An.cpt K 4).Hc Λ Z₁ W (n + 1))] [Finite ((An.cpt K 4).Hc Λ Z₂ W (n + 1))] :
    Finite ((An.cpt K 2).Hc Λ Set.univ E m) ∧
      Nat.card ((An.cpt K 2).Hc Λ Set.univ E m) ≤
        Nat.card ((An.cpt K 4).Hc Λ Z₀ W (n + 1)) *
          (Nat.card ((An.cpt K 4).Hc Λ Z₁ W (n + 1)) *
            Nat.card ((An.cpt K 4).Hc Λ Z₂ W (n + 1))) := by
  obtain ⟨e⟩ := hA
  have e2 := e.toAddEquiv.trans (hcCut (An.cpt K 4) (Z₀ ∪ (Z₁ ∪ Z₂)) W (n + 1))
  obtain ⟨hf, hc⟩ := exc_three ((An.cpt K 4).ext Λ) W h₀ h₁ h₂ n a b
  exact ⟨Finite.of_equiv _ e2.toEquiv.symm, (Nat.card_congr e2.toEquiv).trans_le hc⟩

end RamanujanPetersson.MomentB

end

end


