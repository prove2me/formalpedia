-- Prove2me | Definitions.hex_34.hex_72.Def_RPLib_FX_MoA_004
-- name    : RPLib_FX_MoA_004
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:17:34.547226+00:00
-- url     : https://prove2.me/theorems/3472c6ba-acd0-558d-b283-ac53effa8258
-- title:
--   Katz's fourth-moment reduction, library file 004
-- statement:
--   File 004 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_C3_A1V`: S4-EtPBC-C3, part 7: `R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`
--   * `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
--   * `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_ff.hex_a3.Def_RPLib_FX_Lisse2D_022

/-!
# Katz's fourth-moment reduction, library file 004

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_C3_A1V`: S4-EtPBC-C3, part 7: `R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`
* `S4.Def_RP_EtPBC_C3_AnInd`: S4-EtPBC-C3, part 11: `R^q (A^(n+1)_K ⟶ Spec K)_! Λ`
* `S4.Def_RP_FourierA_P8Ab1`: S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_C3_A1V =====
section

/-!
# S4-EtPBC-C3, part 7: `R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`

`S` noetherian, locally of finite type over `K` (algebraically closed), `A^1_S ⊆ P^1_S` the compactification
`A1.cptOver K gS`. The stalk at a closed point `x` is `H^q_c` of the fibre (`rshriek_stalk_A1`), which is
`H^q_c(A^1_K, Λ)` (`fibA1Iso`, `hcTr`), zero for `q ≠ 2` (`A1.hc_unit_eq_zero`). This unit is the single owner of
this vanishing.

* **`A1.isZero_rshriek_unit`**: `R^q pr_! Λ = 0` for `q ≠ 2`;
* **`A1.isZero_rshriek_tw`**: `R^q pr_! Λ(n) = 0` for `q ≠ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtLin

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **`R^q pr_! Λ = 0` for `pr : A^1_S ⟶ S` and `q ≠ 2`.** -/
theorem A1.isZero_rshriek_unit (q : ℕ) (hq : q ≠ 2) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj (unitSh Λ (pullback (A1.toSpecK K) gS))) := by
  refine isZero_of_closed gS _ fun x hx => ?_
  show IsZero (stalk Λ _ x)
  have := isIso_geomPtAt gS x hx
  obtain ⟨e⟩ := rshriek_stalk_A1 K Λ p l hl m hΛ gS (geomPtAt x) (unitSh Λ (pullback (A1.toSpecK K) gS)) q
  have hz : ∀ z : (fibCpt (A1.cptOver K gS) (geomPtAt x)).Hc Λ Set.univ
      ((pull (fibA1Iso K gS (geomPtAt x)).eX.hom Λ).obj (unitSh Λ (A1 K))) q, z = 0 := fun z => by
    rw [← (hcTr (fibA1Iso K gS (geomPtAt x)) Λ (unitSh Λ (A1 K)) q).apply_symm_apply z,
      A1.hc_unit_eq_zero K Λ l hl m hΛ q hq ((hcTr (fibA1Iso K gS (geomPtAt x)) Λ (unitSh Λ (A1 K)) q).symm z),
      map_zero]
  have h0 : ∀ y : (fibCpt (A1.cptOver K gS) (geomPtAt x)).Hc Λ Set.univ
      ((pull (cptιX (A1.cptOver K gS) (geomPtAt x)) Λ).obj (unitSh Λ (pullback (A1.toSpecK K) gS))) q, y = 0 :=
    H_zero_of_iso (((fibCpt (A1.cptOver K gS) (geomPtAt x)).ext Λ).mapIso ((cutFunctor Λ Set.univ).mapIso
      ((pullUnit Λ (fibA1Iso K gS (geomPtAt x)).eX.hom).symm ≪≫
        pullUnit Λ (cptιX (A1.cptOver K gS) (geomPtAt x))))) hz
  exact ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => e.injective ((h0 _).trans (h0 _).symm)⟩

end RamanujanPetersson.EtPBC.C3

end

end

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

include p l hl m hΛ in
/-- **`R^q (A^(n+1)_K ⟶ Spec K)_! Λ = 0` for `q ≠ 2n + 2`.** -/
theorem An.isZero_rshriek (n : ℕ) : ∀ q : ℕ, q ≠ 2 * n + 2 →
    IsZero (((An.cpt K (n + 1)).Rshriek Λ q).obj (unitSh Λ (An K (n + 1)))) := by
  induction n with
  | zero =>
    intro q hq
    exact (An.isZero_rshriek_proj K Λ p l hl m hΛ 0 q (by simpa using hq)).of_iso (an1RIso K Λ q _)
  | succ n ih =>
    intro q hq
    have hF : ∀ q' : ℕ, q' ≠ 2 → IsZero (((An.projCpt K (n + 1)).Rshriek Λ q').obj
        (unitSh Λ (An K (n + 1 + 1)))) := fun q' hq' => An.isZero_rshriek_proj K Λ p l hl m hΛ (n + 1) q' hq'
    rcases Nat.lt_or_ge q 2 with h | h
    · exact isZero_rshriek_an_lt K Λ p l hl m hΛ (n + 1) _ 2 hF q h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact (ih k (by omega)).of_iso (anRelIso K Λ p l hl m hΛ (n + 1) _ 2 hF k ≪≫
        ((An.cpt K (n + 1)).Rshriek Λ k).mapIso (An.rProj K Λ p l hl m hΛ (n + 1)))

end RamanujanPetersson.EtPBC.C3

end

end

-- ===== S4.Def_RP_FourierA_P8Ab1 =====
section

/-!
# S4-FourierA, part 7a: **P8 absolute on `A^1`** and the one-row Leray tools for `A^2`

`A^1 = An K 1`, `A^2 = An K 2 = A^1 ×_K A^1` (S4-EtCompact `An`), coordinates `T1` (base) and `T2` (fibre of
`An.proj K 1`), constants `c_j ∈ Γ(Spec K, ⊤)`.
* `h_eq_zero_of_isZero`, `subsingleton_hc_of_isZero`: cohomology of a zero sheaf vanishes;
* `isZero_rshriek_lpsiLin_unit`: `R^q pr_! L_psi(g + t·h) = 0` for every `q` when `h` is a unit;
* `hc_an_lt`: low degrees of the one-row Leray for `A^(n+1) ⟶ A^n`;
* `kerA1 c = L_psi(c·T)` on `A^1`, **`subsingleton_hc_an1`**: `H^k_c(A^1, L_psi(c·T)) = 0` for `c ≠ 0`;
* `kerA2 c1 c2 = L_psi(c1·T1 + c2·T2)` on `A^2` (used in part 7b).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC.C3

section Zero

end Zero

section Unit

end Unit

section An

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

include p l hl m hΛ in
/-- Low degrees of the one-row Leray for `A^(n+1) ⟶ A^n`: `H^k_c(A^(n+1), F) = 0` for `k < i`. -/
theorem hc_an_lt (n : ℕ) (F : EtSh Λ (An K (n + 1))) (i : ℕ)
    (hF : ∀ q : ℕ, q ≠ i → IsZero (((An.projCpt K n).Rshriek Λ q).obj F)) (k : ℕ) (hk : k < i)
    (x : (An.cpt K (n + 1)).Hc Λ Set.univ F k) : x = 0 :=
  haveI := (anZ_noeth_loft K n).2
  hc_eq_zero_of_lt (A1.cpt K) (An.cpt K n) ((An.cpt K n).i ≫ (An.cpt K n).fbar)
    (fun x hx _ => good_an K Λ p l hl m hΛ n x hx) F i hF k hk x

end An

end RamanujanPetersson.FourierA

end

end


