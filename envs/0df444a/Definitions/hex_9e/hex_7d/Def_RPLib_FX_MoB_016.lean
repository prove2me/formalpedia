-- Prove2me | Definitions.hex_9e.hex_7d.Def_RPLib_FX_MoB_016
-- name    : RPLib_FX_MoB_016
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T15:27:49.719817+00:00
-- url     : https://prove2.me/theorems/9e7d4def-874f-5b41-b0e4-56c7d30f28e2
-- title:
--   Katz's fourth-moment reduction, library file 016
-- statement:
--   File 016 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentB_Ew2`: S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`
--   * `S4.Def_RP_MomentB_Pb1`: S4-MomentB, item 6b: the coefficient sheaf `W` pulled back along a map `g : A² ⟶ A⁴`
--   * `S4.Def_RP_MomentB_Pb2`: S4-MomentB, item 6b: `sig_i^* W` is an exterior tensor product on `A² = A¹ ×_K A¹`
--   * `S4.Def_RP_MomentB_Tau`: S4-MomentB, item 6b (B6, characteristic 2): the plane `Z₀ = {(a,a,c,c)}`
--   * `S4.Def_RP_MomentB_Pc0`: S4-MomentB, item 6b (B6, characteristic 2): `sig0^* W` is an exterior tensor product
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_1d.hex_c9.Def_RPLib_FX_EtCupB_016
import Definitions.hex_23.hex_0e.Def_RPLib_FX_EtCupB_019
import Definitions.hex_7e.hex_be.Def_RPLib_FX_FourC_002
import Definitions.hex_7d.hex_11.Def_RPLib_FX_MoB_003
import Definitions.hex_0b.hex_6d.Def_RPLib_FX_MoB_005
import Definitions.hex_42.hex_61.Def_RPLib_FX_MoB_010
import Definitions.hex_f3.hex_eb.Def_RPLib_FX_MoB_011
import Definitions.hex_a1.hex_20.Def_RPLib_FX_MoB_012

/-!
# Katz's fourth-moment bound, library file 016

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentB_Ew2`: S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`
* `S4.Def_RP_MomentB_Pb1`: S4-MomentB, item 6b: the coefficient sheaf `W` pulled back along a map `g : A² ⟶ A⁴`
* `S4.Def_RP_MomentB_Pb2`: S4-MomentB, item 6b: `sig_i^* W` is an exterior tensor product on `A² = A¹ ×_K A¹`
* `S4.Def_RP_MomentB_Tau`: S4-MomentB, item 6b (B6, characteristic 2): the plane `Z₀ = {(a,a,c,c)}`
* `S4.Def_RP_MomentB_Pc0`: S4-MomentB, item 6b (B6, characteristic 2): `sig0^* W` is an exterior tensor product
-/

set_option autoImplicit false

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

/-- **`M ↦ H²_c(A¹, M_{A¹} ⊗ K₂)`** as an `HcFun`. -/
def hc2T (K2 : EtSh Λ (An K 1)) (hK2 : C4.FreeClosedStalks Λ K2) : HcFun Λ :=
  haveI := C4.tensorRight_preservesHomology (An.toSpecK K 1) (C4.flatClosedStalks_of_free hK2)
  haveI := Functor.preservesFiniteLimits_of_preservesHomology (tensorRight K2)
  haveI := Functor.preservesFiniteColimits_of_preservesHomology (tensorRight K2)
  (hcCoh (An.cpt K 1) 2 (an1_h3 K Λ l hl m hΛ)).toHcFun (cT K Λ K2)

theorem hc2T_obj (K2 : EtSh Λ (An K 1)) (hK2 : C4.FreeClosedStalks Λ K2) (M : ModuleCat.{0} Λ) :
    (hc2T K Λ l hl m hΛ K2 hK2).obj M = (An.cpt K 1).Hc Λ Set.univ (constSh Λ (An K 1) M ⊗ K2) 2 :=
  rfl

include hl hΛ in
/-- **`|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`.** -/
theorem card_hc2_pullTens_le (K2 : EtSh Λ (An K 1)) (hK2 : C4.FreeClosedStalks Λ K2)
    (R : EtSh Λ (Spec (CommRingCat.of K)))
    [Module.Finite Λ (((geomPtAt (C1.specPt K)).stalkF Λ).obj R)]
    [Finite ((((geomPtAt (C1.specPt K)).stalkF Λ).obj R) ⊗[Λ]
      (An.cpt K 1).Hc Λ Set.univ (unitSh Λ (An K 1) ⊗ K2) 2)] :
    Nat.card ((An.cpt K 1).Hc Λ Set.univ ((pull (An.toSpecK K 1) Λ).obj R ⊗ K2) 2) ≤
      Nat.card ((((geomPtAt (C1.specPt K)).stalkF Λ).obj R) ⊗[Λ]
        (An.cpt K 1).Hc Λ Set.univ (unitSh Λ (An K 1) ⊗ K2) 2) := by
  have e := hcIso Λ (An.cpt K 1)
    (whiskerRightIso ((pull (An.toSpecK K 1) Λ).mapIso (specConstIso K Λ R) ≪≫
      pullConst Λ (An.toSpecK K 1) _) K2) 2
  rw [Nat.card_congr e.toEquiv]
  haveI : Finite ((((geomPtAt (C1.specPt K)).stalkF Λ).obj R) ⊗[Λ]
      (hc2T K Λ l hl m hΛ K2 hK2).obj (ModuleCat.of Λ Λ)) := by assumption
  exact card_le_ew (hc2T K Λ l hl m hΛ K2 hK2) _

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Pb1 =====
section

/-!
# S4-MomentB, item 6b: the coefficient sheaf `W` pulled back along a map `g : A² ⟶ A⁴`

`W = L_ψ(Σ P_j(T_j)) ⊗ ⊗_j T_j^* M_j` (MomentA's `coefW`). If `g` has coordinates `a_j = g ≫ T_j` and
kills `Σ P_j(T_j)`, then `g^* W ≅ a₃^* M₃ ⊗ (a₂^* M₂ ⊗ (a₁^* M₁ ⊗ a₀^* M₀))`.
For `sig1 (a, b) = (a, b, b, a)` and `sig2 (a, b) = (a, b, a, b)` the sum `T₀^N + T₁^N − T₂^N − T₃^N` vanishes.

* `pullAnExtSucc`, `pullAnExt4`, **`pullCoefIso`**;
* `sig1_anSum`, `sig2_anSum`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.MomentA RamanujanPetersson.EtPBC

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) (P : ℕ → K[X]) (M : ℕ → EtSh Λ (A1 K))

/-- **`g^* W ≅ a₃^* M₃ ⊗ (a₂^* M₂ ⊗ (a₁^* M₁ ⊗ a₀^* M₀))`** when `g` kills `Σ P_j(T_j)`. -/
def pullCoefIso {Y : Scheme.{0}} (g : Y ⟶ An K 4) (a : Fin 4 → (Y ⟶ A1 K))
    (ha : ∀ j, g ≫ cm K j = a j) (h0 : g.appTop.hom (anSum K P 4) = 0) :
    (pull g Λ).obj (coefW Fq K Λ ψ P M 4) ≅
      (pull (a 3) Λ).obj (M 3) ⊗ ((pull (a 2) Λ).obj (M 2) ⊗ ((pull (a 1) Λ).obj (M 1) ⊗
        (pull (a 0) Λ).obj (M 0))) :=
  pullTensIsoGen Λ g _ _ ≪≫
    tensorIso
      (pullLpsiIso Fq Λ ψ g _ _ ≪≫ eqToIso (congrArg (Lpsi Fq Λ ψ Y _) h0) ≪≫ zeroIso Fq Λ ψ Y _)
      (pullAnExt4 K Λ M g a ha) ≪≫
    λ_ _ ≪≫ whiskerLeftIso _ (whiskerLeftIso _ (whiskerLeftIso _ (ρ_ _)))

theorem sig1_anSum (N : ℕ) : (sig1 K).appTop.hom (anSum K (sgnN K (X ^ N)) 4) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := sig1_cm K
  rw [anSum_four, map_add, map_add, map_add, appTop_crd, appTop_crd, appTop_crd, appTop_crd,
    h0, h1, h2, h3]
  simp only [sgnN, map_neg]
  abel

theorem sig2_anSum (N : ℕ) : (sig2 K).appTop.hom (anSum K (sgnN K (X ^ N)) 4) = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := sig2_cm K
  rw [anSum_four, map_add, map_add, map_add, appTop_crd, appTop_crd, appTop_crd, appTop_crd,
    h0, h1, h2, h3]
  simp only [sgnN, map_neg]
  abel

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Pb2 =====
section

/-!
# S4-MomentB, item 6b: `sig_i^* W` is an exterior tensor product on `A² = A¹ ×_K A¹`

With `T₁ = anFst 1` (the `A¹` factor) and `An.proj 1` (the `A^1 = An K 1` factor):

* **`sig1CoefIso`**: `sig1^* W ≅ (M₂ ⊗ M₁) ⊠ T₀^*(M₃ ⊗ M₀)` (`sig1 (a, b) = (a, b, b, a)`);
* **`sig2CoefIso`**: `sig2^* W ≅ (M₃ ⊗ M₁) ⊠ T₀^*(M₂ ⊗ M₀)` (`sig2 (a, b) = (a, b, a, b)`),

for `W = L_ψ(Σ_j sgn_j T_j^N) ⊗ ⊗_j T_j^* M_j`. For `M = F, F, F^∨, F^∨` both are `(F^∨ ⊗ F) ⊠ T₀^*(F^∨ ⊗ F)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.MomentA RamanujanPetersson.EtPBC

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) (M : ℕ → EtSh Λ (A1 K))

/-- **`sig1^* W ≅ (M₂ ⊗ M₁) ⊠ T₀^*(M₃ ⊗ M₀)`.** -/
def sig1CoefIso (N : ℕ) :
    (pull (sig1 K) Λ).obj (coefW Fq K Λ ψ (sgnN K (X ^ N)) M 4) ≅
      C4.boxT Λ (f1 := A1.toSpecK K) (f2 := An.toSpecK K 1) (M 2 ⊗ M 1)
        ((pull (anFst K 0) Λ).obj (M 3 ⊗ M 0)) :=
  pullCoefIso Fq K Λ ψ _ M (sig1 K) (a1 K) (sig1_cm' K) (sig1_anSum K N) ≪≫
    whiskerLeftIso _ (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (C4.tensSwap _ _) _ ≪≫ α_ _ _ _ ≪≫
    tensorIso (pullC1Iso K Λ (M 2) (M 1)) (pullC0Iso K Λ (M 3) (M 0))

/-- **`sig2^* W ≅ (M₃ ⊗ M₁) ⊠ T₀^*(M₂ ⊗ M₀)`.** -/
def sig2CoefIso (N : ℕ) :
    (pull (sig2 K) Λ).obj (coefW Fq K Λ ψ (sgnN K (X ^ N)) M 4) ≅
      C4.boxT Λ (f1 := A1.toSpecK K) (f2 := An.toSpecK K 1) (M 3 ⊗ M 1)
        ((pull (anFst K 0) Λ).obj (M 2 ⊗ M 0)) :=
  pullCoefIso Fq K Λ ψ _ M (sig2 K) (a2 K) (sig2_cm' K) (sig2_anSum K N) ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (C4.tensSwap _ _) _ ≪≫ α_ _ _ _) ≪≫
    (α_ _ _ _).symm ≪≫
    tensorIso (pullC1Iso K Λ (M 3) (M 1)) (pullC0Iso K Λ (M 2) (M 0))

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Tau =====
section

/-!
# S4-MomentB, item 6b (B6, characteristic 2): the plane `Z₀ = {(a,a,c,c)}`

`Z₀ = {T₀ = T₁, T₂ = T₃}` is not the image of a section of `p42`; the swap `τ` of the coordinates
`T₁, T₂` of `A⁴` (a `CptIso` of `An.cpt K 4`) carries it to `Z₂ = {T₀ = T₂, T₁ = T₃}`.

* `tau K : CptIso (An.cpt K 4) (An.cpt K 4)`, `tau_cm0` … `tau_cm3`, `tauInv_cm0` … `tauInv_cm3`;
* `mem_Zp_tau`: `τ y ∈ Z₂ ↔ y ∈ Z₀`;
* **`sig0 K := sig2 K ≫ τ⁻¹`** (`(a, a, b, b)`), `sig0_cm`, **`range_sig0 : Set.range (sig0 K) = Zp K 0 1 2 3`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.MomentA RamanujanPetersson.EtArithA
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLpsi

variable (K : Type) [Field K] [IsAlgClosed K]

section Gen

end Gen

theorem sig0_cm : sig0 K ≫ cm K 0 = c2 K 0 ∧ sig0 K ≫ cm K 1 = c2 K 0 ∧
    sig0 K ≫ cm K 2 = c2 K 1 ∧ sig0 K ≫ cm K 3 = c2 K 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := sig2_cm K
  simp only [sig0, Category.assoc, tauInv_cm K 0 0 (tau_cm0 K), tauInv_cm K 1 2 (tau_cm2 K),
    tauInv_cm K 2 1 (tau_cm1 K), tauInv_cm K 3 3 (tau_cm3 K)]
  exact ⟨h0, h2, h1, h3⟩

end RamanujanPetersson.MomentB

end

end

-- ===== S4.Def_RP_MomentB_Pc0 =====
section

/-!
# S4-MomentB, item 6b (B6, characteristic 2): `sig0^* W` is an exterior tensor product

* `sig0_anSum`: in characteristic 2, `sig0 (a, a, b, b)` kills `Σ_j sgn_j T_j^N`;
* **`sig0CoefIso`**: `sig0^* W ≅ (M₃ ⊗ M₂) ⊠ T₀^*(M₁ ⊗ M₀)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.MomentA RamanujanPetersson.EtPBC

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) (M : ℕ → EtSh Λ (A1 K))

theorem sig0_cm' : ∀ j, sig0 K ≫ cm K j = a0 K j := by
  obtain ⟨h0, h1, h2, h3⟩ := sig0_cm K
  intro j
  fin_cases j
  exacts [h0, h1, h2, h3]

theorem sig0_anSum (h2 : (2 : K) = 0) (N : ℕ) :
    (sig0 K).appTop.hom (anSum K (sgnN K (X ^ N)) 4) = 0 := by
  obtain ⟨h0, h1, h2', h3⟩ := sig0_cm K
  have h2X : (2 : K[X]) = 0 := by
    rw [show (2 : K[X]) = C 2 from (map_ofNat C 2).symm, h2, C_0]
  have e : ∀ {R : Type} [CommRing R] (f : K[X] →+* R), f (X ^ N) + f (X ^ N) = 0 := fun f => by
    rw [← map_add, ← two_mul, h2X, zero_mul, map_zero]
  have e0 := e ((c2 K 0).appTop.hom.comp (γA K[X]))
  have e1 := e ((c2 K 1).appTop.hom.comp (γA K[X]))
  rw [RingHom.comp_apply] at e0 e1
  rw [anSum_four, map_add, map_add, map_add, appTop_crd, appTop_crd, appTop_crd, appTop_crd,
    h0, h1, h2', h3]
  simp only [sgnN, map_neg]
  rw [add_assoc _ (-_), ← neg_add, e0, e1, neg_zero, add_zero]

/-- **`sig0^* W ≅ (M₃ ⊗ M₂) ⊠ T₀^*(M₁ ⊗ M₀)`** (characteristic 2). -/
def sig0CoefIso (h2 : (2 : K) = 0) (N : ℕ) :
    (pull (sig0 K) Λ).obj (coefW Fq K Λ ψ (sgnN K (X ^ N)) M 4) ≅
      C4.boxT Λ (f1 := A1.toSpecK K) (f2 := An.toSpecK K 1) (M 3 ⊗ M 2)
        ((pull (anFst K 0) Λ).obj (M 1 ⊗ M 0)) :=
  pullCoefIso Fq K Λ ψ _ M (sig0 K) (a0 K) (sig0_cm' K) (sig0_anSum K h2 N) ≪≫
    (α_ _ _ _).symm ≪≫
    tensorIso (pullC1Iso K Λ (M 3) (M 2)) (pullC0Iso K Λ (M 1) (M 0))

end RamanujanPetersson.MomentB

end

end


