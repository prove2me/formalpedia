-- Prove2me | Definitions.hex_8d.hex_2a.Def_RPLib_FX_EtCupB_012
-- name    : RPLib_FX_EtCupB_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-16T09:09:51.524303+00:00
-- url     : https://prove2.me/theorems/8d2a02cc-6ce6-5850-b966-e66c4b59e39e
-- title:
--   Duality for the cup pairing on the affine line, library file 012
-- statement:
--   File 012 of the library for the duality of the cup product pairing on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
--   * `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
--   * `S4.Def_RP_EtH2C_HcB`: S4-EtH2-C E2: `|H²_c(A¹, G)| ≤ |Γ(P¹, R¹ j_* G) / im|`
--   * `S4.Def_RP_EtCupB_Row`: S4-EtCup-B, file 8 (step C): the one-row isomorphism against a map to an `F₁`-acyclic object
--   * `S4.Def_RP_EtCupB_Sig`: S4-EtCup-B, file 13 (step E, generic part): lifting classes through the connecting map `dl`
--   * `S4.Def_RP_EtCupB_Stp`: S4-EtCup-B, file 23 (steps E + F, generic 1): two base change steps with their transposes
--   * `S4.Def_RP_EtCupB_Dif`: S4-EtCup-B, file 14 (step F, abelian part)
--   * `S4.Def_RP_EtCupB_Gth`: S4-EtCup-B, file 24 (steps E + F, generic 2): the map `θ` on the pushed-out extension
--   * `S4.Def_RP_EtCupB_Gtw`: S4-EtCup-B, file 27 (steps E + F, generic 3): `θ` from two base change steps
--   * `S4.Def_RP_EtCupB_Bet`: S4-EtCup-B, file 16 (step E, geometric part 1): étale base change in degree `0`
--   * `S4.Def_RP_EtCupB_Kmo`: S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism
--   * `S4.Def_RP_EtCupB_Tug`: S4-EtCup-B, file 29 (steps E + F): `exists_theta_two` for etale sheaves, unbundled
--   * `S4.Def_RP_EtCupB_Fin`: S4-EtCup-B, file 15 (steps F (end) and G): from a pairing on the restricted extension to a lift on `P`
--
--   **Formalization note.** One file of a library formalizing the duality of compactly supported cohomology on the affine line for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), where $K$ is an algebraic closure of a finite field of characteristic $p$ and $\Lambda$ is a finite self-injective local ring killed by a power of a prime $\ell \ne p$. The result is that for a lisse sheaf $M$ of projective $\Lambda$-modules on $\mathbb A^1_K$ that has no invariants under the wild inertia at infinity (`EtH2W.WInf`) and whose groups $H^1_c(M)$ and $H^1_c(M^\vee)$ are finite free, the cup product pairing $H^1_c(\mathbb A^1, M) \otimes H^1_c(\mathbb A^1, M^\vee) \to \Lambda(-1)$ (`cupAbs`) is perfect (`bijective_cPair_cupAbs`). It builds on the étale sheaf, compact support, proper base change, Künneth, Frobenius structure and relative cup pairing libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_AuxSheaf_*`, `RPLib_FX_FourB_*`, `RPLib_FX_EtCupA_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie à supports propres, SGA 4, Exposé XVII; P. Deligne, La formule de dualité globale, SGA 4, Exposé XVIII; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); N. M. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Annals of Math. Studies 116 (1988)

import Mathlib
import Definitions.hex_63.hex_b6.Def_RPLib_FX_EtArithA_008
import Definitions.hex_02.hex_60.Def_RPLib_FX_EtCupA_001
import Definitions.hex_d7.hex_a0.Def_RPLib_FX_EtCupA_003
import Definitions.hex_b5.hex_8c.Def_RPLib_FX_EtCupA_007

/-!
# Duality for the cup pairing on the affine line, library file 012

Declarations of the formalization of the perfectness of the cup product pairing
H^1_c(A^1, M) tensor H^1_c(A^1, M^dual) -> Lambda(-1) for a lisse sheaf M on the affine line that is totally
wild at infinity (bijective_cPair_cupAbs), and of its relative form on A^1 x S (a4map, isIso_a4map): extension
by zero and retraction arguments, the diagonal restriction, Kuenneth and Leray comparisons and the trace,
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Kuenneth, Frobenius structure and cup pairing libraries RPLib_FX_EtPBC*,
RPLib_FX_EtArith*, RPLib_FX_Lisse2D_*, RPLib_FX_FourB_* and RPLib_FX_EtCupA_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtH2C_HcL`: S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear
* `S4.Def_RP_EtH2C_LerC`: S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`
* `S4.Def_RP_EtH2C_HcB`: S4-EtH2-C E2: `|H²_c(A¹, G)| ≤ |Γ(P¹, R¹ j_* G) / im|`
* `S4.Def_RP_EtCupB_Row`: S4-EtCup-B, file 8 (step C): the one-row isomorphism against a map to an `F₁`-acyclic object
* `S4.Def_RP_EtCupB_Sig`: S4-EtCup-B, file 13 (step E, generic part): lifting classes through the connecting map `dl`
* `S4.Def_RP_EtCupB_Stp`: S4-EtCup-B, file 23 (steps E + F, generic 1): two base change steps with their transposes
* `S4.Def_RP_EtCupB_Dif`: S4-EtCup-B, file 14 (step F, abelian part)
* `S4.Def_RP_EtCupB_Gth`: S4-EtCup-B, file 24 (steps E + F, generic 2): the map `θ` on the pushed-out extension
* `S4.Def_RP_EtCupB_Gtw`: S4-EtCup-B, file 27 (steps E + F, generic 3): `θ` from two base change steps
* `S4.Def_RP_EtCupB_Bet`: S4-EtCup-B, file 16 (step E, geometric part 1): étale base change in degree `0`
* `S4.Def_RP_EtCupB_Kmo`: S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism
* `S4.Def_RP_EtCupB_Tug`: S4-EtCup-B, file 29 (steps E + F): `exists_theta_two` for etale sheaves, unbundled
* `S4.Def_RP_EtCupB_Fin`: S4-EtCup-B, file 15 (steps F (end) and G): from a pairing on the restricted extension to a lift on `P`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtH2C_HcL =====
section

/-!
# S4-EtH2-C (S, part 3b): `hcMapU` is `Λ`-linear

`hcMapU_smul'` and the bundled `hcMapUL c a n : H^n_c(X, F) →ₗ[Λ] H^n_c(X, G)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtArithA
  RamanujanPetersson.EtLin

universe u

section Smul

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f)

theorem hcMapU_smul' {F G : EtSh Λ X} (a : F ⟶ G) (r : Λ) (n : ℕ) (x : c.Hc Λ Set.univ F n) :
    hcMapU Λ c (r • a) n x = r • hcMapU Λ c a n x := by
  rw [hcMapU_apply, hcMapU_apply, Linear.smul_comp, Linear.comp_smul,
    CategoryTheory.Functor.map_smul, Ext.mk₀_smul, Ext.comp_smul]

end Smul

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_LerC =====
section

/-!
# S4-EtH2-C (E1): the Leray count `|Ext²(A, R N)| ≤ |Hom(A, R¹R N) / Hom(A, R (I/N))|`

Generic (`LerayG`, `adj : L ⊣ R`, `eAB : L A ≅ B`), from the proof of `LerayG.H_push_two_eq_zero_of`:
* `delta2 adj N : Hom(A, R¹R N) →+ Ext²(A, R N)` (the two boundary maps), `delta2_comp_pi` (it kills sections that
  lift to `R (I/N)`), **`delta2_surjective`** when `Ext²(B, N) = 0`;
* **`card_ext_two_le`**: `Nat.card Ext²(A, R N) ≤ Nat.card (Hom(A, R¹R N) ⧸ im Hom(A, R (I/N)))` (finite quotient).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCompact

namespace LerayG

open Abelian

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [EnoughInjectives D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) [R.PreservesZeroMorphisms]
  [L.PreservesMonomorphisms] {A : C} {B : D} (eAB : L.obj A ≅ B) [HasExt.{w} C] [HasExt.{w} D]

/-- The Leray boundary `δ : Hom(A, R¹R N) → Ext²(A, R N)`. -/
def delta2 (N : D) : (A ⟶ R1 R N) →+ Ext.{w} A (R.obj N) 2 where
  toFun y := ((Ext.mk₀ y).comp (presB_shortExact R N).extClass (zero_add 1)).comp
    (presA_shortExact adj N).extClass (show 1 + 1 = 2 from rfl)
  map_zero' := by rw [Ext.mk₀_zero, Ext.zero_comp, Ext.zero_comp]
  map_add' y y' := by rw [Ext.mk₀_add, Ext.add_comp, Ext.add_comp]

theorem delta2_apply (N : D) (y : A ⟶ R1 R N) : delta2.{w} adj N y = ((Ext.mk₀ y).comp
    (presB_shortExact R N).extClass (zero_add 1)).comp (presA_shortExact adj N).extClass
    (show 1 + 1 = 2 from rfl) := rfl

/-- `δ` kills the sections that lift to `R (I/N)`. -/
theorem delta2_comp_pi (N : D) (a : A ⟶ R.obj (Qt N)) :
    delta2.{w} adj N (a ≫ cokernel.π (pushπ R N)) = 0 := by
  have hc : (Ext.mk₀ (cokernel.π (pushπ R N))).comp (presB_shortExact R N).extClass (zero_add 1) = 0 :=
    (presB_shortExact R N).comp_extClass
  rw [delta2_apply, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hc, Ext.comp_zero, Ext.zero_comp]

include eAB in
/-- **`δ` is onto** when `Ext²(B, N) = 0`. -/
theorem delta2_surjective (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0) : Function.Surjective (delta2.{w} (A := A) adj N) := by
  intro e
  have : Injective (presA R N).X₂ := injective_push adj (Injective.under N)
  obtain ⟨x₃, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presA_shortExact adj N) e
    (Ext.eq_zero_of_injective _) (show 1 + 1 = 2 from rfl)
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ (presB_shortExact R N) x₃
    (H_push_one_eq_zero adj eAB (Qt N) (H_Qt_one_eq_zero_of N h2) _) (show 0 + 1 = 1 from rfl)
  refine ⟨Ext.homEquiv₀ y, ?_⟩
  rw [delta2_apply, Ext.mk₀_homEquiv₀_apply]

include adj eAB in
/-- **The Leray count.** -/
theorem card_ext_two_le (N : D) (h2 : ∀ e : Ext.{w} B N 2, e = 0)
    [Finite ((A ⟶ R1 R N) ⧸ (Preadditive.rightComp A (cokernel.π (pushπ R N))).range)] :
    Nat.card (Ext.{w} A (R.obj N) 2) ≤
      Nat.card ((A ⟶ R1 R N) ⧸ (Preadditive.rightComp A (cokernel.π (pushπ R N))).range) := by
  have hle : (Preadditive.rightComp A (cokernel.π (pushπ R N))).range ≤ (delta2.{w} adj N).ker := by
    rintro _ ⟨a, rfl⟩
    exact delta2_comp_pi adj N a
  refine Nat.card_le_card_of_surjective (QuotientAddGroup.lift _ (delta2.{w} adj N) hle) ?_
  intro e
  obtain ⟨y, rfl⟩ := delta2_surjective adj eAB N h2 e
  exact ⟨QuotientAddGroup.mk y, rfl⟩

end LerayG

end RamanujanPetersson.EtCompact

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {X Y : Scheme.{u}} {g : Y ⟶ X} {Λ : Type u} [CommRing Λ]

/-- **Étale Leray count**: `|H²(X, g_* N)| ≤ |Γ(X, R¹g_* N) / im Γ(X, g_*(I/N))|` when `H²(Y, N) = 0`. -/
theorem card_H_push_two_le (N : EtSh Λ Y) (h2 : ∀ e : H Λ N 2, e = 0)
    [Finite ((unitSh Λ X ⟶ LerayG.R1 (push g Λ) N) ⧸
      (Preadditive.rightComp (unitSh Λ X) (cokernel.π (LerayG.pushπ (push g Λ) N))).range)] :
    Nat.card (H Λ ((push g Λ).obj N) 2) ≤ Nat.card ((unitSh Λ X ⟶ LerayG.R1 (push g Λ) N) ⧸
      (Preadditive.rightComp (unitSh Λ X) (cokernel.π (LerayG.pushπ (push g Λ) N))).range) := by
  have := LerayG.pzm (pullAdj g Λ)
  exact LerayG.card_ext_two_le (pullAdj g Λ) (pullConst Λ g (ModuleCat.of Λ Λ)) N h2

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtH2C_HcB =====
section

/-!
# S4-EtH2-C E2: `|H²_c(A¹, G)| ≤ |Γ(P¹, R¹ j_* G) / im|`

`H²_c(A¹, G) ≃ H²(P¹, j_* G)` (`P1.hcPushEquiv`), `H²(A¹, G) = 0` for `G` lisse (`H_two_eq_zero_of_lisse`), and the
Leray count `card_H_push_two_le`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.EtH2C

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

variable (Fp : Type) [Field Fp] [Fintype Fp] (k : Type) [Field k] [IsAlgClosed k] [Algebra Fp k]
  [Algebra.IsAlgebraic Fp k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0) (m : ℕ)
  (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include Fp hl hΛ in
/-- **E2**: `|H²_c(A¹, G)| ≤ |Γ(P¹, R¹ j_* G) / im(Γ(P¹, j_* (I/G)))|` for `G` lisse. -/
theorem card_hc2_le_V (G : EtSh Λ (A1 k)) (hG : IsLisse Λ G)
    [Finite ((unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ⧸
      (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range)] :
    Nat.card ((A1.cpt k).Hc Λ Set.univ G 2) ≤
      Nat.card ((unitSh Λ (P1 k) ⟶ LerayG.R1 (push (chartA1 k) Λ) G) ⧸
        (Preadditive.rightComp (unitSh Λ (P1 k)) (cokernel.π (LerayG.pushπ (push (chartA1 k) Λ) G))).range) := by
  have e : Nat.card ((A1.cpt k).Hc Λ Set.univ G 2) = Nat.card (H Λ ((push (chartA1 k) Λ).obj G) 2) :=
    Nat.card_congr
      (CurveHn.P1.hcPushEquiv (chartA1 k) (CurveHn.P1.genPt_mem_range (j := chartA1 k)) G 0).toEquiv
  rw [e]
  exact card_H_push_two_le G (EtArtinVan.Lisse.H_two_eq_zero_of_lisse Fp k l hl m hΛ G hG)

end RamanujanPetersson.EtH2C

end

end

-- ===== S4.Def_RP_EtCupB_Row =====
section

/-!
# S4-EtCup-B, file 8 (step C): the one-row isomorphism against a map to an `F₁`-acyclic object

`F₁ : C ⥤ D`, `F₂ : D ⥤ E` as in `EtLeray` (additive, left exact, `F₁` preserves injectives), `φ : N ⟶ N'` in `C`,
`N` concentrated in `F₁`-degree `1`, `N'` `F₁`-acyclic, `P`, `P'` injective resolutions of `N`, `N'` and
`ψ : Qc P ⟶ Qc P'` the map induced on `I⁰ / N`.

* `dsIso_nat`, `acycIso_nat`: the dimension shift and the acyclic comparison are natural;
* **`row_strong`**: for `σ : X ⟶ F₁ (Qc P)`,
  `R^(m+1)F₂(σ ≫ dl) ≫ (row iso)⁻¹ ≫ R^(m+2)(F₁F₂)(φ) = 0` implies `R^(m+1)F₂(σ ≫ F₁ ψ) = 0`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

section Ds

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D] [HasInjectiveResolutions C]
  (R : C ⥤ D) [R.Additive] {N N' : C} (φ : N ⟶ N') (P : InjectiveResolution N) (P' : InjectiveResolution N')

/-- A chain map over `φ` and the induced map `Qc P ⟶ Qc P'`. -/
theorem exists_desc_ψ : ∃ (Φ : P.cocomplex ⟶ P'.cocomplex) (ψ : Qc P ⟶ Qc P'),
    P.ι.f 0 ≫ Φ.f 0 = φ ≫ P'.ι.f 0 ∧ cokernel.π (P.ι.f 0) ≫ ψ = Φ.f 0 ≫ cokernel.π (P'.ι.f 0) := by
  have h1 : P.ι.f 0 ≫ (InjectiveResolution.desc φ P' P).f 0 = φ ≫ P'.ι.f 0 := by
    have := congrArg (fun t => HomologicalComplex.Hom.f t 0) (InjectiveResolution.desc_commutes φ P' P)
    simpa using this
  refine ⟨InjectiveResolution.desc φ P' P, cokernel.desc _ ((InjectiveResolution.desc φ P' P).f 0 ≫
    cokernel.π (P'.ι.f 0)) ?_, h1, cokernel.π_desc _ _ _⟩
  rw [reassoc_of% h1, cokernel.condition, comp_zero]

end Ds

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Sig =====
section

/-!
# S4-EtCup-B, file 13 (step E, generic part): lifting classes through the connecting map `dl`

* `exists_step`: for a base change datum `(β, φ)` there are `Φ₀ : Lc I⁰ ⟶ I'⁰` over `φ` and `ψ : Lc (Qc P) ⟶ Qc P'` with
  `Ld (s ≫ dl) ≫ bcF 1 φ = (Ld s ≫ β ≫ R' ψ) ≫ dl` for all `s`;
* **`exists_sigma`**: for an adjunction `L ⊣ Ld`, `Lc` exact and preserving injectives, `β` invertible at `Qc P` and `bcF 1 𝟙`
  a monomorphism: `u : L N₁ ⟶ R¹F₁ N` whose transpose is `s₂ ≫ dl` is `σ ≫ dl`, with `s₂` the transpose of `σ`;
* **`lift_transpose`**: a lift of `σ ≫ F₁ ψ` through `F₁ I''` gives a lift of `s₂ ≫ R'(Lc ψ)` through `R' Lc I''`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

section Step

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {C' : Type*} [Category C'] [Abelian C'] {D' : Type*} [Category D'] [Abelian D']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [Lc.PreservesHomology] [Lc.PreservesMonomorphisms] [Lc.PreservesEpimorphisms]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology] [Ld.PreservesEpimorphisms]
  (β : R ⋙ Ld ⟶ Lc ⋙ R') [HasInjectiveResolutions C] [HasInjectiveResolutions C']
  [PreservesFiniteLimits R] [PreservesFiniteLimits R']

/-- **One step**: base change of classes `s ≫ dl`. -/
theorem exists_step {N : C} {N' : C'} (φ : Lc.obj N ⟶ N') (P : InjectiveResolution N) (P' : InjectiveResolution N') :
    ∃ (Φ₀ : Lc.obj (P.cocomplex.X 0) ⟶ P'.cocomplex.X 0) (ψ : Lc.obj (Qc P) ⟶ Qc P'),
      Lc.map (P.ι.f 0) ≫ Φ₀ = φ ≫ P'.ι.f 0 ∧
      Lc.map (cokernel.π (P.ι.f 0)) ≫ ψ = Φ₀ ≫ cokernel.π (P'.ι.f 0) ∧
      ∀ {Y : D} (s : Y ⟶ R.obj (Qc P)), Ld.map (s ≫ dl R P) ≫ bcF R R' Lc Ld β 1 φ =
        (Ld.map s ≫ β.app (Qc P) ≫ R'.map ψ) ≫ dl R' P' := by
  let Φ : (Lc.mapHomologicalComplex _).obj P.cocomplex ⟶ P'.cocomplex := descR φ ((ExRes.ofInj P).map Lc) P'
  have hΦ : Lc.map (P.ι.f 0) ≫ Φ.f 0 = φ ≫ P'.ι.f 0 := descR_f_zero φ ((ExRes.ofInj P).map Lc) P'
  obtain ⟨ψ, hψ⟩ := exists_ψ Lc φ P P' Φ hΦ
  refine ⟨Φ.f 0, ψ, hΦ, hψ, fun {Y} s => ?_⟩
  rw [Ld.map_comp, Category.assoc, bcF_dl R R' Lc Ld β φ P P' Φ hΦ ψ hψ]
  simp only [Category.assoc]

end Step

section Sig

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {C' : Type*} [Category C'] [Abelian C'] {D' : Type*} [Category D'] [Abelian D']
  (R : C ⥤ D) [R.Additive] (R' : C' ⥤ D') [R'.Additive]
  (Lc : C ⥤ C') [Lc.Additive] [PreservesFiniteLimits Lc] [PreservesFiniteColimits Lc] [Lc.PreservesInjectiveObjects]
  (Ld : D ⥤ D') [Ld.Additive] [Ld.PreservesHomology] [Ld.PreservesEpimorphisms]
  (β : R ⋙ Ld ⟶ Lc ⋙ R') [HasInjectiveResolutions C] [HasInjectiveResolutions C']
  [PreservesFiniteLimits R] [PreservesFiniteLimits R'] {L : D' ⥤ D} (adj : L ⊣ Ld)

/-- `bcF` in degree `1` against the mapped resolution. -/
theorem bcF_dl_ePres {N : C} (P : InjectiveResolution N) :
    Ld.map (dl R P) ≫ bcF R R' Lc Ld β 1 (𝟙 (Lc.obj N)) =
      (β.app (Qc P) ≫ R'.map (eQc Lc P).hom) ≫ dl R' (ePres Lc P) := by
  refine bcF_dl R R' Lc Ld β (𝟙 (Lc.obj N)) P (ePres Lc P) (𝟙 _) ?_ (eQc Lc P).hom ?_
  · rw [ePres_ι_f0, Category.id_comp]
    exact Category.comp_id _
  · rw [map_π_eQc]
    exact (Category.id_comp _).symm

include adj in
/-- **Step E, generic**: the class `u` with transpose `s₂ ≫ dl` is `σ ≫ dl`, `σ` with transpose `s₂`. -/
theorem exists_sigma {N : C} (P : InjectiveResolution N) [IsIso (β.app (Qc P))]
    [Mono (bcF R R' Lc Ld β 1 (𝟙 (Lc.obj N)))] {N₁ : D'} (u : L.obj N₁ ⟶ (R.rightDerived 1).obj N)
    (s₂ : N₁ ⟶ R'.obj (Qc (ePres Lc P)))
    (hu : adj.unit.app N₁ ≫ Ld.map u ≫ bcF R R' Lc Ld β 1 (𝟙 (Lc.obj N)) = s₂ ≫ dl R' (ePres Lc P)) :
    ∃ σ : L.obj N₁ ⟶ R.obj (Qc P), σ ≫ dl R P = u ∧
      adj.unit.app N₁ ≫ Ld.map σ ≫ β.app (Qc P) ≫ R'.map (eQc Lc P).hom = s₂ := by
  let t : N₁ ⟶ Ld.obj (R.obj (Qc P)) := s₂ ≫ R'.map (eQc Lc P).inv ≫ inv (β.app (Qc P))
  let σ : L.obj N₁ ⟶ R.obj (Qc P) := (adj.homEquiv _ _).symm t
  have hσ : adj.unit.app N₁ ≫ Ld.map σ = t :=
    (adj.homEquiv_unit (f := σ)).symm.trans ((adj.homEquiv _ _).apply_symm_apply t)
  have h2 : adj.unit.app N₁ ≫ Ld.map σ ≫ β.app (Qc P) ≫ R'.map (eQc Lc P).hom = s₂ := by
    rw [reassoc_of% hσ]
    simp only [t, Category.assoc, IsIso.inv_hom_id_assoc]
    rw [← R'.map_comp, Iso.inv_hom_id, R'.map_id, Category.comp_id]
  refine ⟨σ, ?_, h2⟩
  have h3 : adj.unit.app N₁ ≫ Ld.map (σ ≫ dl R P) = adj.unit.app N₁ ≫ Ld.map u := by
    rw [← cancel_mono (bcF R R' Lc Ld β 1 (𝟙 (Lc.obj N))), Category.assoc, Category.assoc, hu, Ld.map_comp,
      Category.assoc, bcF_dl_ePres, ← h2]
    simp only [Category.assoc]
  exact (adj.homEquiv _ _).injective ((adj.homEquiv_unit (f := σ ≫ dl R P)).trans
    (h3.trans (adj.homEquiv_unit (f := u)).symm))

/-- **Transposing a lift.** -/
theorem lift_transpose {N : C} (P : InjectiveResolution N) {N₁ : D'} (σ : L.obj N₁ ⟶ R.obj (Qc P))
    (s₂ : N₁ ⟶ R'.obj (Qc (ePres Lc P)))
    (h2 : adj.unit.app N₁ ≫ Ld.map σ ≫ β.app (Qc P) ≫ R'.map (eQc Lc P).hom = s₂) {I'' Q'' : C} (π : I'' ⟶ Q'')
    (ψ : Qc P ⟶ Q'') (r : L.obj N₁ ⟶ R.obj I'') (hr : r ≫ R.map π = σ ≫ R.map ψ) :
    (adj.unit.app N₁ ≫ Ld.map r ≫ β.app I'') ≫ R'.map (Lc.map π) =
      s₂ ≫ R'.map ((eQc Lc P).inv ≫ Lc.map ψ) := by
  have n1 := β.naturality π
  have n2 := β.naturality ψ
  simp only [Functor.comp_map] at n1 n2
  have e : R'.map (eQc Lc P).hom ≫ R'.map (eQc Lc P).inv = 𝟙 _ := by
    rw [← R'.map_comp, Iso.hom_inv_id, R'.map_id]
  rw [Category.assoc, Category.assoc, ← n1, ← Ld.map_comp_assoc, hr, ← h2, R'.map_comp]
  simp only [Category.assoc, reassoc_of% e, ← n2, Ld.map_comp]

end Sig

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Stp =====
section

/-!
# S4-EtCup-B, file 23 (steps E + F, generic 1): two base change steps with their transposes

* `step_transpose`: the transpose of `Ld s ≫ β ≫ R1 ψ`;
* **`exists_two_step`**: two `exists_step`s composed (`Lc = Lc1 ⋙ Lc2`), with the transpose of the resulting map.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

/-- **The transpose of `Ld s ≫ β ≫ R1 ψ`.** -/
theorem step_transpose {C D C1 D1 : Type*} [Category C] [Category D] [Category C1] [Category D1] {R : C ⥤ D} {R1 : C1 ⥤ D1}
    {Lc : C ⥤ C1} {Ld : D ⥤ D1} (β : R ⋙ Ld ⟶ Lc ⋙ R1) {G : D ⥤ C} (a : G ⊣ R) {G1 : D1 ⥤ C1} (a1 : G1 ⊣ R1)
    (ζ : Ld ⋙ G1 ⟶ G ⋙ Lc)
    (h : ∀ Q : C, G1.map (β.app Q) ≫ a1.counit.app (Lc.obj Q) = ζ.app (R.obj Q) ≫ Lc.map (a.counit.app Q)) {Y : D} {Q : C}
    (s : Y ⟶ R.obj Q) {Q1 : C1} (ψ : Lc.obj Q ⟶ Q1) :
    G1.map (Ld.map s ≫ β.app Q ≫ R1.map ψ) ≫ a1.counit.app Q1 =
      ζ.app Y ≫ Lc.map (G.map s ≫ a.counit.app Q) ≫ ψ := by
  have n1 := a1.counit.naturality ψ
  have n2 := ζ.naturality s
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at n1 n2
  have e : G1.map (Ld.map s ≫ β.app Q ≫ R1.map ψ) = G1.map (Ld.map s) ≫ G1.map (β.app Q) ≫ G1.map (R1.map ψ) := by
    rw [G1.map_comp]
    exact congrArg _ (G1.map_comp _ _)
  have h' := h Q
  simp only [Functor.comp_obj, Functor.id_obj] at h'
  rw [e, Category.assoc, Category.assoc, n1, reassoc_of% h', reassoc_of% n2, Lc.map_comp, Category.assoc]

section Two

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {C1 : Type*} [Category C1] [Abelian C1] {D1 : Type*} [Category D1] [Abelian D1]
  {C2 : Type*} [Category C2] [Abelian C2] {D2 : Type*} [Category D2] [Abelian D2]
  (R : C ⥤ D) [R.Additive] (R1 : C1 ⥤ D1) [R1.Additive] (R2 : C2 ⥤ D2) [R2.Additive]
  (Lc1 : C ⥤ C1) [Lc1.Additive] [Lc1.PreservesHomology] [Lc1.PreservesMonomorphisms] [Lc1.PreservesEpimorphisms]
  (Ld1 : D ⥤ D1) [Ld1.Additive] [Ld1.PreservesHomology] [Ld1.PreservesEpimorphisms]
  (Lc2 : C1 ⥤ C2) [Lc2.Additive] [Lc2.PreservesHomology] [Lc2.PreservesMonomorphisms] [Lc2.PreservesEpimorphisms]
  (Ld2 : D1 ⥤ D2) [Ld2.Additive] [Ld2.PreservesHomology] [Ld2.PreservesEpimorphisms]
  (β₁ : R ⋙ Ld1 ⟶ Lc1 ⋙ R1) (β₂ : R1 ⋙ Ld2 ⟶ Lc2 ⋙ R2)
  [HasInjectiveResolutions C] [HasInjectiveResolutions C1] [HasInjectiveResolutions C2]
  [PreservesFiniteLimits R] [PreservesFiniteLimits R1] [PreservesFiniteLimits R2]

/-- **Two steps**, with the transpose of the resulting map. -/
theorem exists_two_step {G : D ⥤ C} (a : G ⊣ R) {G1 : D1 ⥤ C1} (a1 : G1 ⊣ R1) {G2 : D2 ⥤ C2} (a2 : G2 ⊣ R2)
    (ζ₁ : Ld1 ⋙ G1 ⟶ G ⋙ Lc1) (ζ₂ : Ld2 ⋙ G2 ⟶ G1 ⋙ Lc2)
    (h₁ : ∀ Q : C, G1.map (β₁.app Q) ≫ a1.counit.app (Lc1.obj Q) = ζ₁.app (R.obj Q) ≫ Lc1.map (a.counit.app Q))
    (h₂ : ∀ Q : C1, G2.map (β₂.app Q) ≫ a2.counit.app (Lc2.obj Q) = ζ₂.app (R1.obj Q) ≫ Lc2.map (a1.counit.app Q))
    {N : C} {N1 : C1} {N2 : C2} (φ₁ : Lc1.obj N ⟶ N1) (φ₂ : Lc2.obj N1 ⟶ N2) (P : InjectiveResolution N)
    (P₂ : InjectiveResolution N2) :
    ∃ (Φ : Lc2.obj (Lc1.obj (P.cocomplex.X 0)) ⟶ P₂.cocomplex.X 0) (ψ : Lc2.obj (Lc1.obj (Qc P)) ⟶ Qc P₂),
      Lc2.map (Lc1.map (P.ι.f 0)) ≫ Φ = (Lc2.map φ₁ ≫ φ₂) ≫ P₂.ι.f 0 ∧
      Lc2.map (Lc1.map (cokernel.π (P.ι.f 0))) ≫ ψ = Φ ≫ cokernel.π (P₂.ι.f 0) ∧
      ∀ {Y : D} (s : Y ⟶ R.obj (Qc P)), ∃ s₂ : Ld2.obj (Ld1.obj Y) ⟶ R2.obj (Qc P₂),
        Ld2.map (Ld1.map (s ≫ dl R P) ≫ bcF R R1 Lc1 Ld1 β₁ 1 φ₁) ≫ bcF R1 R2 Lc2 Ld2 β₂ 1 φ₂ = s₂ ≫ dl R2 P₂ ∧
        G2.map s₂ ≫ a2.counit.app (Qc P₂) =
          (ζ₂.app (Ld1.obj Y) ≫ Lc2.map (ζ₁.app Y)) ≫ Lc2.map (Lc1.map (G.map s ≫ a.counit.app (Qc P))) ≫ ψ := by
  obtain ⟨Φ₁, ψ₁, e1, e2, e3⟩ := exists_step R R1 Lc1 Ld1 β₁ φ₁ P (injectiveResolution N1)
  obtain ⟨Φ₂, ψ₂, g1, g2, g3⟩ := exists_step R1 R2 Lc2 Ld2 β₂ φ₂ (injectiveResolution N1) P₂
  refine ⟨Lc2.map Φ₁ ≫ Φ₂, Lc2.map ψ₁ ≫ ψ₂, ?_, ?_, fun {Y} s =>
    ⟨Ld2.map (Ld1.map s ≫ β₁.app (Qc P) ≫ R1.map ψ₁) ≫ β₂.app (Qc (injectiveResolution N1)) ≫ R2.map ψ₂, ?_, ?_⟩⟩
  · rw [← Lc2.map_comp_assoc, e1, Lc2.map_comp, Category.assoc, g1, Category.assoc]
  · rw [← Lc2.map_comp_assoc, e2, Lc2.map_comp, Category.assoc, g2, Category.assoc]
  · rw [e3 s]
    exact g3 _
  · rw [step_transpose β₂ a1 a2 ζ₂ h₂, step_transpose β₁ a a1 ζ₁ h₁]
    simp only [Functor.map_comp, Category.assoc]

end Two

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Dif =====
section

/-!
# S4-EtCup-B, file 14 (step F, abelian part)

For `0 ⟶ M ⟶ I ⟶ Q` in an abelian category and `s : S ⟶ Q`, `XX := I ×_Q S`, `incl : M ⟶ XX`:
* `exists_theta`: two lifts to `I''` of a map `T(XX) ⟶ Q''` differ by a map `θ : T(XX) ⟶ A''` extending `δ`;
* **`exists_lift_of_retraction`**: if `incl ≫ ρ` is an isomorphism for some `ρ : XX ⟶ M'`, then `s` lifts to `I`.
-/

set_option autoImplicit false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

/-- **Difference of two lifts.** -/
theorem exists_theta {CP CW : Type*} [Category CP] [Category CW] [Preadditive CP] [Abelian CW] (T : CP ⥤ CW)
    [T.PreservesZeroMorphisms] {M I S XX : CP} {ι : M ⟶ I} {incl : M ⟶ XX} {a : XX ⟶ I} {b : XX ⟶ S}
    (h1 : incl ≫ a = ι) (h2 : incl ≫ b = 0) {A'' I'' Q'' : CW} {ι'' : A'' ⟶ I''} {π'' : I'' ⟶ Q''}
    {w : ι'' ≫ π'' = 0} (hex : (ShortComplex.mk ι'' π'' w).Exact) [Mono ι''] (Φ : T.obj I ⟶ I'') (β : T.obj S ⟶ I'')
    (hb : T.map a ≫ Φ ≫ π'' = T.map b ≫ β ≫ π'') (δ : T.obj M ⟶ A'') (hδ : T.map ι ≫ Φ = δ ≫ ι'') :
    ∃ θ : T.obj XX ⟶ A'', T.map incl ≫ θ = δ ∧ θ ≫ ι'' = T.map a ≫ Φ - T.map b ≫ β := by
  have : Mono (ShortComplex.mk ι'' π'' w).f := (inferInstance : Mono ι'')
  have h0 : (T.map a ≫ Φ - T.map b ≫ β) ≫ π'' = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hb, sub_self]
  have hθ : ∃ θ : T.obj XX ⟶ A'', θ ≫ ι'' = T.map a ≫ Φ - T.map b ≫ β := ⟨hex.lift _ h0, hex.lift_f _ h0⟩
  obtain ⟨θ, hθ⟩ := hθ
  refine ⟨θ, ?_, hθ⟩
  rw [← cancel_mono ι'', Category.assoc, hθ, Preadditive.comp_sub, ← T.map_comp_assoc, ← T.map_comp_assoc, h1, h2,
    T.map_zero, zero_comp, sub_zero, hδ]

section Lift

variable {C : Type*} [Category C] [Abelian C] {M I Q S : C} {ι : M ⟶ I} {π : I ⟶ Q} (w : ι ≫ π = 0) (s : S ⟶ Q)

/-- `M ⟶ I ×_Q S`. -/
def inclX : M ⟶ pullback π s := pullback.lift ι 0 (by rw [w, zero_comp])

@[reassoc (attr := simp)]
theorem inclX_fst : inclX w s ≫ pullback.fst π s = ι := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem inclX_snd : inclX w s ≫ pullback.snd π s = 0 := pullback.lift_snd _ _ _

/-- `M ⟶ I ×_Q S` is the kernel of the second projection. -/
theorem inclX_exact (hex : (ShortComplex.mk ι π w).Exact) [Mono ι] :
    (ShortComplex.mk (inclX w s) (pullback.snd π s) (inclX_snd w s)).Exact := by
  have : Mono (ShortComplex.mk ι π w).f := (inferInstance : Mono ι)
  have : Mono (inclX w s) := by
    have : Mono (inclX w s ≫ pullback.fst π s) := by rw [inclX_fst]; infer_instance
    exact mono_of_mono _ (pullback.fst π s)
  refine ShortComplex.exact_of_f_is_kernel _ (KernelFork.IsLimit.ofι' _ _ fun {T} k hk => ?_)
  have h0 : (k ≫ pullback.fst π s) ≫ π = 0 := by
    rw [Category.assoc, pullback.condition, reassoc_of% hk, zero_comp]
  have hh : ∃ k' : T ⟶ M, k' ≫ ι = k ≫ pullback.fst π s := ⟨hex.lift _ h0, hex.lift_f _ h0⟩
  refine ⟨hh.choose, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, inclX_fst, hh.choose_spec]
  · rw [Category.assoc, inclX_snd, comp_zero, hk]

/-- **If `M ⟶ I ×_Q S` has a retraction (up to an isomorphism), then `s` lifts to `I`.** -/
theorem exists_lift_of_retraction (hex : (ShortComplex.mk ι π w).Exact) [Mono ι] [Epi π] {M' : C}
    (ρ : pullback π s ⟶ M') [IsIso (inclX w s ≫ ρ)] : ∃ t : S ⟶ I, t ≫ π = s := by
  have hX := inclX_exact w s hex
  have : Epi (ShortComplex.mk (inclX w s) (pullback.snd π s) (inclX_snd w s)).g :=
    (inferInstance : Epi (pullback.snd π s))
  let e : pullback π s ⟶ pullback π s := 𝟙 _ - ρ ≫ inv (inclX w s ≫ ρ) ≫ inclX w s
  have he : inclX w s ≫ e = 0 := by
    have h1 : inclX w s ≫ ρ ≫ inv (inclX w s ≫ ρ) ≫ inclX w s = inclX w s := by
      rw [← Category.assoc, IsIso.hom_inv_id_assoc]
    rw [Preadditive.comp_sub, Category.comp_id, h1, sub_self]
  have hsec : ∃ sec : S ⟶ pullback π s, pullback.snd π s ≫ sec = e := ⟨hX.desc e he, hX.g_desc e he⟩
  obtain ⟨sec, hsec⟩ := hsec
  refine ⟨sec ≫ pullback.fst π s, ?_⟩
  rw [← cancel_epi (pullback.snd π s), ← Category.assoc, ← Category.assoc, hsec, Preadditive.sub_comp,
    Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, Category.assoc,
    inclX_fst_assoc, w, comp_zero, comp_zero, sub_zero, pullback.condition]

end Lift

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Gth =====
section

/-!
# S4-EtCup-B, file 24 (steps E + F, generic 2): the map `θ` on the pushed-out extension

**`exists_theta_gen`**: `u = σ ≫ dl` (`exists_sigma`), its lift `r` (hypothesis `hr`, steps A + C + D) and the difference of the
two lifts (`exists_theta`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

variable {C : Type*} [Category C] [Abelian C] {C2 : Type*} [Category C2] [Abelian C2] {D2 : Type*} [Category D2] [Abelian D2]
  {C3 : Type*} [Category C3] [Abelian C3] (T : C ⥤ C2) [T.Additive] (R3 : C3 ⥤ C) [R3.Additive] (R2 : C2 ⥤ D2) [R2.Additive]
  (H : C3 ⥤ C2) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]
  (Jp : C ⥤ D2) [Jp.Additive] [Jp.PreservesHomology] [Jp.PreservesEpimorphisms]
  (β₃ : R3 ⋙ Jp ⟶ H ⋙ R2) [HasInjectiveResolutions C3] [HasInjectiveResolutions C2]
  [PreservesFiniteLimits R3] [PreservesFiniteLimits R2] {L : D2 ⥤ C} (adjJ : L ⊣ Jp) {G2 : D2 ⥤ C2} (a2 : G2 ⊣ R2)

include adjJ in
/-- **The transposed lift**: `β : T S ⟶ H I'` over `T(s♯) ≫ ψ`. -/
theorem exists_beta_gen {Q S : C} (sS : S ⟶ Q) {A A' : C3} (PA : InjectiveResolution A) (P' : InjectiveResolution A')
    (ψ' : Qc PA ⟶ Qc P') (ψ : T.obj Q ⟶ Qc (ePres H PA)) [IsIso (β₃.app (Qc PA))]
    [Mono (bcF R3 R2 H Jp β₃ 1 (𝟙 (H.obj A)))] {N₁ Y2 : D2} (u : L.obj N₁ ⟶ (R3.rightDerived 1).obj A) (κ : N₁ ≅ Y2)
    (s₂ : Y2 ⟶ R2.obj (Qc (ePres H PA)))
    (hu : adjJ.unit.app N₁ ≫ Jp.map u ≫ bcF R3 R2 H Jp β₃ 1 (𝟙 (H.obj A)) = (κ.hom ≫ s₂) ≫ dl R2 (ePres H PA))
    (hr : ∀ σ : L.obj N₁ ⟶ R3.obj (Qc PA), σ ≫ dl R3 PA = u →
      ∃ r : L.obj N₁ ⟶ R3.obj (P'.cocomplex.X 0), r ≫ R3.map (cokernel.π (P'.ι.f 0)) = σ ≫ R3.map ψ')
    (ζ : T.obj S ≅ G2.obj Y2) (hζ : G2.map s₂ ≫ a2.counit.app (Qc (ePres H PA)) = ζ.inv ≫ T.map sS ≫ ψ) :
    ∃ β : T.obj S ⟶ H.obj (P'.cocomplex.X 0),
      β ≫ H.map (cokernel.π (P'.ι.f 0)) = T.map sS ≫ ψ ≫ (eQc H PA).inv ≫ H.map ψ' := by
  obtain ⟨σ, hσ, hσ2⟩ := exists_sigma R3 R2 H Jp β₃ adjJ PA u (κ.hom ≫ s₂) hu
  obtain ⟨r, hr⟩ := hr σ hσ
  have h3 := lift_transpose R3 R2 H Jp β₃ adjJ PA σ (κ.hom ≫ s₂) hσ2 (cokernel.π (P'.ι.f 0)) ψ' r hr
  generalize adjJ.unit.app N₁ ≫ Jp.map r ≫ β₃.app (P'.cocomplex.X 0) = r' at h3
  refine ⟨ζ.hom ≫ G2.map (κ.inv ≫ r') ≫ a2.counit.app _, ?_⟩
  have n1 := a2.counit.naturality (H.map (cokernel.π (P'.ι.f 0)))
  have n2 := a2.counit.naturality ((eQc H PA).inv ≫ H.map ψ')
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at n1 n2
  have h4 : (κ.inv ≫ r') ≫ R2.map (H.map (cokernel.π (P'.ι.f 0))) = s₂ ≫ R2.map ((eQc H PA).inv ≫ H.map ψ') := by
    rw [Category.assoc, h3, Category.assoc, Iso.inv_hom_id_assoc]
  rw [Category.assoc, Category.assoc, ← n1, ← G2.map_comp_assoc, h4, G2.map_comp, Category.assoc, n2, reassoc_of% hζ,
    Iso.hom_inv_id_assoc]

/-- **The map `θ`.** -/
theorem exists_theta_gen {MP S : C} (P : InjectiveResolution MP) (sS : S ⟶ Qc P) {A A' : C3} (PA : InjectiveResolution A)
    (P' : InjectiveResolution A') (D : A ⟶ A') (Φ' : PA.cocomplex.X 0 ⟶ P'.cocomplex.X 0)
    (hΦ' : PA.ι.f 0 ≫ Φ' = D ≫ P'.ι.f 0) (ψ' : Qc PA ⟶ Qc P')
    (hψ' : cokernel.π (PA.ι.f 0) ≫ ψ' = Φ' ≫ cokernel.π (P'.ι.f 0)) (φ : T.obj MP ⟶ H.obj A)
    (Φ : T.obj (P.cocomplex.X 0) ⟶ H.obj (PA.cocomplex.X 0)) (hΦ : T.map (P.ι.f 0) ≫ Φ = φ ≫ H.map (PA.ι.f 0))
    (ψ : T.obj (Qc P) ⟶ Qc (ePres H PA))
    (hψ : T.map (cokernel.π (P.ι.f 0)) ≫ ψ = Φ ≫ H.map (cokernel.π (PA.ι.f 0)) ≫ (eQc H PA).hom)
    (β : T.obj S ⟶ H.obj (P'.cocomplex.X 0))
    (hβ : β ≫ H.map (cokernel.π (P'.ι.f 0)) = T.map sS ≫ ψ ≫ (eQc H PA).inv ≫ H.map ψ') :
    ∃ θ : T.obj (pullback (cokernel.π (P.ι.f 0)) sS) ⟶ H.obj A',
      T.map (inclX (cokernel.condition (P.ι.f 0)) sS) ≫ θ = φ ≫ H.map D := by
  have hex : (ShortComplex.mk (H.map (P'.ι.f 0)) (H.map (cokernel.π (P'.ι.f 0)))
      (by rw [← H.map_comp, cokernel.condition, H.map_zero])).Exact :=
    (ShortComplex.exact_cokernel (P'.ι.f 0)).map H
  have : Mono (P'.ι.f 0) := inferInstance
  have : Mono (H.map (P'.ι.f 0)) := inferInstance
  obtain ⟨θ, h1, -⟩ := exists_theta T (inclX_fst (cokernel.condition (P.ι.f 0)) sS)
    (inclX_snd (cokernel.condition (P.ι.f 0)) sS) hex (Φ ≫ H.map Φ') β (by
      have e1 : H.map Φ' ≫ H.map (cokernel.π (P'.ι.f 0)) = H.map (cokernel.π (PA.ι.f 0)) ≫ H.map ψ' := by
        rw [← H.map_comp, ← hψ', H.map_comp]
      have e2 : Φ ≫ H.map (cokernel.π (PA.ι.f 0)) = T.map (cokernel.π (P.ι.f 0)) ≫ ψ ≫ (eQc H PA).inv := by
        rw [reassoc_of% hψ, Iso.hom_inv_id, Category.comp_id]
      rw [Category.assoc, e1, reassoc_of% e2, hβ, ← T.map_comp_assoc, pullback.condition, T.map_comp, Category.assoc])
    (φ ≫ H.map D) (by
      rw [reassoc_of% hΦ, ← H.map_comp, hΦ', H.map_comp, Category.assoc])
  exact ⟨θ, h1⟩

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Gtw =====
section

/-!
# S4-EtCup-B, file 27 (steps E + F, generic 3): `θ` from two base change steps

**`exists_theta_two`**: the generic parts `exists_two_step`, `exists_beta_gen`, `exists_theta_gen` composed. The geometric input is
the class identity `hu`, the lift `hr` (steps A + C + D) and the transposes of the cells.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

variable {C : Type*} [Category C] [Abelian C] {D : Type*} [Category D] [Abelian D]
  {C2 : Type*} [Category C2] [Abelian C2] {D2 : Type*} [Category D2] [Abelian D2]
  {C3 : Type*} [Category C3] [Abelian C3]
  (R : C ⥤ D) [R.Additive] (R2 : C2 ⥤ D2) [R2.Additive] (R3 : C3 ⥤ C) [R3.Additive]
  (Lc1 : C ⥤ C2) [Lc1.Additive] [Lc1.PreservesHomology] [Lc1.PreservesMonomorphisms] [Lc1.PreservesEpimorphisms]
  (Ld1 : D ⥤ D2) [Ld1.Additive] [Ld1.PreservesHomology] [Ld1.PreservesEpimorphisms]
  (Lc2 : C2 ⥤ C2) [Lc2.Additive] [Lc2.PreservesHomology] [Lc2.PreservesMonomorphisms] [Lc2.PreservesEpimorphisms]
  (Ld2 : D2 ⥤ D2) [Ld2.Additive] [Ld2.PreservesHomology] [Ld2.PreservesEpimorphisms]
  (β₁ : R ⋙ Ld1 ⟶ Lc1 ⋙ R2) (β₂ : R2 ⋙ Ld2 ⟶ Lc2 ⋙ R2)
  (H : C3 ⥤ C2) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] [H.PreservesInjectiveObjects]
  (Jp : C ⥤ D2) [Jp.Additive] [Jp.PreservesHomology] [Jp.PreservesEpimorphisms] (β₃ : R3 ⋙ Jp ⟶ H ⋙ R2)
  [HasInjectiveResolutions C] [HasInjectiveResolutions C2] [HasInjectiveResolutions C3]
  [PreservesFiniteLimits R] [PreservesFiniteLimits R2] [PreservesFiniteLimits R3]

/-- **`θ` from two base change steps.** -/
theorem exists_theta_two {G : D ⥤ C} (a : G ⊣ R) {G2 : D2 ⥤ C2} (a2 : G2 ⊣ R2) (ζ₁ : Ld1 ⋙ G2 ⟶ G ⋙ Lc1)
    (ζ₂ : Ld2 ⋙ G2 ⟶ G2 ⋙ Lc2)
    (h₁ : ∀ Q : C, G2.map (β₁.app Q) ≫ a2.counit.app (Lc1.obj Q) = ζ₁.app (R.obj Q) ≫ Lc1.map (a.counit.app Q))
    (h₂ : ∀ Q : C2, G2.map (β₂.app Q) ≫ a2.counit.app (Lc2.obj Q) = ζ₂.app (R2.obj Q) ≫ Lc2.map (a2.counit.app Q))
    {L : D2 ⥤ C} (adjJ : L ⊣ Jp) {N : C} {N1 : C2} {A A' : C3} (φ₁ : Lc1.obj N ⟶ N1) (φ₂ : Lc2.obj N1 ⟶ H.obj A)
    (P : InjectiveResolution N) (PA : InjectiveResolution A) (P' : InjectiveResolution A') (d : A ⟶ A')
    (Φ' : PA.cocomplex.X 0 ⟶ P'.cocomplex.X 0) (hΦ' : PA.ι.f 0 ≫ Φ' = d ≫ P'.ι.f 0) (ψ' : Qc PA ⟶ Qc P')
    (hψ' : cokernel.π (PA.ι.f 0) ≫ ψ' = Φ' ≫ cokernel.π (P'.ι.f 0)) [IsIso (β₃.app (Qc PA))]
    [Mono (bcF R3 R2 H Jp β₃ 1 (𝟙 (H.obj A)))] {Y : D} (s : Y ⟶ R.obj (Qc P)) [IsIso (ζ₁.app Y)]
    [IsIso (ζ₂.app (Ld1.obj Y))] {N₁ : D2} (u : L.obj N₁ ⟶ (R3.rightDerived 1).obj A) (κ : N₁ ≅ Ld2.obj (Ld1.obj Y))
    (hu : adjJ.unit.app N₁ ≫ Jp.map u ≫ bcF R3 R2 H Jp β₃ 1 (𝟙 (H.obj A)) =
      κ.hom ≫ Ld2.map (Ld1.map (s ≫ dl R P) ≫ bcF R R2 Lc1 Ld1 β₁ 1 φ₁) ≫ bcF R2 R2 Lc2 Ld2 β₂ 1 φ₂)
    (hr : ∀ σ : L.obj N₁ ⟶ R3.obj (Qc PA), σ ≫ dl R3 PA = u →
      ∃ r : L.obj N₁ ⟶ R3.obj (P'.cocomplex.X 0), r ≫ R3.map (cokernel.π (P'.ι.f 0)) = σ ≫ R3.map ψ') :
    ∃ θ : Lc2.obj (Lc1.obj (pullback (cokernel.π (P.ι.f 0)) (G.map s ≫ a.counit.app (Qc P)))) ⟶ H.obj A',
      Lc2.map (Lc1.map (inclX (cokernel.condition (P.ι.f 0)) (G.map s ≫ a.counit.app (Qc P)))) ≫ θ =
        (Lc2.map φ₁ ≫ φ₂) ≫ H.map d := by
  obtain ⟨Φ, ψ, e1, e2, e3⟩ := exists_two_step R R2 R2 Lc1 Ld1 Lc2 Ld2 β₁ β₂ a a2 a2 ζ₁ ζ₂ h₁ h₂ φ₁ φ₂ P (ePres H PA)
  obtain ⟨s₂, g1, g2⟩ := e3 s
  rw [g1] at hu
  have hu := hu.trans (Category.assoc κ.hom s₂ (dl R2 (ePres H PA))).symm
  obtain ⟨β, hβ⟩ := exists_beta_gen (Lc1 ⋙ Lc2) R3 R2 H Jp β₃ adjJ a2 (G.map s ≫ a.counit.app (Qc P)) PA P' ψ' ψ u κ s₂ hu
    hr (asIso (ζ₂.app (Ld1.obj Y) ≫ Lc2.map (ζ₁.app Y))).symm g2
  exact exists_theta_gen (Lc1 ⋙ Lc2) H P (G.map s ≫ a.counit.app (Qc P)) PA P' d Φ' hΦ' ψ' hψ' (Lc2.map φ₁ ≫ φ₂) Φ
    (e1.trans (congrArg (fun t => (Lc2.map φ₁ ≫ φ₂) ≫ t) (ePres_ι_f0 H PA))) ψ
    (e2.trans (congrArg (fun t => Φ ≫ t) (map_π_eQc H PA).symm)) β hβ

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Bet =====
section

/-!
# S4-EtCup-B, file 16 (step E, geometric part 1): étale base change in degree `0`

* **`isIso_bcCell_etale`**: `g^* f_* ⟶ b_* a^*` is an isomorphism for a cartesian square with `g` étale;
* `pull_pinj`: `g^*` preserves injectives for `g` étale;
* `isPb_sqK`: the square of `sqK c0 d` on the ambient schemes is cartesian; `etale_sqK` (`d.i` an isomorphism).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtCupA

universe u

section Bc

variable (Λ : Type u) [CommRing Λ]

theorem push_pfl' {X Y : Scheme.{u}} (f : X ⟶ Y) : PreservesFiniteLimits (push f Λ) :=
  haveI := (pullAdj f Λ).rightAdjoint_preservesLimits; inferInstance

/-- **Étale base change in degree `0`.** -/
theorem isIso_bcCell_etale {P X V W : Scheme.{u}} {f : P ⟶ X} {g : V ⟶ X} [Etale g] {a : W ⟶ P} {b : W ⟶ V}
    (sq : IsPullback a b f g) (Y : EtSh Λ P) : IsIso ((bcCell Λ a g f b sq.w.symm).app Y) := by
  have := push_pfl' Λ f
  have := push_pfl' Λ b
  have h1 : IsIso (bcMorSq Λ a g f b sq.w.symm 0 Y) := by
    rw [← pullRDerSq_hom_eq sq 0 Y]
    infer_instance
  have h := bcMorGen_zero (push f Λ) (push b Λ) (pull a Λ) (pull g Λ) (bcCell Λ a g f b sq.w.symm) Y
  have h2 : IsIso ((bcCell Λ a g f b sq.w.symm).app Y ≫ (push b Λ).toRightDerivedZero.app ((pull a Λ).obj Y)) := by
    rw [← h]
    have : IsIso (bcMorGen (push f Λ) (push b Λ) (pull a Λ) (pull g Λ) (bcCell Λ a g f b sq.w.symm) 0 Y) := h1
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((push b Λ).toRightDerivedZero.app ((pull a Λ).obj Y))

theorem pull_pinj {X Y : Scheme.{u}} (g : X ⟶ Y) [Etale g] : (pull g Λ).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (lshPullAdj g Λ)

end Bc

section Geo

variable {S X0 Y : Scheme.{0}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

theorem sqK_gP_fst : (sqK c0 d).gP ≫ pullback.fst c0.fbar d.fbar = pullback.fst c0.fbar g := by
  change (mapJ d c0.fbar ≫ iD c0 d) ≫ pullback.fst c0.fbar d.fbar = _
  rw [Category.assoc, iD_fst, mapJ_fst]

theorem sqK_gP_snd : (sqK c0 d).gP ≫ pullback.snd c0.fbar d.fbar = pullback.snd c0.fbar g ≫ d.j ≫ d.i := by
  change (mapJ d c0.fbar ≫ iD c0 d) ≫ pullback.snd c0.fbar d.fbar = _
  rw [Category.assoc, iD_snd, mapJ_snd_assoc]

/-- **The ambient square of `sqK` is cartesian.** -/
theorem isPb_sqK : IsPullback (sqK c0 d).gP (pullback.snd c0.fbar g) (pullback.snd c0.fbar d.fbar) (d.j ≫ d.i) := by
  have h1 : IsPullback (pullback.fst c0.fbar d.fbar) (pullback.snd c0.fbar d.fbar) c0.fbar d.fbar :=
    IsPullback.of_hasPullback _ _
  refine IsPullback.of_right (h₁₂ := pullback.fst c0.fbar d.fbar) (h₂₂ := d.fbar) (v₁₃ := c0.fbar) ?_
    (sqK_gP_snd c0 d) h1
  have hb : IsPullback (pullback.fst c0.fbar g) (pullback.snd c0.fbar g) c0.fbar g := IsPullback.of_hasPullback _ _
  have e2 : (d.j ≫ d.i) ≫ d.fbar = g := (Category.assoc _ _ _).trans d.comm
  rw [e2]
  exact Eq.mpr (congrArg (fun t => IsPullback t (pullback.snd c0.fbar g) c0.fbar g) (sqK_gP_fst c0 d)) hb

theorem etale_ji [IsIso d.i] : Etale (d.j ≫ d.i) := inferInstance

theorem etale_sqK [IsIso d.i] : Etale (sqK c0 d).gP :=
  haveI := etale_ji d
  MorphismProperty.of_isPullback (P := @Etale) (isPb_sqK c0 d).flip (etale_ji d)

end Geo

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Kmo =====
section

/-!
# S4-EtCup-B, file 28 (step E, geometric 3): the base change `bcF 1 1` along the key square is an isomorphism

* `isIso_bcF_key`, **`unit_key_inv`**: `unit ≫ J^*(ext a ≫ keyIso⁻¹) ≫ bcF 1 1 = a ≫ R¹(φ₃⁻¹)`;
* `isIso_bcCell_key`: the cell of the key square is an isomorphism at every object;
* `ptNT`: `pullTensMap` as a natural transformation; `tensorRight_preservesEpi`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

section Alg

end Alg

variable {Λ : Type} [CommRing Λ]

/-- `isIso_bcCell_etale` for any proof of the commutation (the proof is substituted for the kernel). -/
theorem isIso_bcCell_etale' {P X V W : Scheme.{0}} {f : P ⟶ X} {g : V ⟶ X} [Etale g] {a : W ⟶ P} {b : W ⟶ V}
    (sq : IsPullback a b f g) (w : b ≫ g = a ≫ f) (Y : EtSh Λ P) : IsIso ((bcCell Λ a g f b w).app Y) := by
  obtain rfl : w = sq.w.symm := rfl
  exact isIso_bcCell_etale Λ sq Y

section Chi

end Chi

/-- `pullTensMap` as a natural transformation in the first variable. -/
def ptNT {X Y : Scheme.{0}} (g : X ⟶ Y) (N : EtSh Λ Y) :
    tensorRight N ⋙ pull g Λ ⟶ pull g Λ ⋙ tensorRight ((pull g Λ).obj N) where
  app A := pullTensMap Λ g A N
  naturality _ _ a := pullTensMap_natural_left Λ g a N

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Tug =====
section

/-!
# S4-EtCup-B, file 29 (steps E + F): `exists_theta_two` for etale sheaves, unbundled

**`exists_theta_sh`**: schemes `P, W, X, B, PP`, the base change square `(gP, f, fb, gW)`, the projection formula along `gW` and the
etale square `(hW, J, π, gW)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtArithA RamanujanPetersson.EtCupA

variable {Λ : Type} [CommRing Λ]

theorem pull_preservesEpi {X Y : Scheme.{0}} (g : X ⟶ Y) : (pull g Λ).PreservesEpimorphisms :=
  Functor.preservesEpimorphisms_of_map_exact _ (pull_map_exact Λ g)

theorem exists_theta_sh {P W X B PP : Scheme.{0}} (gP : W ⟶ P) (f : X ⟶ B) (fb : P ⟶ B) (gW : W ⟶ X)
    (w1 : gW ≫ f = gP ≫ fb) (hW : W ⟶ PP) [Etale hW] (J : X ⟶ P) [Etale J] (pi : PP ⟶ P) (w3 : gW ≫ J = hW ≫ pi)
    (sq : IsPullback hW gW pi J) (N : EtSh Λ X)
    [(tensorRight N).PreservesHomology] [(tensorRight N).PreservesEpimorphisms]
    [(tensorRight ((pull gW Λ).obj N)).PreservesHomology] [(tensorRight ((pull gW Λ).obj N)).PreservesMonomorphisms]
    [(tensorRight ((pull gW Λ).obj N)).PreservesEpimorphisms]
    {LJ : EtSh Λ X ⥤ EtSh Λ P} (adjJ : LJ ⊣ pull J Λ) {MP : EtSh Λ P} {MW : EtSh Λ W} {A A' : EtSh Λ PP}
    (φ₁ : (pull gP Λ).obj MP ⟶ MW) (φ₂ : MW ⊗ (pull gW Λ).obj N ⟶ (pull hW Λ).obj A)
    (R : InjectiveResolution MP) (RA : InjectiveResolution A) (R' : InjectiveResolution A') (d : A ⟶ A')
    (Φ' : RA.cocomplex.X 0 ⟶ R'.cocomplex.X 0) (hΦ' : RA.ι.f 0 ≫ Φ' = d ≫ R'.ι.f 0) (ψ' : Qc RA ⟶ Qc R')
    (hψ' : cokernel.π (RA.ι.f 0) ≫ ψ' = Φ' ≫ cokernel.π (R'.ι.f 0))
    [PreservesFiniteLimits (push fb Λ)] [PreservesFiniteLimits (push gW Λ)] [PreservesFiniteLimits (push pi Λ)]
    (hmono : Mono (bcF (push pi Λ) (push gW Λ) (pull hW Λ) (pull J Λ) (bcCell Λ hW J pi gW w3) 1 (𝟙 ((pull hW Λ).obj A))))
    {L : EtSh Λ B} (s : L ⟶ (push fb Λ).obj (Qc R)) {N₁ : EtSh Λ X} (u : LJ.obj N₁ ⟶ ((push pi Λ).rightDerived 1).obj A)
    (κ : N₁ ≅ (pull f Λ).obj L ⊗ N)
    (hu : adjJ.unit.app N₁ ≫ (pull J Λ).map u ≫
        bcF (push pi Λ) (push gW Λ) (pull hW Λ) (pull J Λ) (bcCell Λ hW J pi gW w3) 1 (𝟙 ((pull hW Λ).obj A)) =
      κ.hom ≫ (tensorRight N).map ((pull f Λ).map (s ≫ dl (push fb Λ) R) ≫
          bcF (push fb Λ) (push gW Λ) (pull gP Λ) (pull f Λ) (bcCell Λ gP f fb gW w1) 1 φ₁) ≫
        bcF (push gW Λ) (push gW Λ) (tensorRight ((pull gW Λ).obj N)) (tensorRight N) (projCell Λ gW N) 1 φ₂)
    (hr : ∀ σ : LJ.obj N₁ ⟶ (push pi Λ).obj (Qc RA), σ ≫ dl (push pi Λ) RA = u →
      ∃ r : LJ.obj N₁ ⟶ (push pi Λ).obj (R'.cocomplex.X 0),
        r ≫ (push pi Λ).map (cokernel.π (R'.ι.f 0)) = σ ≫ (push pi Λ).map ψ') :
    ∃ θ : (pull gP Λ).obj (pullback (cokernel.π (R.ι.f 0)) ((pull fb Λ).map s ≫ (pullAdj fb Λ).counit.app (Qc R))) ⊗
        (pull gW Λ).obj N ⟶ (pull hW Λ).obj A',
      ((pull gP Λ).map (inclX (cokernel.condition (R.ι.f 0)) ((pull fb Λ).map s ≫ (pullAdj fb Λ).counit.app (Qc R))) ▷
          (pull gW Λ).obj N) ≫ θ =
        ((φ₁ ▷ (pull gW Λ).obj N) ≫ φ₂) ≫ (pull hW Λ).map d := by
  have hcell := isIso_bcCell_etale' (Λ := Λ) sq w3 (Qc RA)
  have := pull_preservesEpi (Λ := Λ) gP
  have := pull_preservesEpi (Λ := Λ) f
  have := pull_preservesEpi (Λ := Λ) J
  have i9 : PreservesColimitsOfSize.{0, 0} (pull hW Λ) := (pullAdj hW Λ).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (pull hW Λ) := i9.preservesFiniteColimits
  have := pull_pinj Λ hW
  have i2 : IsIso ((ptNT (Λ := Λ) gW N).app ((pull f Λ).obj L)) := isIso_pullTensMap Λ gW ((pull f Λ).obj L) N
  exact exists_theta_two (push fb Λ) (push gW Λ) (push pi Λ) (pull gP Λ) (pull f Λ) (tensorRight ((pull gW Λ).obj N))
    (tensorRight N) (bcCell Λ gP f fb gW w1) (projCell Λ gW N) (pull hW Λ) (pull J Λ) (bcCell Λ hW J pi gW w3)
    (pullAdj fb Λ) (pullAdj gW Λ) (Mate.sqQ (Λ := Λ) gP f fb gW w1).hom (ptNT gW N) (bcCell_counit Λ gP f fb gW w1)
    (fun Q => projCell_counit Λ gW N Q) adjJ φ₁ φ₂ R RA R' d Φ' hΦ' ψ' hψ' s u κ hu hr

end RamanujanPetersson.EtCupB

end

end

-- ===== S4.Def_RP_EtCupB_Fin =====
section

/-!
# S4-EtCup-B, file 15 (steps F (end) and G): from a pairing on the restricted extension to a lift on `P`

For `J : X ⟶ P`, `0 ⟶ M ⟶ I ⟶ Q` on `P`, `s : S ⟶ Q` and `XX := I ×_Q S`:
* **`exists_lift_of_pairing`**: if `θ : J^*XX ⊗ N ⟶ Λ` restricts to a pairing `J^*M ⊗ N ⟶ Λ` whose adjoint
  `J^*M ⟶ N^∨` is an isomorphism, and `M ≅ J_* J^* M` (`W∞`), then `s` lifts to `I`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite
open scoped TensorProduct

noncomputable section

namespace RamanujanPetersson.EtCupB

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtLpsi

section Curry

universe u

variable {Λ : Type u} [CommRing Λ] {X : Scheme.{u}}

theorem curryPre_natural {P P' F G : EtSh Λ X} (a : P ⟶ P') (m : P'.obj ⊗ F.obj ⟶ G.obj) :
    a.hom ≫ curryPre P' F G m = curryPre P F G ((a.hom ▷ F.obj) ≫ m) := by
  refine NatTrans.ext (funext fun V => ModuleCat.hom_ext (LinearMap.ext fun (p : P.obj.obj V) => ?_))
  change (Shrink.linearEquiv Λ _).symm (curryLin P' F G m V.unop ((a.hom.app V).hom p)) =
    (Shrink.linearEquiv Λ _).symm (curryLin P F G ((a.hom ▷ F.obj) ≫ m) V.unop p)
  congr 1
  refine NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun (z : F.obj.obj (op W.unop.left)) => ?_))
  change (m.app (op W.unop.left)).hom ((P'.obj.map W.unop.hom.op).hom ((a.hom.app V).hom p) ⊗ₜ z) =
    (m.app (op W.unop.left)).hom ((a.hom.app (op W.unop.left)).hom ((P.obj.map W.unop.hom.op).hom p) ⊗ₜ z)
  have h := ConcreteCategory.congr_hom (a.hom.naturality W.unop.hom.op) p
  exact congrArg (fun t => (m.app (op W.unop.left)).hom (t ⊗ₜ z)) h.symm

/-- **Currying is natural in the first sheaf.** -/
theorem curry_natural {P P' F G : EtSh Λ X} (a : P ⟶ P') (μ : P' ⊗ F ⟶ G) :
    a ≫ curry μ = curry ((a ▷ F) ≫ μ) := by
  have h := EtPBC.C4.tensPre_natural Λ a (𝟙 F)
  rw [tensorHom_id] at h
  have h2 : tensPre Λ P F ≫ ((a ▷ F) ≫ μ).hom = (a.hom ▷ F.obj) ≫ tensPre Λ P' F ≫ μ.hom := by
    have h3 := congrArg (fun t => t ≫ μ.hom) h
    simp only [Category.assoc] at h3
    refine h3.trans (congrArg (fun t => t ≫ tensPre Λ P' F ≫ μ.hom) ?_)
    exact tensorHom_id _ _
  refine ObjectProperty.hom_ext _ ?_
  change a.hom ≫ curryPre P' F G (tensPre Λ P' F ≫ μ.hom) = curryPre P F G (tensPre Λ P F ≫ ((a ▷ F) ≫ μ).hom)
  rw [h2, curryPre_natural]

end Curry

variable {Λ : Type} [CommRing Λ] {X P : Scheme.{0}} (J : X ⟶ P)

/-- **From a pairing on the restricted extension to a lift.** -/
theorem exists_lift_of_pairing {M I Q S : EtSh Λ P} {ι : M ⟶ I} {π : I ⟶ Q} (w : ι ≫ π = 0) (s : S ⟶ Q)
    (hex : (ShortComplex.mk ι π w).Exact) [Mono ι] [Epi π] (N : EtSh Λ X)
    (θ : (pull J Λ).obj (pullback π s) ⊗ N ⟶ unitSh Λ X)
    (hθ : IsIso (curry (((pull J Λ).map (inclX w s) ▷ N) ≫ θ)))
    (hW : IsIso ((pullAdj J Λ).unit.app M)) : ∃ t : S ⟶ I, t ≫ π = s := by
  have h1 : inclX w s ≫ (pullAdj J Λ).unit.app (pullback π s) ≫ (push J Λ).map (curry θ) =
      (pullAdj J Λ).unit.app M ≫ (push J Λ).map (curry (((pull J Λ).map (inclX w s) ▷ N) ≫ θ)) := by
    have h := (pullAdj J Λ).unit.naturality (inclX w s)
    simp only [Functor.id_map, Functor.comp_map] at h
    rw [reassoc_of% h, ← Functor.map_comp, curry_natural]
  have : IsIso (inclX w s ≫ (pullAdj J Λ).unit.app (pullback π s) ≫ (push J Λ).map (curry θ)) := by
    rw [h1]
    infer_instance
  exact exists_lift_of_retraction w s hex ((pullAdj J Λ).unit.app (pullback π s) ≫ (push J Λ).map (curry θ))

end RamanujanPetersson.EtCupB

end

end


