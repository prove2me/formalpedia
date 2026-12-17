-- Prove2me | Definitions.hex_7d.hex_11.Def_RPLib_FX_MoB_003
-- name    : RPLib_FX_MoB_003
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T14:35:36.591485+00:00
-- url     : https://prove2.me/theorems/7d11d5aa-c350-5bae-a876-c26587712ef3
-- title:
--   Katz's fourth-moment reduction, library file 003
-- statement:
--   File 003 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
--   * `S4.Def_RP_MomentB_Pts`: S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections
--   * `S4.Def_RP_MomentB_Ew2`: S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`
--
--   **Formalization note.** One file of a library formalizing Katz's bound on the fourth moment of the monodromy of his auxiliary sheaf (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2), from his reduction of the fourth moment (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_MoA_*`, `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-35); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_09.hex_ec.Def_RPLib_FX_EtPBCC3_009

/-!
# Katz's fourth-moment bound, library file 003

Declarations of the formalization of Katz's upper bound for the fourth moment M4 of the geometric monodromy of
the auxiliary sheaf G on the affine plane (M4 <= 2 in odd characteristic, M4 <= 3 in characteristic 2) from the
moment reduction (momentIso), excision, Kunneth on A^2 and the H^2_c(A^1, End F) bound, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_MoA_*, RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_Cpt`: S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)
* `S4.Def_RP_MomentB_Pts`: S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections
* `S4.Def_RP_MomentB_Ew2`: S4-MomentB, item 6b: `|H²_c(A¹, f^* R ⊗ K₂)| ≤ |R_η ⊗ H²_c(A¹, Λ ⊗ K₂)|`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_Cpt =====
section

/-!
# S4-EtCompact, part 9: compactifications, `R^n f_!` and `H^n_c` (O6, first part)

A compactification `c : Cpt f` of `f : X ⟶ B` is an open immersion `j : X ⟶ Z`, a closed immersion
`i : Z ⟶ P` and a proper `fbar : P ⟶ B` with `j ≫ i ≫ fbar = f`. Then
* `c.ext = j_! ⋙ i_*` (exact), `R^n f_! := R^n fbar_* ∘ c.ext` (`Functor.rightDerived`);
* `H^n_c(S, F) := H^n(P, c.ext (cut S F))` for `S ⊆ X` locally closed (`c.Hc`), with the excision
  long exact sequence (`excE_exact₁/₂/₃` for any exact `E`, here `E = c.ext`);
* independence of the compactification along a closed change of ambient `ι : P ⟶ P'`
  (`Cpt.pushAlong`, `Cpt.hcPushAlong`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves

universe u

variable {Λ : Type u} [CommRing Λ]

section ExcE

variable {X Y : Scheme.{u}} (E : EtSh Λ X ⥤ EtSh Λ Y) [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E] (F : EtSh Λ X)

/-- `HE` through any presentation `S = W ∩ Vᶜ`. -/
def heEquiv {S : Set X} {W V : X.Opens} (h : wvSet W V = S) (n : ℕ) :
    HE E F S n ≃+ H Λ (E.obj (cutWV Λ W V F)) n :=
  Hiso Λ (E.mapIso (cutIsoCutWV F h)) n

variable {S : Set X} (hS : IsLocallyClosed S) (O : X.Opens)

/-- Extension by zero `H^n_E(S ∩ O) → H^n_E(S)`. -/
def extOE (n : ℕ) : HE E F (S ∩ (O : Set X)) n →+ HE E F S n :=
  ((heEquiv E F (wvSet_cut hS) n).symm.toAddMonoidHom.comp (Hmap Λ (excE E F S O).f n)).comp
    (heEquiv E F (wvSet_U hS O) n).toAddMonoidHom

end ExcE

namespace Cpt

end Cpt

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_MomentB_Pts =====
section

/-!
# S4-MomentB, item 6b geometry: points of `A⁴` by coordinates; `H^3_c` of the intersections

* `cm j : A⁴ ⟶ A¹` (the coordinate maps, `crd_eq`), `an4_hom_ext`, `a1_hom_ext`: morphisms into
  `A⁴` / `A¹` over `K` are determined by their coordinates.
* `appTop_eq_of_ev`: functions with the same value at `x` agree on `Spec κ(x)`;
  `cm_eq_of_tv`: equal coordinate values give equal coordinate maps on `Spec κ(x)`.
* `mem_range_of_lift`: `x ∈ range g` once `Spec κ(x) ⟶ X` factors through `g`.
* `mem_diagLine`: a point with four equal coordinates is on the diagonal line;
  `inter12_sub`, `inter0_sub`: `Z₁ ∩ Z₂` and `Z₀ ∩ (Z₁ ∪ Z₂)` lie on it, so
  `hc3_inter12`, `hc3_inter0`: their `H^3_c` vanish (S4-EtPBC-C2's curve bound).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

namespace RamanujanPetersson.MomentB

open RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtSheaves

variable (K : Type) [Field K] [IsAlgClosed K]

/-- Functions with the same value at `x` have the same pull-back to `Spec κ(x)`. -/
theorem appTop_eq_of_ev {Y : Scheme.{0}} (x : Y) (a b : Γ(Y, ⊤))
    (h : Y.Γevaluation x a = Y.Γevaluation x b) :
    (Y.fromSpecResidueField x).appTop.hom a = (Y.fromSpecResidueField x).appTop.hom b := by
  set φ := Y.fromSpecResidueField x
  let s : Spec (Y.residueField x) := IsLocalRing.closedPoint (Y.residueField x)
  have hs : φ s = x := Scheme.fromSpecResidueField_apply x s
  have h' : ∀ y (_ : y = x), Y.Γevaluation y a = Y.Γevaluation y b := by
    rintro y rfl; exact h
  have e1 : (Spec (Y.residueField x)).Γevaluation s (φ.appTop a) =
      (Spec (Y.residueField x)).Γevaluation s (φ.appTop b) := by
    rw [← Scheme.Γevaluation_naturality_apply, ← Scheme.Γevaluation_naturality_apply, h' _ hs]
  have inj : Function.Injective
      (((Spec (Y.residueField x)).Γevaluation s).hom.comp (Scheme.ΓSpecIso (Y.residueField x)).inv.hom) :=
    RingHom.injective _
  have hinv : ∀ c : Γ(Spec (Y.residueField x), ⊤),
      (Scheme.ΓSpecIso (Y.residueField x)).inv.hom ((Scheme.ΓSpecIso (Y.residueField x)).hom.hom c) = c :=
    fun c => by simp
  have key := inj (a₁ := (Scheme.ΓSpecIso (Y.residueField x)).hom.hom (φ.appTop.hom a))
    (a₂ := (Scheme.ΓSpecIso (Y.residueField x)).hom.hom (φ.appTop.hom b))
    (by simp only [RingHom.comp_apply, hinv]; exact e1)
  rw [← hinv (φ.appTop.hom a), ← hinv (φ.appTop.hom b), key]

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

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ) (hΛ : ∀ x : Λ, (l ^ m) • x = 0)

/-- A sheaf on `Spec K` is the constant sheaf on its stalk. -/
def specConstIso (R : EtSh Λ (Spec (CommRingCat.of K))) :
    R ≅ constSh Λ _ (((geomPtAt (C1.specPt K)).stalkF Λ).obj R) :=
  (C2.ffSpec Λ K).preimageIso (constStalkIso Λ (geomPtAt (C1.specPt K)) _).symm

end RamanujanPetersson.MomentB

end

end


