-- Prove2me | Definitions.hex_da.hex_9b.Def_RPLib_FX_MoA_007
-- name    : RPLib_FX_MoA_007
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:07:06.65467+00:00
-- url     : https://prove2.me/theorems/da9b6e89-b67b-5d75-87e7-50fb0430c54e
-- title:
--   Katz's fourth-moment reduction, library file 007
-- statement:
--   File 007 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_MomentA_Stp`: S4-MomentA, file 2: the projection formula for `A¹_S ⟶ S`
--   * `S4.Def_RP_EtLin_LerH`: S4-EtLin, LerH: the middle of one-row compact-support Leray, `Λ`-linearly
--   * `S4.Def_RP_FourierA_P8Stk2`: S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`
--   * `S4.Def_RP_MomentA_Orw`: S4-MomentA, file 21: the `R^4` row of the second Leray (Fourier orthogonality with coefficients)
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_e7.hex_6b.Def_RPLib_FX_EtPBCC4_007
import Definitions.hex_30.hex_e2.Def_RPLib_FX_Lisse2D_012

/-!
# Katz's fourth-moment reduction, library file 007

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_MomentA_Stp`: S4-MomentA, file 2: the projection formula for `A¹_S ⟶ S`
* `S4.Def_RP_EtLin_LerH`: S4-EtLin, LerH: the middle of one-row compact-support Leray, `Λ`-linearly
* `S4.Def_RP_FourierA_P8Stk2`: S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`
* `S4.Def_RP_MomentA_Orw`: S4-MomentA, file 21: the `R^4` row of the second Leray (Fourier orthogonality with coefficients)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_MomentA_Stp =====
section

/-!
# S4-MomentA, file 2: the projection formula for `A¹_S ⟶ S`

For a compactification `d : Cpt gS` of `gS : S ⟶ Spec K`, a sheaf `Φ` on `A¹_S` whose higher direct images with
compact support vanish outside degree `1`, and a coefficient sheaf `W` on `S` with free closed stalks:
* `stepProj`: the projection formula `R^q pr_!(Φ) ⊗ W ≅ R^q pr_!(Φ ⊗ pr^*W)`;
* `stepZero`: a vanishing row stays zero after tensoring with `pr^*W`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C4

section Step

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

include p l hl m hΛ in
/-- **The projection formula for `A¹_S ⟶ S`**: `R^q pr_!(Φ) ⊗ W ≅ R^q pr_!(Φ ⊗ pr^*W)`. -/
def stepProj (W : EtSh Λ S) (hW : FreeClosedStalks Λ W) (q : ℕ)
    (Φ : EtSh Λ (pullback (A1.toSpecK K) gS)) :
    ((A1.cptOver K gS).Rshriek Λ q).obj Φ ⊗ W ≅
      ((A1.cptOver K gS).Rshriek Λ q).obj
        (Φ ⊗ (pull (pullback.snd (A1.toSpecK K) gS) Λ).obj W) :=
  haveI := tensorRight_preservesHomology gS (flatClosedStalks_of_free hW)
  haveI := tensorRight_preservesHomology ((A1.cptOver K gS).fbar ≫ gS)
    (flatClosedStalks_pull Λ gS (A1.cptOver K gS).fbar (flatClosedStalks_of_free hW))
  haveI := tensorRight_preservesMono ((A1.cptOver K gS).fbar ≫ gS)
    (flatClosedStalks_pull Λ gS (A1.cptOver K gS).fbar (flatClosedStalks_of_free hW))
  projIso K Λ p l hl m hΛ gS (A1.cptOver K gS) (EtOrth.isTower_bcA1 K gS) W hW q Φ

include p l hl m hΛ in
/-- A row that vanishes stays zero after tensoring with `pr^*W`. -/
theorem stepZero (W : EtSh Λ S) (hW : FreeClosedStalks Λ W)
    (Φ : EtSh Λ (pullback (A1.toSpecK K) gS)) (i : ℕ)
    (hv : ∀ q : ℕ, q ≠ i → IsZero (((A1.cptOver K gS).Rshriek Λ q).obj Φ)) (q : ℕ) (hq : q ≠ i) :
    IsZero (((A1.cptOver K gS).Rshriek Λ q).obj
      (Φ ⊗ (pull (pullback.snd (A1.toSpecK K) gS) Λ).obj W)) :=
  haveI := tensorRight_preservesHomology gS (flatClosedStalks_of_free hW)
  IsZero.of_iso (Functor.map_isZero (tensorRight W) (hv q hq))
    (stepProj K Λ p l hl m hΛ gS W hW q Φ).symm

end Step

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_EtLin_LerH =====
section

/-!
# S4-EtLin, LerH: the middle of one-row compact-support Leray, `Λ`-linearly

`keyIsoP`, `keyVanish`, `hcLerayMidL` (the middle of `hcLerayEquiv`, `Λ`-linearly).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtLeray

universe u

section HcL

variable {Λ : Type u} [CommRing Λ] {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- `keyIso` restated at the `prodPr` form (so that `lerayPushEquivL Λ (prodPr c0 d)` meets it syntactically). -/
def keyIsoP {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    ((push (prodPr c0 d) Λ).rightDerived q).obj (((c0.prod d).ext Λ).obj F) ≅
      (d.ext Λ).obj (((c0.baseChange g).Rshriek Λ q).obj F) :=
  keyIso c0 d gZ hP q F

theorem keyVanish {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (F : EtSh Λ (pullback f0 g)) (i : ℕ)
    (hF : ∀ q : ℕ, q ≠ i → IsZero (((c0.baseChange g).Rshriek Λ q).obj F)) (q : ℕ) (hq : q ≠ i) :
    IsZero (((push (prodPr c0 d) Λ).rightDerived q).obj (((c0.prod d).ext Λ).obj F)) :=
  IsZero.of_iso (Functor.map_isZero _ (hF q hq)) (keyIsoP c0 d gZ hP q F)

end HcL

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_FourierA_P8Stk2 =====
section

/-!
# S4-FourierA, part 9: stalks of `R^q pr_! L_psi(a1·T1 + a2·T2)` on `A^2_S ⟶ S`

`c = (An.cpt K 2).baseChange gS`, the compactification of `A^2_S = A^2_K ×_K S ⟶ S`.
* `isTower_an2`: `c.fbar` is a tower over `K`;
* `subsingleton_fib2_of_sec`, `isZero_stalk_rshriek_an2_of_fib`: the stalk of `R^q c_! F` at a `K`-rational geometric
  point `s` vanishes when `H^q_c(A^2_K, fibSec2^* F) = 0` (the `n = 2` form of S4-EtOrth `subsingleton_fib_of_sec`);
* `subsingleton_hc_kerA2`: `H^q_c(A^2_K, L_psi(c1·T1 + c2·T2)) = 0` if `q ≠ 4` or `(c1, c2) ≠ 0`;
* **`isZero_stalk_lin2`**: the stalk of `R^q c_! L_psi(a1·T1 + a2·T2)` at a closed `x` is `0` when `q ≠ 4` or
  `x ∈ D(a1) ∪ D(a2)`;
* **`p8_isZero_two`**: `R^q c_! L_psi(a1·T1 + a2·T2) = 0` for `q ≠ 4`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.FourierA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

/-- `A^2_S ⟶ S` is a tower over `K`. -/
theorem isTower_an2 (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) :
    IsTower K gS ((An.cpt K 2).baseChange gS).fbar := by
  have h := isTower_baseChange K (An.cpt K 2) (isTower_An K 1) gS
  rwa [Category.comp_id] at h

section Stalk

end Stalk

end RamanujanPetersson.FourierA

end

end

-- ===== S4.Def_RP_MomentA_Orw =====
section

/-!
# S4-MomentA, file 21: the `R^4` row of the second Leray (Fourier orthogonality with coefficients)

For `W` on `S` with free closed stalks and `c = A²_S ⟶ S`:
* **`rowZero`**: `R^q c_!(L_ψ(a1·T1 + a2·T2) ⊗ pr₂^*W) = 0` for `q ≠ 4`;
* **`rowIso`**: `R^4 c_!(L_ψ(a1·T1 + a2·T2) ⊗ pr₂^*W) ≅ iV_*(iV^*W)` (`V = V(a1, a2)`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4

section Row

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS]

omit [IsAlgClosed K] [AlgebraicGeometry.IsNoetherian S] [LocallyOfFiniteType gS] in
theorem isTower_an2 : C2.IsTower K gS ((An.cpt K 2).baseChange gS).fbar := by
  have h := C2.isTower_baseChange K (An.cpt K 2) (C2.isTower_An K 1) gS
  rwa [Category.comp_id] at h

include p l hl m hΛ in
/-- The projection formula for `A²_S ⟶ S`. -/
def rowProj (W : EtSh Λ S) (hW : FreeClosedStalks Λ W) (q : ℕ)
    (F : EtSh Λ (pullback (An.toSpecK K 2) gS)) :
    (((An.cpt K 2).baseChange gS).Rshriek Λ q).obj F ⊗ W ≅
      (((An.cpt K 2).baseChange gS).Rshriek Λ q).obj
        (F ⊗ (pull (pullback.snd (An.toSpecK K 2) gS) Λ).obj W) :=
  haveI := tensorRight_preservesHomology gS (flatClosedStalks_of_free hW)
  haveI := tensorRight_preservesHomology (((An.cpt K 2).baseChange gS).fbar ≫ gS)
    (flatClosedStalks_pull Λ gS ((An.cpt K 2).baseChange gS).fbar (flatClosedStalks_of_free hW))
  haveI := tensorRight_preservesMono (((An.cpt K 2).baseChange gS).fbar ≫ gS)
    (flatClosedStalks_pull Λ gS ((An.cpt K 2).baseChange gS).fbar (flatClosedStalks_of_free hW))
  projIso K Λ p l hl m hΛ gS ((An.cpt K 2).baseChange gS) (isTower_an2 K gS) W hW q F

end Row

end RamanujanPetersson.MomentA

end

end


