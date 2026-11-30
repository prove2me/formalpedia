-- Prove2me | Definitions.hex_76.hex_c5.Def_RPLib_FX_EtPBCC3_011
-- name    : RPLib_FX_EtPBCC3_011
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-11-27T07:48:50.833058+00:00
-- url     : https://prove2.me/theorems/76c562a5-43e6-521c-9aa9-b62935ed5321
-- title:
--   Compactly supported étale cohomology of affine space with Tate twists, library file 011
-- statement:
--   File 011 of the library for compactly supported étale cohomology of affine space with Tate twists: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_P1Hn`: S4-EtCompact: `H^2(G_m, Λ) = 0` and `H^(n+3)(P^1, Λ)` from the affine charts (O8c, file M7)
--   * `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
--   * `S4.Def_RP_EtLeray_Key`: S4-EtLeray, part 12: the key isomorphism `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`
--   * `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
--   * `S4.Def_RP_EtPBC_C3_LinC2`: S4-EtPBC-C3, part 3b': `Ext^1(j_!Λ_{U ∩ V}, Λ) ≃ₗ[Λ] H^1(G_m, Λ)` (Nonempty)
--
--   **Formalization note.** One file of a library formalizing the étale cohomology with compact supports of affine space over an algebraically closed field $K$ with Tate-twisted coefficients: for $\Lambda$ a finite ring with $\ell^m \Lambda = 0$ ($\ell$ invertible in $K$) and $\Lambda(k)$ the constant sheaf $(\Lambda \otimes \mu_{\ell^m})^{\otimes k}$, $H^q_c(\mathbb{A}^{n+1}_K, \Lambda(k)) = 0$ for $q \ne 2n+2$ and $H^{2n+2}_c(\mathbb{A}^{n+1}_K, \Lambda(n+1)) \cong \Lambda$ $\Lambda$-linearly, via $R^q \mathrm{pr}_!$ of the relative affine line and induction on the dimension. It builds on the proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*`, `RPLib_FX_EtPBCC2_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVII (P. Deligne, cohomologie à supports propres) and Exposé XVIII, 2.9 (P. Deligne, morphisme trace), Lecture Notes in Math. 305, Springer (1973); P. Deligne, SGA 4 1/2, [Arcata], Lecture Notes in Math. 569 (1977); J. S. Milne, Étale Cohomology, Princeton University Press (1980), Chapter VI

import Mathlib
import Definitions.hex_1a.hex_04.Def_RPLib_FX_EtPBCC3_003
import Definitions.hex_32.hex_b9.Def_RPLib_FX_EtPBCC3_004
import Definitions.hex_60.hex_5c.Def_RPLib_FX_EtPBCC3_005

/-!
# Compactly supported étale cohomology of affine space with Tate twists, library file 011

Declarations of the formalization of compactly supported étale cohomology of affine space over an
algebraically closed field with Tate-twisted coefficients: H^q_c(A^(n+1), Λ(k)) = 0 for q ≠ 2n+2 and
H^(2n+2)_c(A^(n+1), Λ(n+1)) ≃ Λ, Λ-linearly, re-hosted declaration by declaration from the library
modules below, on top of the proper base change libraries RPLib_FX_EtPBC, RPLib_FX_EtPBCB,
RPLib_FX_EtPBCC1 and RPLib_FX_EtPBCC2. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_P1Hn`: S4-EtCompact: `H^2(G_m, Λ) = 0` and `H^(n+3)(P^1, Λ)` from the affine charts (O8c, file M7)
* `S4.Def_RP_EtCompact_CurveHn`: S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)
* `S4.Def_RP_EtLeray_Key`: S4-EtLeray, part 12: the key isomorphism `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`
* `S4.Def_RP_EtLin_ExtL`: S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps
* `S4.Def_RP_EtPBC_C3_LinC2`: S4-EtPBC-C3, part 3b': `Ext^1(j_!Λ_{U ∩ V}, Λ) ≃ₗ[Λ] H^1(G_m, Λ)` (Nonempty)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_P1Hn =====
section

/-!
# S4-EtCompact: `H^2(G_m, Λ) = 0` and `H^(n+3)(P^1, Λ)` from the affine charts (O8c, file M7)

* `LX.isC1_genField`, `LX.H_genPt_eq_zero`: the generic point of `G_m` is `C₁` (Tsen), so `H^(n+2)` vanishes there;
* **`Gm.H_two_eq_zero`**: `H^2(G_m, Λ) = 0` (`H2Pid.H_two_eq_zero_of_root` for the PID `k[X]_X`);
* `P1.hSuccEquiv`: `H^(n+1)(P^1, Λ) ≃+ H^n(G_m, Λ)` when `H^n(A^1, Λ) = H^(n+1)(A^1, Λ) = 0` (Mayer-Vietoris);
* **`P1.subsingleton_h_add_three`**: `H^(n+3)(P^1, Λ) = 0` when `H^(n+2)`, `H^(n+3)` of `A^1` and `H^(n+2)` of `G_m`
  vanish.
-/

set_option autoImplicit false

open Polynomial AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtCompact

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.Tsen

section GmH2

end GmH2

section P1Hn

variable (K : Type) [Field K] {Λ : Type} [CommRing Λ]

/-- **`H^(n+3)(P^1, Λ) = 0`** from the vanishing of `H^(n+2)`, `H^(n+3)` on `A^1` and `H^(n+2)` on `G_m`. -/
theorem P1.subsingleton_h_add_three (n : ℕ) (hA : Subsingleton (H Λ (unitSh Λ (A1 K)) (n + 2)))
    (hA' : Subsingleton (H Λ (unitSh Λ (A1 K)) (n + 3))) (hG : Subsingleton (H Λ (unitSh Λ (Gm K)) (n + 2))) :
    Subsingleton (H Λ (unitSh Λ (P1 K)) (n + 3)) :=
  @Equiv.subsingleton _ _ (P1.hSuccEquiv K (n + 2) hA hA') hG

end P1Hn

end RamanujanPetersson.EtCompact

end

end

-- ===== S4.Def_RP_EtCompact_CurveHn =====
section

/-!
# S4-EtCompact, A5: `H^(n+3) = 0` on `A¹`, `G_m` and `P¹` over an algebraically closed field (O8c, rest)

* `gal_closed`: closed points of a finite type `k`-algebra (`k` algebraically closed) have trivial Galois groups
  (Mathlib `residueFieldIsoBase`);
* **`H_add_three_eq_zero`**: `H^(n+3)(Spec A, Λ) = 0` for a noetherian integrally closed domain of dimension `≤ 1`
  with `H²(η, -) = 0`, `R²g_* = 0` and Galois-trivial closed points (`R1Gen.H_push_gen_eq_zero` +
  `SgUnit.unitIsoPush`);
* **`A1.H_add_three_eq_zero`**, **`Gm.H_add_three_eq_zero`**: the hypotheses hold for `k[X]`, `k[X]_X` (Tsen +
  `R2Gen.isZero_R1_qt_of_C1`);
* **`P1.H_add_three_eq_zero`**: `H^(n+3)(P¹, Λ) = 0` (`P1.subsingleton_h_add_three`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.CdOne RamanujanPetersson.EtCompact RamanujanPetersson.Tsen
  RamanujanPetersson.EtCompact.GenFrac

section Closed

end Closed

section Curves

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] (l : ℕ) [Fact l.Prime] (hl : (l : k) ≠ 0)
  (m : ℕ) (hΛ : ((l ^ m : ℕ) : Λ) = 0)

include hl hΛ

/-- **`H^(n+3)(P¹, Λ) = 0`** (`k` algebraically closed, `ℓ ≠ char k`, `ℓ^m = 0` in `Λ`). -/
theorem P1.subsingleton_h_add_three' (n : ℕ) : Subsingleton (H Λ (unitSh Λ (P1 k)) (n + 3)) :=
  P1.subsingleton_h_add_three k n (A1.subsingleton_h_add_two k l hl m hΛ n)
    (A1.subsingleton_h_add_two k l hl m hΛ (n + 1)) (Gm.subsingleton_h_add_two k l hl m hΛ n)

end Curves

end RamanujanPetersson.EtCompact.CurveHn

end

end

-- ===== S4.Def_RP_EtLeray_Key =====
section

/-!
# S4-EtLeray, part 12: the key isomorphism `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`

`c0 : Cpt f0`, `d : Cpt g`, `X := X0 ×_S Y`, `π := P0 ×_S Pd ⟶ Pd`, `π' := P0 ×_S Zd ⟶ Zd` (`prZ`),
`N' := iP_* prodJ_! F` (`midSh`), `M_q := R^q π'_* N'` (`midR`), `bc := c0.baseChange g`.
* `rderIso`: `R^n F ≅ R^n G` for `F ≅ G`; `pullIdIso`: `(𝟙 X)^* ≅ 𝟭`;
* **`closedKeyIso`** (closed part): `R^q π_* (prod.ext F) ≅ d.i_* M_q`;
* **`openKeyIso`** (base change): `d.j^* M_q ≅ R^q f_! F`;
* **`isIso_counit_midR`** (boundary): `d.j_! d.j^* M_q ≅ M_q` when `Zd` is of finite type over a field and
  proper base change holds for `π'` at the closed points of `Zd` off `Y`;
* **`keyIso`**: `R^q π_* (prod.ext F) ≅ d.ext (R^q f_! F)`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtLeray

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC

universe u

variable {Λ : Type u} [CommRing Λ]

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- **Base change part**: `d.j^* M_q ≅ R^q f_! F`. -/
def openKeyIso (q : ℕ) (F : EtSh Λ (pullback f0 g)) :
    (pull d.j Λ).obj (midR c0 d q F) ≅ ((c0.baseChange g).Rshriek Λ q).obj F :=
  pullRDerSq (lsqP c0 d) q _ ≪≫
    ((push (pullback.snd c0.fbar g) Λ).rightDerived q).mapIso
      (pullPushSq (lsqZ c0 d) _ ≪≫ (push (bcI c0 (g := g)) Λ).mapIso
        (pullLshSq (lsqX c0 d) F ≪≫ (lsh (bcJ c0 (g := g)) Λ).mapIso ((pullIdIso Λ _).app F)))

end RamanujanPetersson.EtLeray

end

end

-- ===== S4.Def_RP_EtLin_ExtL =====
section

/-!
# S4-EtLin, ExtL: `Λ`-linear versions of the basic `Ext` / `H` maps

Generic (any `Λ`-linear abelian category, `HasExt` implicit): `extIsoLeftL`, `extIsoRightL`, `extAdjMap_smul`,
`extAdjEquivL` (for `L ⊣ R` with `R` linear). Étale: `HmapL`, `HisoL`. Each `…L` has `…L_apply` (`rfl`) to the
additive original.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe w v u v' u'

section Gen

end Gen

section Adj

end Adj

section Et

variable (Λ : Type u) [CommRing Λ] {X : AlgebraicGeometry.Scheme.{u}}

theorem HmapL_apply {F G : EtSh Λ X} (φ : F ⟶ G) (n : ℕ) (x : H Λ F n) : HmapL Λ φ n x = Hmap Λ φ n x :=
  rfl

end Et

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtPBC_C3_LinC2 =====
section

/-!
# S4-EtPBC-C3, part 3b': `Ext^1(j_!Λ_{U ∩ V}, Λ) ≃ₗ[Λ] H^1(G_m, Λ)` (Nonempty)

`P1.h2EquivGm` made `Λ`-linear, second half: `extIsoLeftL` / `extAdjEquivL` / `HisoL` (skipping the round trip
through `H^1(U ∩ V)` of the additive version).
One `Nonempty` theorem per file: the kernel check of these linear chains is the cost
(`scratch/kb/kernel_tax_linear_chain_c3.md`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLin

universe u

variable (K : Type u) [Field K] (Λ : Type u) [CommRing Λ]

/-- **`Ext^1(j_!Λ_{U ∩ V}, Λ) ≃ₗ[Λ] H^1(G_m, Λ)`** (`extIsoLeftL`, `extAdjEquivL`, `HisoL`). -/
theorem P1.nonempty_extGmL :
    Nonempty (Abelian.Ext.{u} (openCut Λ ((chartA1 K).opensRange ⊓ (chartA1' K).opensRange) (unitSh Λ (P1 K)))
      (unitSh Λ (P1 K)) 1 ≃ₗ[Λ] H Λ (unitSh Λ (Gm K)) 1) :=
  ⟨(extIsoLeftL Λ (eqToIso (congrArg (fun O => openCut Λ O (unitSh Λ (P1 K))) (P1.opensRange_chartGm K)))
      (unitSh Λ (P1 K)) 1).trans
    ((extIsoLeftL Λ ((lsh (chartGm K) Λ).mapIso (resUnitIsoOf (Λ := Λ) (chartGm K)).symm ≪≫
        lshResIso (chartGm K) (unitSh Λ (P1 K))) (unitSh Λ (P1 K)) 1).trans
      ((extAdjEquivL Λ (lshAdj (chartGm K) Λ) (unitSh Λ (Gm K)) (unitSh Λ (P1 K)) 1).trans
        (HisoL Λ (resUnitIsoOf (Λ := Λ) (chartGm K)) 1)))⟩

end RamanujanPetersson.EtPBC.C3

end

end


