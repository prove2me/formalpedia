-- Prove2me | Definitions.hex_64.hex_6a.Def_RPLib_FX_EtArithB2_002
-- name    : RPLib_FX_EtArithB2_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:30:42.533794+00:00
-- url     : https://prove2.me/theorems/646af6a9-4b89-52fb-ae4c-e25f8905d077
-- title:
--   Change of coefficient rings and level maps of R^q f_! at closed stalks, library file 002
-- statement:
--   File 002 of the library for change of coefficient rings and level maps of R^q f_! at closed stalks: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
--   * `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
--   * `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
--   * `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
--   * `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
--   * `S4.Def_RP_EtArith_B2_ResSec`: S4-EtArith-B2 (9) R2a: the unit map `Λ'_X ⟶ resSc (Λ_X)`
--   * `S4.Def_RP_EtArith_B2_ResHG`: S4-EtArith-B2 (9) R2b: change of the source after an exact functor (generic)
--   * `S4.Def_RP_EtArith_B2_ResPH`: S4-EtArith-B2 (9) R5-B B1: `pullH` (iso pullback on `H^n`) and `resH`, part A
--   * `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
--   * `S4.Def_RP_EtArith_B2_ResFibNat`: S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps
--   * `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
--   * `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
--   * `S4.Def_RP_EtArith_B2_ResLvlAr`: S4-EtArith-B2 (12) R5-B B5: the level map commutes with the arithmetic Frobenius
--   * `S4.Def_RP_EtArith_B2_ResTens`: S4-EtArith-B2 (9) R6a: the level map after `⊗ Λ` (generic algebra)
--   * `S4.Def_RP_EtArith_B2_ResTensL`: S4-EtArith-B2 (9) R6c: semilinear level maps after `⊗ Λ` (generic algebra)
--
--   **Formalization note.** One file of a library formalizing change of coefficient rings for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): restriction of scalars `resSc φ X` along a ring map $\varphi\colon \Lambda' \to \Lambda$ and its compatibility with pull-back, push-forward, extension by zero, $i_* j_!$, tensor products, Tate-type twists and Weil structures (`resW`); the induced map `resH` on $\operatorname{Ext}^n(\Lambda, -)$; and the level map `lvl` from the stalk $(R^q f_! K')_{\bar s}$ to $(R^q f_! K)_{\bar s}$ along a map $K' \to \operatorname{res}_\varphi K$ at a geometric point (through proper base change to the fibre), with `lvl_surjective_of_stalk` (surjective when $(R^{q+1} f_! \ker)_{\bar s} = 0$), `lvl_tens_bijective` ($\Lambda \otimes_{\Lambda'} (R^q f_! K')_{\bar s} \cong (R^q f_! K)_{\bar s}$ for free stalks of equal rank) and `lvl_arith` (compatibility with the arithmetic Frobenius at a $K$-point). It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2 and Fonctions L modulo l^n et modulo p (Lecture Notes in Math. 569, Springer 1977); SGA 5, Exposé VI (l-adic coefficients); SGA 4, Exposé XVII; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §12

import Mathlib
import Definitions.hex_58.hex_29.Def_RPLib_FX_EtArithP_001

/-!
# Change of coefficient rings and level maps for R^q f_! at closed stalks, library file 002

Declarations of the formalization of restriction of scalars resSc along a ring map Λ' → Λ for étale
sheaves (compatibility with pull, push, j_!, i_* j_!, tensor products and Weil structures; the induced map
resH on Ext), the level map lvl : (R^q f_! K')_s → (R^q f_! K)_s along a reduction map K' → resSc K at a
geometric point (via proper base change), its surjectivity (lvl_surjective_of_stalk), its bijectivity after
Λ ⊗_Λ' - (lvl_tens_bijective) and its compatibility with the arithmetic Frobenius (lvl_arith), re-hosted
declaration by declaration from the library modules below, on top of the étale sheaf, compact support,
proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_P_P4W`: S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`
* `S4.Def_RP_EtArith_P_Pt`: S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`
* `S4.Def_RP_EtArith_P_StkFrob`: S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point
* `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
* `S4.Def_RP_EtArith_B2_ResLshC`: S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`
* `S4.Def_RP_EtArith_B2_ResSec`: S4-EtArith-B2 (9) R2a: the unit map `Λ'_X ⟶ resSc (Λ_X)`
* `S4.Def_RP_EtArith_B2_ResHG`: S4-EtArith-B2 (9) R2b: change of the source after an exact functor (generic)
* `S4.Def_RP_EtArith_B2_ResPH`: S4-EtArith-B2 (9) R5-B B1: `pullH` (iso pullback on `H^n`) and `resH`, part A
* `S4.Def_RP_EtArith_P_P4Tr`: S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity
* `S4.Def_RP_EtArith_B2_ResFibNat`: S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps
* `S4.Def_RP_EtArith_B2_ResTrE`: S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`
* `S4.Def_RP_EtArith_B2_ResFibC`: S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars
* `S4.Def_RP_EtArith_B2_ResLvlAr`: S4-EtArith-B2 (12) R5-B B5: the level map commutes with the arithmetic Frobenius
* `S4.Def_RP_EtArith_B2_ResTens`: S4-EtArith-B2 (9) R6a: the level map after `⊗ Λ` (generic algebra)
* `S4.Def_RP_EtArith_B2_ResTensL`: S4-EtArith-B2 (9) R6c: semilinear level maps after `⊗ Λ` (generic algebra)
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_P_P4W =====
section

/-!
# S4-EtArith-P, part Pa7 (row P4-ARITH), kernel helpers: chases, pastings, wrappers, `HEqv`

* `ext_chase` (the `Ext` chase of the pair form, `HasExt` instances implicit), `p4_chase` (the sheaf chase),
  `chain4`, `chain0`, `chainS` (pastings of function identities);
* `acgH`: a pre-checked high-priority `AddCommGroup (H Λ F n)` instance (the kernel checks the raw
  `Ext.instAddCommGroup` term once, here, instead of once per scheme variable in every declaration);
* `hiso_apply`; `Ewa e x = e x` (`H ≃+ H`), `Ewha` (`H →+ H`), `Ewia` (`M ≃+ H`) as plain functions;
* `HEqv F G n` (the type `H^n(F) ≃+ H^n(G)`), `transH` (composition), `transH_apply`, `reflH`, `reflH_apply`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Chase

universe w

end Chase

section Cat

end Cat

universe v₁ v₂ v₃ v₄ v₅ v₆

variable {Λ : Type u} [CommRing Λ]

/-- `e x` for `e : H^n(F) →+ H^k(G)` as a plain function. -/
abbrev Ewha {X1 Y1 : Scheme.{u}} {F : EtSh Λ X1} {G : EtSh Λ Y1} {n k : ℕ} (e : H Λ F n →+ H Λ G k)
    (a : H Λ F n) : H Λ G k :=
  e a

/-- `e x` for `e : M ≃+ H^n(F)` as a plain function (the `Add M` instance is unified, not synthesized). -/
abbrev Ewia {M : Type u} {inst : Add M} {X1 : Scheme.{u}} {F : EtSh Λ X1} {n : ℕ} (e : @AddEquiv M (H Λ F n) inst _)
    (a : M) : H Λ F n :=
  e a

/-- **`H^n(F) ≃+ H^n(G)`** as a type. -/
def HEqv {X Y : Scheme.{u}} (F : EtSh Λ X) (G : EtSh Λ Y) (n : ℕ) : Type u :=
  H Λ F n ≃+ H Λ G n

/-- **Composition of `H`-isomorphisms** (`AddEquiv.trans`). -/
def transH {X Y Z : Scheme.{u}} {F : EtSh Λ X} {G : EtSh Λ Y} {K : EtSh Λ Z} {n : ℕ} (e₁ : H Λ F n ≃+ H Λ G n)
    (e₂ : H Λ G n ≃+ H Λ K n) : HEqv F K n :=
  e₁.trans e₂

/-- The identity of `H^n(F)`, typed `HEqv`. -/
def reflH {X : Scheme.{u}} (F : EtSh Λ X) (n : ℕ) : HEqv F F n :=
  AddEquiv.refl _

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_Pt =====
section

/-!
# S4-EtArith-P, part Pa1 (row CLOSED-PTS): `σ`-moved `K`-points, periods and closed points of degree `d`

For a scheme `Y` with an automorphism `σ : Y ≅ Y` covering an automorphism `e` of `Spec K` (in the application
`e = sigK τ`, `τ` the `q`-power Frobenius of `K`), a `K`-point `s : Spec K ⟶ Y` is moved to
`movePt e σ s := e.hom ≫ s ≫ σ.inv`, the unique `s'` with `s' ≫ σ.hom = e.hom ≫ s` (the relation of
`EtArithA.sigSqMor`). Then:

* `movePt` is a bijection (`movePtEquiv`) and preserves sections of a structure map `g` that `σ` covers;
* its iterates are the moved points for the powers: `(movePt e σ)^[r] = movePt (sigPow e r) (sigPow σ r)`;
* `IsPtOver e σ r s` (`s` is a point over `F_(q^r)`): `s` is fixed by the `r`-th iterate, i.e.
  `s ≫ (σ^r).hom = (e^r).hom ≫ s`;
* `ptDeg e σ s`: the minimal period, the degree of the closed point through `s`; a closed point of degree `d`
  is the orbit `orbitPt e σ s i` (`i < d`) of a point of minimal period `d`, with `d` distinct points, and `s`
  lies over `F_(q^r)` iff `ptDeg ∣ r`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace RamanujanPetersson.EtArithP

universe u

section Pow

end Pow

variable {K : Type u} [Field K] {Y : Scheme.{u}}

section Move

variable (e : Spec (CommRingCat.of K) ≅ Spec (CommRingCat.of K)) (σ : Y ≅ Y)

/-- **`s` lies over `F_(q^r)`**: it is fixed by the `r`-th iterate of the move. -/
def IsPtOver (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) : Prop :=
  Function.IsPeriodicPt (movePt e σ) r s

/-- **The degree of the closed point through `s`**: the minimal period of the move. -/
def ptDeg (s : Spec (CommRingCat.of K) ⟶ Y) : ℕ := Function.minimalPeriod (movePt e σ) s

/-- **The orbit points** `orbitPt e σ s i = movePt^[i] s` (the `K`-points of the closed point through `s`). -/
def orbitPt (s : Spec (CommRingCat.of K) ⟶ Y) (i : ℕ) : Spec (CommRingCat.of K) ⟶ Y :=
  (movePt e σ)^[i] s

theorem orbitPt_zero (s : Spec (CommRingCat.of K) ⟶ Y) : orbitPt e σ s 0 = s := rfl

end Move

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_P_StkFrob =====
section

/-!
# S4-EtArith-P, part Pa5 (rows CLOSED-PTS, A8): the Frobenius of a Weil sheaf at a closed point

For a Weil sheaf `W = (G, φ : σ^* G ≅ G)` on `(Y, σ)` (`σ` covering `σ_K(τ)`) and a `K`-point `s`:

* `stalkTr_natural`: `SqMor.stalkTr` is natural in the sheaf;
* `mvSq τ σ s`: the morphism of `(𝟙_Y, ·)`-squares moving `s` to `movePt s` (`EtArithA.sigSqMor`);
* **`stkT W s : W_s ⟶ W_(movePt s)`**: stalk transport along `σ`, then `φ` (an isomorphism, natural in `W`);
* **`orbT W i s : W_s ⟶ W_(orbitPt s i)`**: the composite of the `stkT` along the orbit;
* **`arithPt W r s h : W_s ⟶ W_s`** for `s` over `F_(q^r)` (`h : IsPtOver r s`): the `r`-th iterate through
  `φ`, the arithmetic Frobenius of the closed point through `s` when `r = ptDeg s` (its inverse **`frobPt`** is the
  geometric one), with `Λ`-linear forms `arithPtL` / `frobPtL`;
* **`stkT_arithPt`**: moving `s` along the orbit conjugates `arithPt` (so its characteristic polynomial is that
  of the closed point, independent of the `K`-point chosen over it).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA

universe u

section Nat

end Nat

variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K)
  {Y : Scheme.{u}} (σ : Y ≅ Y)

variable (W : WeilSh Λ σ)

/-- Transport between the stalks at equal points. -/
def stkEq {s t : Spec (CommRingCat.of K) ⟶ Y} (h : s = t) :
    ((kPt s).stalkF Λ).obj W.G ⟶ ((kPt t).stalkF Λ).obj W.G :=
  eqToHom (by rw [h])

instance isIso_stkEq {s t : Spec (CommRingCat.of K) ⟶ Y} (h : s = t) : IsIso (stkEq σ W h) := by
  unfold stkEq
  infer_instance

theorem stkEq_rfl (s : Spec (CommRingCat.of K) ⟶ Y) : stkEq σ W (rfl : s = s) = 𝟙 _ := rfl

/-- **The orbit transport** `W_s ⟶ W_(orbitPt s i)` (composite of `stkT` along the orbit). -/
def orbT : (i : ℕ) → (s : Spec (CommRingCat.of K) ⟶ Y) →
    (((kPt s).stalkF Λ).obj W.G ⟶ ((kPt (orbitPt (sigK τ) σ s i)).stalkF Λ).obj W.G)
  | 0, _ => 𝟙 _
  | i + 1, s => stkT τ σ W s ≫ orbT i (movePt (sigK τ) σ s)

theorem orbT_zero (s : Spec (CommRingCat.of K) ⟶ Y) : orbT τ σ W 0 s = 𝟙 _ := rfl

theorem orbT_succ (i : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) :
    orbT τ σ W (i + 1) s = stkT τ σ W s ≫ orbT τ σ W i (movePt (sigK τ) σ s) := rfl

/-- **The arithmetic Frobenius at a point over `F_(q^r)`**: the `r`-th iterate through `φ`. For
`r = ptDeg s` it is the arithmetic Frobenius of the closed point through `s` acting on `W_s`. -/
def arithPt (r : ℕ) (s : Spec (CommRingCat.of K) ⟶ Y) (h : IsPtOver (sigK τ) σ r s) :
    ((kPt s).stalkF Λ).obj W.G ⟶ ((kPt s).stalkF Λ).obj W.G :=
  orbT τ σ W r s ≫ stkEq σ W (show orbitPt (sigK τ) σ s r = s from h)

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtPBC_C1_RcEx =====
section

/-!
# S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)

For a short exact `0 ⟶ F' ⟶ F ⟶ F'' ⟶ 0` of etale sheaves on `X` and `c : Cpt f`, `f : X ⟶ B`:

* **`rshriek_stalk_exact`**: at a geometric point `s` with `PBCGood Λ c.fbar s`, the stalk sequence
  `(R^q f_! F')_s ⟶ (R^q f_! F)_s ⟶ (R^q f_! F'')_s` is exact (from `pbcEquivC_natural` and the
  covariant `Ext` sequence of the fibre);
* **`exact_of_closed`, `mono_of_closed`, `epi_of_closed`**: on a scheme locally of finite type over a field,
  exactness, monos and epis of etale sheaves are detected at closed points (from `isZero_of_closed`);
* **`rshriek_exact`**: if `f` is `PBCGood` at the closed points of `B` (`B` locally of finite type over `K`),
  `R^q f_! F' ⟶ R^q f_! F ⟶ R^q f_! F''` is exact; **`rshriek_mono`**: its left map is a mono when
  `R^p f_! F'' = 0` (`q = p + 1`), and always for `q = 0` (**`rshriek_mono_zero`**); **`rshriek_epi`**: its right map
  is an epi when `R^(q+1) f_! F' = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

section Transport

end Transport

section ExtGen

open Abelian

/- Kernel cost (laptop): each declaration whose statement mentions `H Λ F n`/`Hmap` costs ~2.5 s (the H/Ext
crossing of kb/lean_kernel_syntactic_hypothesis_match.md); so `hmap_exact₂` is inlined in `rshriek_stalk_exact`. -/
variable {C : Type*} [Category C] [Abelian C] {hE : HasExt C} {A₁ A₂ A₃ : C} (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃)
  (w : a ≫ b = 0) (Z : C)

/-- `Ext^p(Z, A₂) ⟶ Ext^p(Z, A₃)` is surjective when `Ext^(p+1)(Z, A₁) = 0`. -/
theorem ext_surjective (hS : (ShortComplex.mk a b w).ShortExact) (p : ℕ)
    (h0 : ∀ z : Ext Z A₁ (p + 1), z = 0) (x : Ext Z A₃ p) :
    ∃ y : Ext Z A₂ p, y.comp (Ext.mk₀ b) (add_zero p) = x :=
  Ext.covariant_sequence_exact₃ _ hS x rfl (h0 _)

end ExtGen

section HGen

variable {Λ : Type u} [CommRing Λ] {Y : Scheme.{u}} {A₁ A₂ A₃ : EtSh Λ Y} (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃)
  (w : a ≫ b = 0)

/-- `H^p(A₂) ⟶ H^p(A₃)` is surjective when `H^(p+1)(A₁) = 0`. -/
theorem hmap_surjective (hS : (ShortComplex.mk a b w).ShortExact) (p : ℕ)
    (h0 : ∀ z : H Λ A₁ (p + 1), z = 0) : Function.Surjective (Hmap Λ b p) :=
  fun x => ext_surjective a b w _ hS p h0 x

end HGen

section Closed

open ZeroObject

end Closed

section RC

end RC

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLshC =====
section

/-!
# S4-EtArith-B2 (9) R5-B B2c: `sqQ`, `lshCell`, `trJ` and `extTr` commute with `resSc`

`pullCompIso_res[_inv]`, `pullCongr_res`, `pullResApp_nat`, `sqQ_res`, **`lshCell_res`**, **`trJ_res`**,
`extResIso_hom_app`, `pushRes_map`, **`extTr_res`**. Kernel note: naturality squares of concrete cells go through
the generic `nat_comp_gen` (a kernel defeq `(F ⋙ G).map g = G.map (F.map g)` at a concrete cell `g` times out).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.EtMV RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

omit [CommRing Λ'] [CommRing Λ] in
/-- Naturality of a transformation between composites, in unfolded form (generic; kernel-cheap). -/
theorem nat_comp_gen {C D D' E : Type*} [Category C] [Category D] [Category D'] [Category E] (F : C ⥤ D)
    (G : D ⥤ E) (F' : C ⥤ D') (G' : D' ⥤ E) (α : F ⋙ G ⟶ F' ⋙ G') {X Y : C} (g : X ⟶ Y) :
    G.map (F.map g) ≫ α.app Y = α.app X ≫ G'.map (F'.map g) :=
  α.naturality g

section SqQ

end SqQ

section Cell

end Cell

section Tr

open RamanujanPetersson.EtCompact

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

omit [CommRing Λ'] [CommRing Λ] in
theorem ext_chain_gen {C : Type*} [Category C] {a b c d e f g g' b' : C} (t : a ⟶ b) (pj : b ⟶ c) (px : c ⟶ d)
    (r2 : d ⟶ e) (q : b ⟶ b') (pz : b' ⟶ g) (rj : g ⟶ e) (s : a ⟶ f) (t2 : f ⟶ b') (pE : f ⟶ g')
    (rt : g' ⟶ g) (rr : g' ⟶ e) (hJ : pj ≫ px ≫ r2 = q ≫ pz ≫ rj) (hn : t ≫ q = s ≫ t2)
    (hI : t2 ≫ pz = pE ≫ rt) (hr : rr = rt ≫ rj) : (t ≫ pj) ≫ px ≫ r2 = s ≫ pE ≫ rr := by
  rw [hr, Category.assoc, hJ, reassoc_of% hn, reassoc_of% hI]

end Tr

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResSec =====
section

/-!
# S4-EtArith-B2 (9) R2a: the unit map `Λ'_X ⟶ resSc (Λ_X)`

Global sections of maps out of the constant sheaf `R_X` (`secOf`, `ofSecU`, `unit_hom_ext`), the unit map
`unitSc φ X : Λ'_X ⟶ resSc (Λ_X)` (`1 ↦ 1`), and the unique lift `liftSc` of maps `Λ'_X ⟶ resSc G` to
`Λ_X ⟶ G` (`unitSc_liftSc`, `unitSc_comp_injective`). No `Ext` here.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) (X : Scheme.{u})

/-- `etId X` is terminal in `X.Etale`. -/
def etTerm (X : Scheme.{u}) : IsTerminal (etId X) :=
  IsTerminal.ofUniqueHom
    (fun V => MorphismProperty.Over.homMk V.hom (Category.comp_id _))
    (fun V m => MorphismProperty.Over.Hom.ext ((Category.comp_id m.left).symm.trans (MorphismProperty.Over.w m)))

section Sec

variable {R : Type u} [CommRing R] {X}

/-- The global section `c(1)` of `c : R_X ⟶ F`. -/
def secOf {F : EtSh R X} (c : unitSh R X ⟶ F) : F.obj.obj (Opposite.op (etId X)) :=
  ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) (etTerm X)).homEquiv _ _ c).hom 1

/-- The map `R_X ⟶ F` of a global section. -/
def ofSecU {F : EtSh R X} (q : F.obj.obj (Opposite.op (etId X))) : unitSh R X ⟶ F :=
  ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) (etTerm X)).homEquiv _ _).symm
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ q))

theorem secOf_ofSecU {F : EtSh R X} (q : F.obj.obj (Opposite.op (etId X))) : secOf (ofSecU q) = q := by
  rw [secOf, ofSecU, Equiv.apply_symm_apply]
  exact one_smul R q

/-- Maps out of `R_X` are determined by their global section. -/
theorem unit_hom_ext {F : EtSh R X} {c₁ c₂ : unitSh R X ⟶ F} (h : secOf c₁ = secOf c₂) : c₁ = c₂ := by
  apply ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) (etTerm X)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  exact LinearMap.ext_ring h

theorem secOf_comp {F G : EtSh R X} (c : unitSh R X ⟶ F) (g : F ⟶ G) :
    secOf (c ≫ g) = (g.hom.app (Opposite.op (etId X))).hom (secOf c) := by
  rw [secOf, Adjunction.homEquiv_naturality_right]
  rfl

end Sec

variable (Λ) in
/-- The global section `1` of `Λ_X`. -/
def oneSec : (unitSh Λ X).obj.obj (Opposite.op (etId X)) := secOf (𝟙 (unitSh Λ X))

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResHG =====
section

/-!
# S4-EtArith-B2 (9) R2b: change of the source after an exact functor (generic)

For an exact functor `F : C ⥤ D` between abelian categories and `u : A' ⟶ F.obj A`,
`extMapU F u Y n : Ext A Y n →+ Ext A' (F.obj Y) n` is `e ↦ mk₀ u ∘ F(e)` (`Ext.mapExactFunctor`).
It is natural in `Y` (`extMapU_comp_mk₀`), and injective in degree 1 when every map `A' ⟶ F.obj Q` lifts
uniquely through `u` (`extMapU_one_injective`; `C` with enough injectives). The `HasExt` instances are
implicit binders, so instances at concrete categories are one term-mode application each.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

universe w w' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Change of the source after an exact functor**: `e ↦ mk₀ u ∘ F(e)`. -/
def extMapU {hC : HasExt.{w} C} {hD : HasExt.{w'} D} {A : C} {A' : D} (u : A' ⟶ F.obj A) (Y : C)
    (n : ℕ) : Ext A Y n →+ Ext A' (F.obj Y) n where
  toFun e := (Ext.mk₀ u).comp (e.mapExactFunctor F) (zero_add n)
  map_zero' := by simp [Ext.mapExactFunctor_zero]
  map_add' a b := by simp [Ext.mapExactFunctor_add, Ext.comp_add]

theorem extMapU_apply {hC : HasExt.{w} C} {hD : HasExt.{w'} D} {A : C} {A' : D} (u : A' ⟶ F.obj A)
    (Y : C) (n : ℕ) (e : Ext A Y n) :
    extMapU F u Y n e = (Ext.mk₀ u).comp (e.mapExactFunctor F) (zero_add n) :=
  rfl

/-- **`extMapU` is natural in the target.** -/
theorem extMapU_comp_mk₀ {hC : HasExt.{w} C} {hD : HasExt.{w'} D} {A : C} {A' : D} (u : A' ⟶ F.obj A)
    {Y Y' : C} (a : Y ⟶ Y') (n : ℕ) (e : Ext A Y n) :
    extMapU F u Y' n (e.comp (Ext.mk₀ a) (add_zero n)) =
      (extMapU F u Y n e).comp (Ext.mk₀ (F.map a)) (add_zero n) := by
  rw [extMapU_apply, extMapU_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero]

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResPH =====
section

/-!
# S4-EtArith-B2 (9) R5-B B1: `pullH` (iso pullback on `H^n`) and `resH`, part A

* `pullRes_gen`: the generic `Ext` chase (four exact functors `RY, P, P', RX` with `α : RY ⋙ P' ≅ P ⋙ RX`,
  units compatible); unit coherence `pullUnit_res` is in `ResPHU`;
* `EwrH f x = f x` for `f : H^n(F) →+ H^n(G)` across a change of rings (pre-checked `acgH` types);
* `resL`: the left side `e^*(res x)` as an `Ext` composite.
Part B (`ResPHR`): `resR` and `pullH_resE`; `ResPH2`: `pullH_res` in coercion form. The split keeps each
declaration small (kb lean_kernel_H_hasext_unfolded: every `H`/`Ext` crossing pays a per-scheme kernel tax).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

section Gen

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C] [EnoughInjectives C]
  {C' : Type u₂} [Category.{v₂} C'] [Abelian C'] [HasExt.{w} C']
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w} D]
  {D' : Type u₄} [Category.{v₄} D'] [Abelian D'] [HasExt.{w} D']
  (RY : C ⥤ C') [RY.Additive] [PreservesFiniteLimits RY] [PreservesFiniteColimits RY]
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  (P' : C' ⥤ D') [P'.Additive] [PreservesFiniteLimits P'] [PreservesFiniteColimits P']
  (RX : D ⥤ D') [RX.Additive] [PreservesFiniteLimits RX] [PreservesFiniteColimits RX]

/-- **Generic `Ext` chase**: change of source along `RY` then `P'` equals change of source along `P`
then `RX`, followed by `α⁻¹`, when the units are compatible (`hu`). -/
theorem pullRes_gen {c : C} {c' : C'} {d : D} {d' : D'} (uY : c' ⟶ RY.obj c) (uX : d' ⟶ RX.obj d)
    (pU : d ⟶ P.obj c) (pU' : d' ⟶ P'.obj c') (α : RY ⋙ P' ≅ P ⋙ RX)
    (γ : P'.obj (RY.obj c) ≅ RX.obj (P.obj c)) (hγ : γ.hom = α.hom.app c)
    (hu : pU' ≫ P'.map uY ≫ γ.hom = uX ≫ RX.map pU) {F : C}
    (β : P'.obj (RY.obj F) ≅ RX.obj (P.obj F)) (hβ : β.hom = α.hom.app F) (n : ℕ) (x : Ext c F n) :
    (Ext.mk₀ pU').comp (((Ext.mk₀ uY).comp (x.mapExactFunctor RY) (zero_add n)).mapExactFunctor P')
        (zero_add n) =
      ((Ext.mk₀ uX).comp (((Ext.mk₀ pU).comp (x.mapExactFunctor P) (zero_add n)).mapExactFunctor RX)
        (zero_add n)).comp (Ext.mk₀ β.symm.hom) (add_zero n) := by
  obtain rfl : β = α.app F := Iso.ext hβ
  obtain rfl : γ = α.app c := Iso.ext hγ
  have hn := RamanujanPetersson.EtLeray.mk₀_comp_mapEF α.symm n x
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, RamanujanPetersson.EtLeray.mapEF_mapEF,
    RamanujanPetersson.EtLeray.mapEF_mapEF, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc,
    Ext.comp_assoc_of_third_deg_zero]
  change _ = (Ext.mk₀ (uX ≫ RX.map pU)).comp
    ((x.mapExactFunctor (P ⋙ RX)).comp (Ext.mk₀ (α.symm.hom.app F)) (add_zero n)) (zero_add n)
  rw [← hn, Ext.mk₀_comp_mk₀_assoc, ← hu]
  congr 2
  simp

end Gen

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

/-- `f a` for `f : H^n(F) →+ H^n(G)` across a change of rings, as a plain function (pre-checked `acgH` types). -/
abbrev EwrH {X1 : Scheme.{u}} {F : EtSh Λ X1} {G : EtSh Λ' X1} {n : ℕ} (f : H Λ F n →+ H Λ' G n)
    (a : H Λ F n) : H Λ' G n :=
  f a

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_P_P4Tr =====
section

/-!
# S4-EtArith-P, part Pa7a (row P4-ARITH): the fibre transport `fibT` and the fibre sheaf identity

For a compactification `c` of `f : X ⟶ B` with a self-`CptIso` `d` (the `F_q`-structure), a Weil sheaf `W` on
`(X, d.eX)` and a `K`-point `s` of `B` with its `σ`-move `s' = movePt s`:

* `trEG d' G n : HEqv (c₁.ext G) (c₂.ext (eX^* G)) n` (`pullH` then `extTrApp`) along any `d' : CptIso c₂ c₁` (S4-EtArith-A `trE`
  for a general `d'`);
* `fibCoef` (`eX'^* (G|X_s) ≅ G|X_{s'}` through `φ`) and **`fibT τ d W s q`**: the fibre transport
  `H^q(P_s, ext_s (G|X_s)) ≃+ H^q(P_{s'}, ext_{s'} (G|X_{s'}))` along the fibre `CptIso` (`itCptIso`);
* `fibSheafId`: S4-EtArith-A `extCube` at the fibre square (first `pullCompIso'` face cancelled).
* `pbcEquivC_eq` (`pbcEquivC` as `Hiso (extFib)` after `pbcEquiv`, `rfl`) and `lhsF` (the left side of P4 as a
  function).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithP

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA

universe u

variable {Λ : Type u} [CommRing Λ]

section TrG

end TrG

section PbcC

end PbcC

section PbcC

end PbcC

section P4

variable {K : Type u} [Field K] [IsSepClosed K] (τ : K ≃+* K) {X B : Scheme.{u}} {f : X ⟶ B} {c : Cpt f}
  (d : CptIso c c) (W : WeilSh Λ d.eX)

/-- **`c.ext W` as a Weil sheaf on `(P, d.eP)`**: `φ = extTr ≫ c.ext φ`. -/
def extW : WeilSh Λ d.eP where
  G := (c.ext Λ).obj W.G
  φ := asIso ((extTr d Λ).hom.app W.G ≫ (c.ext Λ).map W.φ.hom)

end P4

end RamanujanPetersson.EtArithP

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibNat =====
section

/-!
# S4-EtArith-B2 (9) R5a: the fibre transport is natural in Weil maps

For a map of Weil sheaves `a : W ⟶ W'` on `(X, d.eX)`:
* `pullH_natural`, `trEG_natural`: `pullH` and the transport `trEG` along a `CptIso` are natural in the sheaf;
* `coefNat` (generic) and `fibCoef_natural`: the fibre coefficient iso `fibCoef` commutes with `a`;
(`fibT_natural` is in `ResFibT`.)
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.EtMV
  RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

/-- The coefficient composite `(ι₁ G)⁻¹ ≫ ι₂ G ≫ I'(φ)` is natural in maps commuting with `φ`. -/
theorem coefNat {C C' D : Type*} [Category C] [Category C'] [Category D] (I : C ⥤ C') (E : C' ⥤ D)
    (P I' : C ⥤ D) (S : C ⥤ C) (ι₁ : P ≅ I ⋙ E) (ι₂ : P ≅ S ⋙ I') {G G' : C} (φ : S.obj G ≅ G)
    (φ' : S.obj G' ≅ G') (a : G ⟶ G') (h : S.map a ≫ φ'.hom = φ.hom ≫ a) :
    E.map (I.map a) ≫ ((ι₁.app G').symm ≪≫ ι₂.app G' ≪≫ I'.mapIso φ').hom =
      ((ι₁.app G).symm ≪≫ ι₂.app G ≪≫ I'.mapIso φ).hom ≫ I'.map a := by
  have h1 := ι₁.inv.naturality a
  have h2 := ι₂.hom.naturality a
  simp only [Functor.comp_map] at h1 h2
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% h1, reassoc_of% h2, ← I'.map_comp, h, I'.map_comp]

universe u

section TrG

end TrG

section P4

end P4

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResTrE =====
section

/-!
# S4-EtArith-B2 (9) R5-B B4a: `trEG` commutes with `resH`

`fibResIsoG_hom`, `extResApp_hom`, `extTrApp_hom` (unfolding lemmas), `key_gen` (generic), **`trEG_res`**:
`trEG d (res G) (res x) = res (trEG d G x)` up to the comparison isos `extResApp` and `fibResIsoG`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

omit [CommRing Λ'] [CommRing Λ] in
/-- Generic conjugation step (kernel-cheap). -/
theorem key_gen {C C' : Type*} [Category C] [Category C'] (Fu : C' ⥤ C) {A0 B0 : C'} {Cc D E : C}
    (eR : A0 ≅ B0) (P : Fu.obj B0 ≅ Cc) (T : Fu.obj A0 ⟶ D) (S : D ≅ E) (R : Cc ⟶ E)
    (h : T ≫ S.hom = Fu.map eR.hom ≫ P.hom ≫ R) :
    (P.symm.hom ≫ Fu.map eR.symm.hom) ≫ T = R ≫ S.symm.hom := by
  simp only [Iso.symm_hom]
  rw [Iso.eq_comp_inv]
  simp only [Category.assoc]
  rw [h]
  simp

omit [CommRing Λ'] [CommRing Λ] in
theorem Hmap_comp' {R : Type u} [CommRing R] {X : Scheme.{u}} {A B C : EtSh R X} (f : A ⟶ B) (g : B ⟶ C) (n : ℕ)
    (x : H R A n) : Hmap R g n (Hmap R f n x) = Hmap R (f ≫ g) n x := by
  rw [Hmap_apply, Hmap_apply, Hmap_apply, Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]

section TrG

variable {X₂ B₂ X₁ B₁ : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}
  (d : CptIso c₂ c₁)

omit [CommRing Λ'] in
theorem extTrApp_hom (F : EtSh Λ X₁) : (extTrApp d Λ F).hom = (extTr d Λ).hom.app F :=
  rfl

end TrG

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResFibC =====
section

/-!
# S4-EtArith-B2 (10) R5-B B4b: `fibCoef` and `fibT` commute with restriction of scalars

Generic forms `fibCoefG`, `fibTG` (all cells free variables, so the kernel never meets a concrete cell),
`fibCoefG_res`, **`fibTG_res`** (abstract category lemmas `coef_gen`, `tg_gen`), and the two-ring application
wrapper `Ewr` (statements written with `Ewa`/`Ewr` avoid re-checking the `→+`/`≃+` coercion instances on `Ext`
groups in the kernel, about 3-6 s per declaration). The concrete forms are in `ResFibCT`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

/-- `e x` for `e : H^n_Λ(F) →+ H^k_Λ'(G)` (two rings) as a plain function (kernel-cheap at use sites). -/
abbrev Ewr {R R' : Type u} [CommRing R] [CommRing R'] {X1 Y1 : Scheme.{u}} {F : EtSh R X1} {G : EtSh R' Y1}
    {n k : ℕ} (e : H R F n →+ H R' G k) (a : H R F n) : H R' G k :=
  e a

section Gen

variable {X₂ B₂ X₁ B₁ Y : Scheme.{u}} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁} {c₂ : Cpt f₂} {c₁ : Cpt f₁}

/-- Generic fibre coefficient iso `e^* g₁^* G ≅ g₂^* G` (`pullCompIso'` faces, then the Weil structure). -/
def fibCoefG (R : Type u) [CommRing R] (e : X₂ ⟶ X₁) (g₁ : X₁ ⟶ Y) (g₂ : X₂ ⟶ Y) (σ : Y ≅ Y)
    (h : g₂ ≫ σ.hom = e ≫ g₁) (W : WeilSh R σ) : (pull e R).obj ((pull g₁ R).obj W.G) ≅ (pull g₂ R).obj W.G :=
  ((pullCompIso' R e g₁ (g₂ ≫ σ.hom) h).app W.G).symm ≪≫ (pullCompIso' R g₂ σ.hom (g₂ ≫ σ.hom) rfl).app W.G ≪≫
    (pull g₂ R).mapIso W.φ

variable {Λ' Λ : Type u} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ)

omit [CommRing Λ'] [CommRing Λ] in
/-- Abstract coefficient square (kernel-cheap: all cells are variables). -/
theorem coef_gen {C D E Fc : Type*} [Category C] [Category D] [Category E] [Category Fc]
    (Fu : D ⥤ C) (R : E ⥤ C) (Fg : Fc ⥤ E) (RY : Fc ⥤ D) {A Bgf T : C} {sG G : Fc} {sRG : D} {A0 Bgf0 : E}
    (P1' : Bgf ≅ A) (P2' : Bgf ≅ Fu.obj sRG) (pσ : sRG ≅ RY.obj sG) (ph : sG ≅ G)
    (p2 : Fu.obj (RY.obj G) ≅ R.obj (Fg.obj G)) (p2' : Fu.obj (RY.obj sG) ≅ R.obj (Fg.obj sG))
    (pgf : Bgf ≅ R.obj Bgf0) (P1 : Bgf0 ≅ A0) (P2 : Bgf0 ≅ Fg.obj sG) (L : A ⟶ T) (M : T ≅ R.obj A0)
    (H1 : P1'.inv ≫ pgf.hom = L ≫ M.hom ≫ R.map P1.inv)
    (H2 : P2'.hom ≫ Fu.map pσ.hom ≫ p2'.hom = pgf.hom ≫ R.map P2.hom)
    (H3 : Fu.map (RY.map ph.hom) ≫ p2.hom = p2'.hom ≫ R.map (Fg.map ph.hom)) :
    (P1'.symm ≪≫ P2' ≪≫ Fu.mapIso (pσ ≪≫ RY.mapIso ph)).hom ≫ p2.hom =
      L ≫ M.hom ≫ R.map (P1.symm ≪≫ P2 ≪≫ Fg.mapIso ph).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, H3]
  rw [reassoc_of% H2, reassoc_of% H1]

omit [CommRing Λ'] [CommRing Λ] in
/-- Abstract final square of `fibTG_res` (kernel-cheap). -/
theorem tg_gen {C D' : Type*} [Category C] [Category D'] (E' : D' ⥤ C) {A' T B' T0 B0 : D'} {Z1 Z2 : C}
    (pA : T ≅ T0) (pB : B' ≅ B0) (u : T ⟶ A') (L : A' ⟶ T) (hu : u ≫ L = 𝟙 T) (fCR : A' ≅ B') (m : T0 ⟶ B0)
    (hc : fCR.hom ≫ pB.hom = L ≫ pA.hom ≫ m) (e1 : E'.obj T0 ≅ Z1) (e2 : E'.obj B0 ≅ Z2) (M : Z1 ⟶ Z2)
    (hn : E'.map m ≫ e2.hom = e1.hom ≫ M) :
    (E'.mapIso pA ≪≫ e1).symm.hom ≫ (E'.map u ≫ E'.map fCR.hom) = M ≫ (E'.mapIso pB ≪≫ e2).symm.hom := by
  have hc' : fCR.hom = (L ≫ pA.hom ≫ m) ≫ pB.inv := (Iso.eq_comp_inv pB).mpr hc
  simp only [Iso.symm_hom, Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
  rw [← cancel_epi e1.hom, Iso.hom_inv_id_assoc, ← reassoc_of% hn, Iso.hom_inv_id_assoc]
  simp only [← Functor.map_comp]
  congr 1
  rw [hc']
  simp [reassoc_of% hu]

end Gen

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResLvlAr =====
section

/-!
# S4-EtArith-B2 (12) R5-B B5: the level map commutes with the arithmetic Frobenius

**`lvl_arith`**: for a map of Weil sheaves `red : W' ⟶ resW φ W` and a `K`-point `s` over `F_(q^r)`, the level map
`lvl` (R4) commutes with `arithPt` of `rshriekW` on both sides (`compLvl_comm` with `pbcEquivC_arithPt` over both
rings, `fibArith_natural` and `fibArith_res`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits Opposite Abelian

noncomputable section

namespace RamanujanPetersson.EtArithB2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtArithA RamanujanPetersson.EtArithP

universe u

theorem Hmap_id' {R : Type u} [CommRing R] {X : Scheme.{u}} (A : EtSh R X) (n : ℕ) (x : H R A n) :
    Hmap R (𝟙 A) n x = x := by
  rw [Hmap_apply, Abelian.Ext.comp_mk₀_id]

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResTens =====
section

/-!
# S4-EtArith-B2 (9) R6a: the level map after `⊗ Λ` (generic algebra)

For `Λ'`-linear `f : M' → M` into a `Λ`-module (`Algebra Λ' Λ`, `IsScalarTower Λ' Λ M`), the `Λ`-linear
`f.liftBaseChange Λ : Λ ⊗[Λ'] M' → M` (`1 ⊗ x ↦ f x`) is surjective when `f` is (`liftBaseChange_surjective`)
and **bijective when moreover `M' ≅ Λ'^r` and `M ≅ Λ^r` with `Λ` finite** (`liftBaseChange_bijective`).
`semilinearToLinear`: a `φ`-semilinear additive map is `Λ'`-linear for `Module.compHom M φ`.
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtArithB2

variable {Λ' Λ : Type*} [CommRing Λ'] [CommRing Λ] [Algebra Λ' Λ] {M' M : Type*} [AddCommGroup M']
  [Module Λ' M'] [AddCommGroup M] [Module Λ M] [Module Λ' M] [IsScalarTower Λ' Λ M]

theorem liftBaseChange_surjective (f : M' →ₗ[Λ'] M) (hf : Function.Surjective f) :
    Function.Surjective (f.liftBaseChange Λ) := by
  intro m
  obtain ⟨x, rfl⟩ := hf m
  exact ⟨1 ⊗ₜ x, by rw [LinearMap.liftBaseChange_tmul, one_smul]⟩

end RamanujanPetersson.EtArithB2

end

end

-- ===== S4.Def_RP_EtArith_B2_ResTensL =====
section

/-!
# S4-EtArith-B2 (9) R6c: semilinear level maps after `⊗ Λ` (generic algebra)

For a ring map `φ : Λ' →+* Λ` and a `φ`-semilinear additive `g : M' →+ M` (`g (r • y) = φ r • g y`):
* **`tensLvl`**: the `Λ`-linear `Λ ⊗[Λ'] M' →ₗ[Λ] M`, `a ⊗ y ↦ a • g y` (for `φ.toAlgebra`), and
  **`tensLvl_bijective`**: bijective when `g` is surjective, `M' ≅ Λ'^r`, `M ≅ Λ^r`, `Λ` finite;
* **`basisOfSemilinear`**: if moreover `b'` is a `Λ'`-basis of `M'` and `M` has a `Λ`-basis with the same
  index type, then `i ↦ g (b' i)` is a `Λ`-basis of `M` (`basisOfSemilinear_apply`).
-/

set_option autoImplicit false

open TensorProduct

noncomputable section

namespace RamanujanPetersson.EtArithB2

variable {Λ' Λ : Type*} [CommRing Λ'] [CommRing Λ] (φ : Λ' →+* Λ) {M' M : Type*} [AddCommGroup M']
  [Module Λ' M'] [AddCommGroup M] [Module Λ M]

/-- The scalar tower `Λ' → Λ → M` for `φ.toAlgebra` and `Module.compHom M φ`. -/
theorem compHom_isScalarTower :
    letI := φ.toAlgebra; letI := Module.compHom M φ; IsScalarTower Λ' Λ M := by
  let := φ.toAlgebra
  let := Module.compHom M φ
  exact ⟨fun r a m => mul_smul (φ r) a m⟩

/-- A `φ`-semilinear additive map as a `Λ'`-linear map into `Module.compHom M φ`. -/
def semiLin (g : M' →+ M) (hg : ∀ (r : Λ') (y : M'), g (r • y) = φ r • g y) :
    letI := Module.compHom M φ; M' →ₗ[Λ'] M :=
  letI := Module.compHom M φ
  { g with map_smul' := hg }

/-- **The level map after `⊗ Λ`**: `Λ ⊗[Λ'] M' →ₗ[Λ] M`, `a ⊗ y ↦ a • g y`. -/
def tensLvl (g : M' →+ M) (hg : ∀ (r : Λ') (y : M'), g (r • y) = φ r • g y) :
    letI := φ.toAlgebra; Λ ⊗[Λ'] M' →ₗ[Λ] M :=
  letI := φ.toAlgebra
  letI := Module.compHom M φ
  letI := compHom_isScalarTower φ (M := M)
  (semiLin φ g hg).liftBaseChange Λ

end RamanujanPetersson.EtArithB2

end

end


