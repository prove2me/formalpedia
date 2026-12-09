-- Prove2me | Definitions.hex_30.hex_e2.Def_RPLib_FX_Lisse2D_012
-- name    : RPLib_FX_Lisse2D_012
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:42:37.085998+00:00
-- url     : https://prove2.me/theorems/30e2c998-09df-50c2-9ff5-e4333b1c8602
-- title:
--   Artin-Schreier families on the affine plane (étale cohomology), library file 012
-- statement:
--   File 012 of the library for the higher direct images with compact support of Artin-Schreier sheaves on the affine plane: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
--   * `S4.Def_RP_EtOrth_Low1E`: S4-EtOrth, part 3: the LOW1 isomorphism
--   * `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
--   * `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
--   * `S4.Def_RP_Lefschetz_BlockAlg`: S4-Lefschetz, L3d1: the block decomposition of `Λ[Gf]` along right cosets `P x`
--   * `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
--   * `S4.Def_RP_EtOrth_Swap`: S4-EtOrth, part 9: the swap of a product of compactifications
--   * `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
--
--   **Formalization note.** One file of a library, built on Mathlib, for the étale cohomology of Artin-Schreier families: étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`), stalks at geometric points, pushforward with compact support along a compactification (`Cpt`, `Rshriek`) and proper base change; Artin-Schreier sheaves $\mathcal{L}_\psi(f)$ (`Lpsi`); function fields of curves over finite fields (places, Riemann-Roch, zeta functions, divisor class groups, the Jacobian and its group law, Frobenius, isogeny degrees, Kummer theory); étale cohomology of curves with finite coefficients (Hattori-Stallings traces of perfect complexes, the Lefschetz trace formula for Galois covers, the geometric fundamental group, tame inertia, Swan conductors, the Grothendieck-Ogg-Shafarevich Euler characteristic formula, cup product duality); lisse criteria; and the two-parameter family $\mathcal{L}_\psi(T^N + z_0 T + z_1 T^e)$ on $\mathbb{A}^1 \times \mathbb{A}^2$ (`famSh`, `famFn`). It builds on the published étale sheaf, compact support, proper base change, Artin-Schreier and lisse-criteria libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtP1_*`, `RPLib_FX_EtLpsi_*`, `RPLib_FX_EtFinite_*`, `RPLib_FX_EtOrth_*` and others). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, SGA 4 1/2, Sommes trigonométriques (cohomology of the Artin-Schreier sheaves L_psi(f)); N. Katz, Gauss Sums, Kloosterman Sums, and Monodromy Groups, Ann. of Math. Studies 116 (1988), Ch. 2 (Grothendieck-Ogg-Shafarevich formula, Swan conductors); SGA 4, Exposé IX and SGA 5, Exposé X; A. Weil, Courbes algébriques et variétés abéliennes (1948); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Ch. I-II

import Mathlib
import Definitions.hex_c4.hex_fc.Def_RPLib_FX_EtOrth_002
import Definitions.hex_4a.hex_22.Def_RPLib_FX_Lisse2D_007
import Definitions.hex_c4.hex_4c.Def_RPLib_FX_Lisse2D_008
import Definitions.hex_c8.hex_80.Def_RPLib_FX_Lisse2D_009

/-!
# Lisse criteria for étale sheaves on affine space and curves, library file 012

Declarations of the formalization of lisse criteria for étale sheaves of Λ-modules: specialization and
H^0_c vanishing on A^1, sheaves without sections of nowhere dense support (NoThinSec), purity, local
irreducibility of smooth schemes, and the criterion that a sheaf on A^n_K with H^0_c(A^1, φ^* G) = 0 on
every line φ and free closed stalks of one size is lisse (isLisse_of_lines), re-hosted declaration by
declaration from the library modules below, on top of the étale sheaf, compact support and proper base
change libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtPBC_B_TensAdd`: S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct
* `S4.Def_RP_EtOrth_Low1E`: S4-EtOrth, part 3: the LOW1 isomorphism
* `S4.Def_RP_EtPBC_C2_Tow`: S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)
* `S4.Def_RP_EtPBC_B_ProjB`: S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`
* `S4.Def_RP_Lefschetz_BlockAlg`: S4-Lefschetz, L3d1: the block decomposition of `Λ[Gf]` along right cosets `P x`
* `S4.Def_RP_EtOrth_Fib`: S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`
* `S4.Def_RP_EtOrth_Swap`: S4-EtOrth, part 9: the swap of a product of compactifications
* `S4.Def_RP_EtOrth_LineBC`: S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtPBC_B_TensAdd =====
section

/-!
# S4-EtPBC-B, E1: the tensor product of étale sheaves is additive; `H^n` of a binary biproduct

* `stalk_whiskerLeft` / `stalk_whiskerRight`: stalks of whiskerings (the stalk functor is monoidal);
* **instance `MonoidalPreadditive (EtSh Λ X)`** (checked on stalks, `hom_ext_stalk`);
* `tensBiprodIso G A B : G ⊗ (A ⊞ B) ≅ (G ⊗ A) ⊞ (G ⊗ B)`;
* `Hmap_Hmap`, `Hmap_id'`, `Hmap_add'`, `Hmap_zero'`, **`Hbiprod A B n : H^n(A ⊞ B) ≃+ H^n(A) × H^n(B)`**.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

section Tens

end Tens

section Gen

end Gen

section Tens2

end Tens2

section HAdd

variable (Λ : Type u) [CommRing Λ] {X : Scheme.{u}}

theorem Hmap_add' {A B : EtSh Λ X} (f g : A ⟶ B) (n : ℕ) (x : H Λ A n) :
    Hmap Λ (f + g) n x = Hmap Λ f n x + Hmap Λ g n x := by
  rw [Hmap_apply, Hmap_apply, Hmap_apply, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add]

theorem Hmap_zero' {A B : EtSh Λ X} (n : ℕ) (x : H Λ A n) : Hmap Λ (0 : A ⟶ B) n x = 0 := by
  rw [Hmap_apply, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

end HAdd

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_EtOrth_Low1E =====
section

/-!
# S4-EtOrth, part 3: the LOW1 isomorphism

Built from the generic `low1Gen` / `subsingleton_ext_zero_of_iso` (Low1G) in one application each, to keep the
kernel cost low. In the S4-EtLeray D2 setting (`c0 : Cpt f0`, `d : Cpt g`, `X = X0 ×_S Y ⟶ Y`, `H_c(X)` by `c0.prod d`,
  `R^q f_!` by `c0.baseChange g`), if `R^0 f_! F = 0`:
  **`hcLow1Equiv`**: `H^0_c(Y, R¹ f_! F) ≃+ H^1_c(X, F)`;
  `subsingleton_hc0_rshriek_one`: `H^1_c(X, F) = 0 ⟹ H^0_c(Y, R¹ f_! F) = 0`.
-/

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtLeray

universe u

variable {Λ : Type u} [CommRing Λ]

variable {S X0 Y : Scheme.{u}} {f0 : X0 ⟶ S} {g : Y ⟶ S} (c0 : Cpt f0) (d : Cpt g)

/-- `H^1_c(X, F) = 0 ⟹ H^0_c(Y, R¹ f_! F) = 0` (when `R^0 f_! F = 0`). -/
theorem subsingleton_hc0_rshriek_one {K : Type u} [Field K] (gZ : d.Z ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType gZ]
    (hP : ∀ x : d.Z, IsClosed ({x} : Set d.Z) → x ∉ Set.range d.j → PBCGood Λ (prZ c0 d) (geomPtAt x))
    (F : EtSh Λ (pullback f0 g)) (h0 : IsZero (((c0.baseChange g).Rshriek Λ 0).obj F))
    (h1 : Subsingleton ((c0.prod d).Hc Λ Set.univ F 1)) :
    Subsingleton (d.Hc Λ Set.univ (((c0.baseChange g).Rshriek Λ 1).obj F) 0) :=
  (hcLow1Equiv c0 d gZ hP F h0).injective.subsingleton

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtPBC_C2_Tow =====
section

/-! # S4-EtPBC-C2, part 2: tower maps (iterated `P^1`-bundles up to isomorphism)

`IsTower K gS h` for `h : Y ⟶ S`: generated by `qV K gS : P^1_S ⟶ S`, `qV K (h ≫ gS) ≫ h` and precomposition
with isomorphisms. Tower maps are proper, have Noetherian source over a Noetherian `S`, are `PBCGood` at every
`K`-rational geometric point (`IsTower.good`), are stable under base change (`IsTower.baseChange`) and under
composition of towers (`IsTower.comp`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.Z3

section Def

end Def

section Good

end Good

section BC

end BC

section Shapes
variable (K : Type) [Field K]

/-- **Base change of a tower Cpt** is a tower Cpt. -/
theorem isTower_baseChange {S S' X : Scheme.{0}} {gS : S ⟶ Spec (CommRingCat.of K)} {f : X ⟶ S}
    (c : Cpt f) (h : IsTower K gS c.fbar) (g : S' ⟶ S) : IsTower K (g ≫ gS) (c.baseChange g).fbar :=
  h.baseChange g

end Shapes

end RamanujanPetersson.EtPBC.C2

end

end

-- ===== S4.Def_RP_EtPBC_B_ProjB =====
section

/-!
# S4-EtPBC-B, E3: the projection formula on stalks (`P7`), free rank `r + 1`

* `addBiprodIso F A B : F.obj (A ⊞ B) ≅ F.obj A ⊞ F.obj B` for an additive functor `F`;
* `hcBiprod`: `H^q_c(G ⊞ G') ≃+ H^q_c(G) × H^q_c(G')`;
* `unitPow Λ Y r = Λ ⊞ (Λ ⊞ ... )` (`r + 1` copies), `hcTensUnitPow`: `H^q_c(G ⊗ f'^* Λ^{r+1}) ≃+ H^q_c(G)^{r+1}`;
* `fibTensIsoGen`: `ι_X^*(F ⊗ f^* K) ≅ ι_X^* F ⊗ f_s^* K'` for `s^* K ≅ K'`;
* **`proj_stalk`**: for `s^* K ≅ Λ^{r+1}`: `(R^q f_!(F ⊗ f^* K))_s ≃+ ((R^q f_! F)_s)^{r+1}`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.EtPBC

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.EtMV

universe u

section Gen

end Gen

section HcAdd

variable (Λ : Type u) [CommRing Λ] {Y B' : Scheme.{u}} {f' : Y ⟶ B'} (c' : Cpt f')

/-- `H^q_c(G ⊗ f'^* Λ) ≃+ H^q_c(G)`. -/
def hcTensUnit (G : EtSh Λ Y) (q : ℕ) :
    c'.Hc Λ Set.univ (G ⊗ (pull f' Λ).obj (unitSh Λ B')) q ≃+ c'.Hc Λ Set.univ G q :=
  hcIso Λ c' (whiskerLeftIso G (pullUnit Λ f').symm ≪≫ ρ_ G) q

end HcAdd

section Proj

variable {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B) (Λ : Type u) [CommRing Λ]

/-- On the fibre: `ι_X^*(F ⊗ f^* K) ≅ ι_X^* F ⊗ f_s^* K'` when `s^* K ≅ K'`. -/
def fibTensIsoGen (F : EtSh Λ X) (K : EtSh Λ B) {K' : EtSh Λ (Spec (CommRingCat.of s.Ω))}
    (e : (pull s.pt Λ).obj K ≅ K') :
    (pull (cptιX c s) Λ).obj (F ⊗ (pull f Λ).obj K) ≅
      (pull (cptιX c s) Λ).obj F ⊗ (pull (cptfs c s) Λ).obj K' :=
  pullTensIsoGen Λ (cptιX c s) F ((pull f Λ).obj K) ≪≫
    whiskerLeftIso ((pull (cptιX c s) Λ).obj F)
      (((pullCompIso Λ (cptιX c s) f).app K).symm ≪≫ (pullCongr Λ (cptιX_comp c s)).app K ≪≫
        (pullCompIso Λ (cptfs c s) s.pt).app K ≪≫ (pull (cptfs c s) Λ).mapIso e)

end Proj

end RamanujanPetersson.EtPBC

end

end

-- ===== S4.Def_RP_Lefschetz_BlockAlg =====
section

/-!
# S4-Lefschetz, L3d1: the block decomposition of `Λ[Gf]` along right cosets `P x`

Pure algebra. For a subgroup `P` of a group `Gf`, the blocks are the right cosets `P x`
(`Blk P`, the quotient by `QuotientGroup.rightRel P`), and `eB P ω` is the coefficient projection of
`Λ[Gf]` onto the block `ω`.
* `sum_eB`, `eB_mul`: the `eB P ω` are orthogonal idempotents summing to `1`;
* `eB_left`: left multiplication by `single p 1`, `p ∈ P`, commutes with every `eB P ω`;
* `blkShift`, `eB_shift`: for `u` normalizing `P`, `F ↦ single u 1 * F * single v 1` maps block `ω`
  to block `blkShift P u v hu ω` (the block of `u x v`);
* `blkShift_fixed_iff`: the block of `a` is fixed iff `u * a * v * a⁻¹ ∈ P`.
-/

set_option autoImplicit false

universe u

namespace RamanujanPetersson
namespace Lefschetz

open MonoidAlgebra

section BlockAlg

variable {Λ : Type*} [CommRing Λ] {Gf : Type u} [Group Gf] (P : Subgroup Gf)

theorem blk_eq_iff {x y : Gf} : blk P x = blk P y ↔ y * x⁻¹ ∈ P := by
  unfold blk
  exact Quotient.eq.trans QuotientGroup.rightRel_apply

theorem blk_mul_left {p : Gf} (hp : p ∈ P) (x : Gf) : blk P (p * x) = blk P x := by
  rw [blk_eq_iff, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  exact P.inv_mem hp

open Classical in
/-- The projection of `Λ[Gf]` onto the coefficients in block `ω`. -/
noncomputable def eB (ω : Blk P) : MonoidAlgebra Λ Gf →ₗ[Λ] MonoidAlgebra Λ Gf where
  toFun F := ofCoeff (F.coeff.filter fun x => blk P x = ω)
  map_add' F F' := by
    show ofCoeff ((F + F').coeff.filter _) = ofCoeff (F.coeff.filter _) + ofCoeff (F'.coeff.filter _)
    rw [coeff_add, Finsupp.filter_add, ofCoeff_add]
  map_smul' c F := by
    show ofCoeff ((c • F).coeff.filter _) = c • ofCoeff (F.coeff.filter _)
    rw [coeff_smul, Finsupp.filter_smul, ofCoeff_smul]

open Classical in
theorem coeff_eB (ω : Blk P) (F : MonoidAlgebra Λ Gf) (x : Gf) :
    (eB P ω F).coeff x = if blk P x = ω then F.coeff x else 0 := rfl

theorem coeff_eB_of_eq {ω : Blk P} {x : Gf} (h : blk P x = ω) (F : MonoidAlgebra Λ Gf) :
    (eB P ω F).coeff x = F.coeff x := by
  rw [coeff_eB, if_pos h]

theorem coeff_eB_of_ne {ω : Blk P} {x : Gf} (h : blk P x ≠ ω) (F : MonoidAlgebra Λ Gf) :
    (eB P ω F).coeff x = 0 := by
  rw [coeff_eB, if_neg h]

/-- For `u` normalizing `P`, the permutation of blocks `P x ↦ P (u x v)`. -/
def blkShift (u v : Gf) (hu : u ∈ Subgroup.normalizer (P : Set Gf)) : Blk P ≃ Blk P :=
  Quotient.congr ((Equiv.mulLeft u).trans (Equiv.mulRight v)) fun a b => by
    show QuotientGroup.rightRel P a b ↔ QuotientGroup.rightRel P (u * a * v) (u * b * v)
    have e : u * b * v * (u * a * v)⁻¹ = u * (b * a⁻¹) * u⁻¹ := by group
    have hn := Subgroup.mem_normalizer_iff.1 hu (b * a⁻¹)
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, e]
    exact hn

theorem blkShift_blk (u v : Gf) (hu : u ∈ Subgroup.normalizer (P : Set Gf)) (x : Gf) :
    blkShift P u v hu (blk P x) = blk P (u * x * v) := rfl

theorem blkShift_fixed_iff (u v : Gf) (hu : u ∈ Subgroup.normalizer (P : Set Gf)) (a : Gf) :
    blkShift P u v hu (blk P a) = blk P a ↔ u * a * v * a⁻¹ ∈ P := by
  have e : (a * (u * a * v)⁻¹)⁻¹ = u * a * v * a⁻¹ := by group
  rw [blkShift_blk, blk_eq_iff, ← P.inv_mem_iff (x := a * (u * a * v)⁻¹), e]

end BlockAlg

end Lefschetz
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtOrth_Fib =====
section

/-!
# S4-EtOrth, part 4: fibrewise vanishing for `A^1_S ⟶ S`

`S` noetherian, locally of finite type over `K` (algebraically closed), `A^1_S = A^1_K ×_K S` with the
compactification `A1.cptOver K gS`.
* `fibSec K gS s : A^1_K ⟶ A^1_S`, the fibre at a `K`-rational geometric point `s` (through `fibA1Iso`);
  `fibSec_fst : fibSec ≫ pr_1 = 𝟙`, `fibSec_snd : fibSec ≫ pr_2 = (_ ⟶ Spec Ω) ≫ s.pt`;
* **`isZero_rshriek_A1_of_fib`**: if `H^q_c(A^1_K, fibSec^* F) = 0` at every `K`-rational `s`, then `R^q pr_! F = 0`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C2

section Sec

variable (K : Type) [Field K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K)) (s : GeomPt S)
  [IsIso (s.pt ≫ gS)]

theorem fibSec_snd : fibSec K gS s ≫ pullback.snd (A1.toSpecK K) gS =
    ((fibA1Iso K gS s).eX.inv ≫ cptfs (A1.cptOver K gS) s) ≫ s.pt := by
  rw [fibSec, Category.assoc, Category.assoc, cptιX_comp]

end Sec

section Van

end Van

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_Swap =====
section

/-!
# S4-EtOrth, part 9: the swap of a product of compactifications

For `c₁ : Cpt f₁`, `c₂ : Cpt f₂` over the same base, **`prodSwap c₁ c₂ : CptIso (c₁.prod c₂) (c₂.prod c₁)`** (all four
isomorphisms are `pullbackSymmetry` / `Iso.refl`), and with S4-EtPBC-C2 `hcTr`:
* **`hcSwap c₁ c₂ Λ F n : H^n_c(X₂ ×_B X₁, F) ≃+ H^n_c(X₁ ×_B X₂, swap^* F)`**;
* `subsingleton_hc_swap`: vanishing transports along the swap (generic, so the kernel checks it once).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1
  RamanujanPetersson.EtPBC.C2

universe u

variable {B X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ B} {f₂ : X₂ ⟶ B} (c₁ : Cpt f₁) (c₂ : Cpt f₂)

variable (Λ : Type u) [CommRing Λ]

/-- **`H^n_c` along the swap**: `H^n_c(X₂ ×_B X₁, F) ≃+ H^n_c(X₁ ×_B X₂, swap^* F)`. -/
def hcSwap (F : EtSh Λ (pullback f₂ f₁)) (n : ℕ) :
    (c₂.prod c₁).Hc Λ Set.univ F n ≃+
      (c₁.prod c₂).Hc Λ Set.univ ((pull (pullbackSymmetry f₁ f₂).hom Λ).obj F) n :=
  hcTr (prodSwap c₁ c₂) Λ F n

end RamanujanPetersson.EtOrth

end

end

-- ===== S4.Def_RP_EtOrth_LineBC =====
section

/-!
# S4-EtOrth, part 26 (named instances): FOV-LINE along a line `g : A¹_s ⟶ S`

* `bcbcIso`: the iterated base change `(c ×_B S) ×_S Y` and `c ×_B Y` are isomorphic compactification data;
* **`lineBcIso`**: for a family `F` on `A¹_T × S` and a line `g : A¹_s ⟶ S` over `K`,
  `g^* R^q pr_! F ≅ R^q pr_! ((1 × g)^* F)` (S4-EtPBC-C3 `bcIsoBC` + `cptTr` along `bcbcIso`);
* `hcIsoOfIso`: `H^n_c` along an isomorphism of sheaves;
* **`fovLine_bc`**: `H⁰_c(A¹_s, g^* R¹ pr_! F) = 0` whenever `(1 × g)^* F ≅ L_ψ(P(T) + s·l(T)) ⊗ pr_T^* M`
  (FOV-LINE for `lineSh`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtOrth

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2 RamanujanPetersson.EtPBC.C3

universe u

section BcBc

variable {X B S Y : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (g : S ⟶ B)

set_option backward.isDefEq.respectTransparency false in
theorem bc_i_fbar : (c.baseChange g).i ≫ (c.baseChange g).fbar = pullback.snd (c.i ≫ c.fbar) g :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

end BcBc

/-- `H^n_c` along an isomorphism of sheaves. -/
def hcIsoOfIso (Λ : Type u) [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) {F G : EtSh Λ X}
    (e : F ≅ G) (n : ℕ) : c.Hc Λ Set.univ F n ≃+ c.Hc Λ Set.univ G n :=
  Hiso Λ ((c.ext Λ).mapIso (cutUnivIso F ≪≫ e ≪≫ (cutUnivIso G).symm)) n

section Line

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS] (g : A1 K ⟶ S) [LocallyOfFiniteType (g ≫ gS)]

theorem isTower_bcA1 : IsTower K gS ((A1.cpt K).baseChange gS).fbar := by
  have h := isTower_baseChange K (A1.cpt K) (isTower_A1 K) gS
  rwa [Category.comp_id] at h

end Line

end RamanujanPetersson.EtOrth

end

end


