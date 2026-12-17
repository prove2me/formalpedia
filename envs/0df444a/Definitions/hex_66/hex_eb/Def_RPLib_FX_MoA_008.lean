-- Prove2me | Definitions.hex_66.hex_eb.Def_RPLib_FX_MoA_008
-- name    : RPLib_FX_MoA_008
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-17T04:19:35.957106+00:00
-- url     : https://prove2.me/theorems/66ebe40b-d14e-5742-a69c-ec121c1c56d7
-- title:
--   Katz's fourth-moment reduction, library file 008
-- statement:
--   File 008 of the library for Katz's fourth-moment reduction: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtLin_LerL`: S4-EtLin, LerL: the generic Leray maps are `Λ`-linear
--   * `S4.Def_RP_EtLin_GenB`: S4-EtLin, GenB: generic scalar compatibility of the comparison composites
--   * `S4.Def_RP_MomentA_Bc`: S4-MomentA, file 3: base change of a family sheaf along `S ⟶ S₀`
--   * `S4.Def_RP_MomentA_Bcr`: S4-MomentA, file 4: base change of `R^q pr_!` of a family sheaf
--   * `S4.Def_RP_MomentA_Sw`: S4-MomentA, file 1: towers of affine lines over a compactified base, and their swap
--   * `S4.Def_RP_MomentA_Tow`: S4-MomentA, file 7: the tower `ovX d k` is noetherian of locally finite type
--   * `S4.Def_RP_MomentA_Fre`: S4-MomentA, file 8: free closed stalks of tensor products and of a family sheaf
--   * `S4.Def_RP_MomentA_Ovw`: S4-MomentA, file 9: the coefficient sheaf `ovW` of the tower
--   * `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
--   * `S4.Def_RP_MomentA_Tot`: S4-MomentA, file 14: the coefficient sheaf of the tower in `L_ψ(total) ⊗ (outside)` form
--   * `S4.Def_RP_MomentA_Thf`: S4-MomentA, file 15: the total function in the coordinates of `A² × A^k`
--   * `S4.Def_RP_MomentA_Ext`: S4-MomentA, file 17: the outside coefficients come from `A^k`
--   * `S4.Def_RP_MomentA_Csh`: S4-MomentA, file 20: the coefficient sheaf of the tower on `A² × A^k`
--   * `S4.Def_RP_MomentA_Orth`: S4-MomentA, file 23: the second Leray and Fourier orthogonality on the top floor
--
--   **Formalization note.** One file of a library formalizing Katz's reduction of the fourth moment of his auxiliary sheaf (`momentIso`): for a lisse sheaf $\mathcal F$ on $\mathbb A^1$ over $\overline{\mathbb F}_q$ and $\mathcal G = R^1 \mathrm{pr}_!(\mathrm{pr}_T^*\mathcal F \otimes \mathcal L_\psi(T^N + aT + bT^e))$ on $\mathbb A^2$ (and $\overline{\mathcal G}$ the same with $\mathcal F^\vee$ and $-\psi$), $H^n_c(\mathbb A^2, \mathcal G \otimes \mathcal G \otimes \overline{\mathcal G} \otimes \overline{\mathcal G})$ is isomorphic to $H^n_c(\mathbb A^4, i_* i^* W)$ for the subvariety $V : T_0 + T_1 = T_2 + T_3, T_0^e + T_1^e = T_2^e + T_3^e$ of $\mathbb A^4$, by four Leray steps along $\mathbb A^6 \to \mathbb A^2$, a second Leray step along $\mathbb A^6 \to \mathbb A^4$ and Fourier orthogonality. It builds on the published libraries `RPLib_FX_Lisse2D_*`, `RPLib_FX_EtPBC*`, `RPLib_FX_EtP1_*`, `RPLib_FX_FourC_*`, `RPLib_FX_RkF_*` and related files. The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   N. M. Katz, L-functions and monodromy: four lectures on Weil II, Adv. Math. 160 (2001), 81-132 (the fourth moment, pp. 29-32); P. Deligne, Cohomologie etale (SGA 4 1/2), Sommes trig.; P. Deligne, La conjecture de Weil II, Publ. Math. IHES 52 (1980); A. Grothendieck et al., Cohomologie l-adique et fonctions L (SGA 5)

import Mathlib
import Definitions.hex_aa.hex_73.Def_RPLib_FX_EtCupB_002
import Definitions.hex_d8.hex_f2.Def_RPLib_FX_FourB_001
import Definitions.hex_0c.hex_fc.Def_RPLib_FX_FourB_003

/-!
# Katz's fourth-moment reduction, library file 008

Declarations of the formalization of Katz's reduction of the fourth moment of the auxiliary sheaf G on the
affine plane (momentIso): H^n_c(A^2, G (x) G (x) Gbar (x) Gbar) is isomorphic to H^n_c(A^4, i_* i^* W) for the
subvariety V of A^4, by four Leray steps along A^6 -> A^2, a second Leray step along A^6 -> A^4 and Fourier
orthogonality, re-hosted declaration by declaration from the library modules below, on top of the published
libraries RPLib_FX_Lisse2D_*, RPLib_FX_EtPBC*_*, RPLib_FX_FourC_*, RPLib_FX_RkF_* and related files. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtLin_LerL`: S4-EtLin, LerL: the generic Leray maps are `Λ`-linear
* `S4.Def_RP_EtLin_GenB`: S4-EtLin, GenB: generic scalar compatibility of the comparison composites
* `S4.Def_RP_MomentA_Bc`: S4-MomentA, file 3: base change of a family sheaf along `S ⟶ S₀`
* `S4.Def_RP_MomentA_Bcr`: S4-MomentA, file 4: base change of `R^q pr_!` of a family sheaf
* `S4.Def_RP_MomentA_Sw`: S4-MomentA, file 1: towers of affine lines over a compactified base, and their swap
* `S4.Def_RP_MomentA_Tow`: S4-MomentA, file 7: the tower `ovX d k` is noetherian of locally finite type
* `S4.Def_RP_MomentA_Fre`: S4-MomentA, file 8: free closed stalks of tensor products and of a family sheaf
* `S4.Def_RP_MomentA_Ovw`: S4-MomentA, file 9: the coefficient sheaf `ovW` of the tower
* `S4.Def_RP_MomentA_Rws`: S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`
* `S4.Def_RP_MomentA_Tot`: S4-MomentA, file 14: the coefficient sheaf of the tower in `L_ψ(total) ⊗ (outside)` form
* `S4.Def_RP_MomentA_Thf`: S4-MomentA, file 15: the total function in the coordinates of `A² × A^k`
* `S4.Def_RP_MomentA_Ext`: S4-MomentA, file 17: the outside coefficients come from `A^k`
* `S4.Def_RP_MomentA_Csh`: S4-MomentA, file 20: the coefficient sheaf of the tower on `A² × A^k`
* `S4.Def_RP_MomentA_Orth`: S4-MomentA, file 23: the second Leray and Fourier orthogonality on the top floor
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtLin_LerL =====
section

/-!
# S4-EtLin, LerL: the generic Leray maps are `Λ`-linear

For `L ⊣ R` (`L : D ⥤ C` exact, `R : C ⥤ D`) between `Λ`-linear abelian categories, `HasExt` as in S4-EtLeray:
* `edge_smul`, `edgeL` (`L` linear), `edgeEquivL`;
* `lerayRowEquiv_smul` (from `lerayRowEquiv_nat` at `r • 𝟙 N` and `EtLin.rightDerived_linear`), `lerayRowEquivL`
  (`R` linear).
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtLeray

universe w v u v' u'

variable {Λ : Type*} [Ring Λ]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear Λ C]
variable {D : Type u'} [Category.{v'} D] [Abelian D] [Linear Λ D]
variable [HasExt.{w} C] [HasExt.{w} D]
variable {L : D ⥤ C} {R : C ⥤ D} (adj : L ⊣ R)
variable [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

section Edge

end Edge

section Row

variable [R.Additive] [PreservesFiniteLimits R] [EnoughInjectives C] [R.Linear Λ] (A : D)

theorem lerayRowEquiv_smul (i : ℕ) (N : C) (hN : ∀ q : ℕ, q ≠ i → IsZero ((R.rightDerived q).obj N)) (m : ℕ)
    (r : Λ) (x : Ext A ((R.rightDerived i).obj N) m) :
    lerayRowEquiv adj A i N hN m (r • x) = r • lerayRowEquiv adj A i N hN m x := by
  have h := lerayRowEquiv_nat adj A i (r • 𝟙 N) hN hN m x
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, ← Ext.smul_eq_comp_mk₀, ← Ext.smul_eq_comp_mk₀] at h
  exact h

end Row

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_EtLin_GenB =====
section

/-!
# S4-EtLin, GenB: generic scalar compatibility of the comparison composites

Proved once over abstract categories, with the `HasExt` instances as implicit binders (so that a concrete
instantiation carries exactly the instance terms of its expected type; kernel cost, see
`scratch/kb/kernel_tax_raw_hasext.md`):
* `adjIso_smul` (`extAdjEquiv.symm ≫ extIsoLeft`, the shape of `closedH`), `lerayIso_smul`
  (`lerayRowEquiv ≫ extIsoLeft`, the shape of `lerayPushEquiv`), `edgeIso_smul` (`edgeEquiv ≫ extIsoLeft`, the
  shape of `acyclicPushEquiv`), `postcomp_smul`;
* `AddEquiv.trans_smul'`, `AddEquiv.symm_smul'`: scalar compatibility passes to composites and inverses.
-/

set_option autoImplicit false

open CategoryTheory Limits Abelian

noncomputable section

namespace RamanujanPetersson.EtLin

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe w v u v' u'

section Mod

end Mod

section Gen

end Gen

section Adj

end Adj

section Ler

variable {R : Type*} [Ring R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear R D] {hC : HasExt.{w} C} {hD : HasExt.{w} D}
  {L : D ⥤ C} {G : C ⥤ D} (adj : L ⊣ G) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

theorem lerayIso_smul [G.Additive] [PreservesFiniteLimits G] [EnoughInjectives C] [G.Linear R] (A : D) {A₀ : C}
    (e : A₀ ≅ L.obj A) (i : ℕ) (N : C) (hN : ∀ q : ℕ, q ≠ i → IsZero ((G.rightDerived q).obj N)) (m : ℕ)
    (r : R) (x : Ext A ((G.rightDerived i).obj N) m) :
    ((lerayRowEquiv adj A i N hN m).trans (extIsoLeft e N (m + i))) (r • x) =
      r • ((lerayRowEquiv adj A i N hN m).trans (extIsoLeft e N (m + i))) x :=
  trans_smul' _ _ (lerayRowEquiv_smul adj A i N hN m) (extIsoLeft_smul e N (m + i)) r x

end Ler

end RamanujanPetersson.EtLin

end

end

-- ===== S4.Def_RP_MomentA_Bc =====
section

/-!
# S4-MomentA, file 3: base change of a family sheaf along `S ⟶ S₀`

For `g : S ⟶ S₀` over `Spec K` (`hg : g ≫ gS₀ = gS`):
* `bcM`: the induced map `A¹ × S ⟶ A¹ × S₀`, with its coordinates `bcM_fst`, `bcM_snd`;
* **`bcFamIso`**: `bcM^* (L_ψ(Fn) ⊗ pr_T^*M) ≅ L_ψ(bcM^♯ Fn) ⊗ pr_T^*M`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth

section Map

variable (K : Type) [Field K] {S S₀ : Scheme.{0}} (gS₀ : S₀ ⟶ Spec (CommRingCat.of K))
  (gS : S ⟶ Spec (CommRingCat.of K)) (g : S ⟶ S₀) (hg : g ≫ gS₀ = gS)

/-- **`A¹ × S ⟶ A¹ × S₀`** induced by `g : S ⟶ S₀` over `Spec K`. -/
def bcM : pullback (A1.toSpecK K) gS ⟶ pullback (A1.toSpecK K) gS₀ :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
    (by rw [Category.assoc, hg, pullback.condition])

@[reassoc]
theorem bcM_fst : bcM K gS₀ gS g hg ≫ pullback.fst (A1.toSpecK K) gS₀ =
    pullback.fst (A1.toSpecK K) gS :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem bcM_snd : bcM K gS₀ gS g hg ≫ pullback.snd (A1.toSpecK K) gS₀ =
    pullback.snd (A1.toSpecK K) gS ≫ g :=
  pullback.lift_snd _ _ _

/-- `bcM` is a map over `Spec K`. -/
theorem bcM_toSpecK : bcM K gS₀ gS g hg ≫ (pullback.snd (A1.toSpecK K) gS₀ ≫ gS₀) =
    pullback.snd (A1.toSpecK K) gS ≫ gS := by
  rw [← Category.assoc, bcM_snd, Category.assoc, hg]

end Map

section Fam

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) {S S₀ : Scheme.{0}}
  [IsNoetherian S] [IsNoetherian S₀] (gS₀ : S₀ ⟶ Spec (CommRingCat.of K))
  (gS : S ⟶ Spec (CommRingCat.of K)) (g : S ⟶ S₀) (hg : g ≫ gS₀ = gS)

omit [Fintype Fq] [IsAlgClosed K] [Algebra.IsAlgebraic Fq K] [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsNoetherian S₀] in
/-- `bcM` respects the structure morphism `Fq →+* Γ(A¹ × S, ⊤)`. -/
theorem bcM_ι : (bcM K gS₀ gS g hg).appTop.hom.comp (ιP Fq K gS₀) = ιP Fq K gS := by
  rw [ιP, ιOf_comp, bcM_toSpecK]

/-- **Base change of a family sheaf**: `bcM^* (L_ψ(Fn) ⊗ pr_T^*M) ≅ L_ψ(bcM^♯ Fn) ⊗ pr_T^*M`. -/
def bcFamIso (Fn : Γ(pullback (A1.toSpecK K) gS₀, ⊤)) (M : EtSh Λ (A1 K)) :
    (pull (bcM K gS₀ gS g hg) Λ).obj (famSh Fq K Λ ψ gS₀ Fn M) ≅
      famSh Fq K Λ ψ gS ((bcM K gS₀ gS g hg).appTop.hom Fn) M :=
  pullTensIsoGen Λ (bcM K gS₀ gS g hg) _ _ ≪≫
    tensorIso
      (pullLpsiIso Fq Λ ψ (bcM K gS₀ gS g hg) (ιP Fq K gS₀) Fn ≪≫
        lpsiCongr Fq Λ ψ (bcM_ι Fq K gS₀ gS g hg) rfl)
      (((pullCompIso Λ (bcM K gS₀ gS g hg) (pullback.fst (A1.toSpecK K) gS₀)).app M).symm ≪≫
        (pullCongr Λ (bcM_fst K gS₀ gS g hg)).app M)

end Fam

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Bcr =====
section

/-!
# S4-MomentA, file 4: base change of `R^q pr_!` of a family sheaf

With `hg : g ≫ gS₀ = gS` (so `g : S ⟶ S₀` over `Spec K`):
* `bcM_eq`: `bcM` is `FourierA.bcMap`;
* **`bcFamRIso`**: `g^* R^q pr_!(L_ψ(Fn) ⊗ pr_T^*M) ≅ R^q pr_!(L_ψ(bcM^♯ Fn) ⊗ pr_T^*M)`;
* **`isZero_bcFam`**: the rows that vanish over `S₀` vanish over `S`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth

section Bcr

variable (K : Type) [Field K] [IsAlgClosed K] {S S₀ : Scheme.{0}}
  (gS₀ : S₀ ⟶ Spec (CommRingCat.of K)) (g : S ⟶ S₀)

omit [IsAlgClosed K] in
/-- `bcM` over `g ≫ gS₀` is `FourierA.bcMap`. -/
theorem bcM_eq : bcM K gS₀ (g ≫ gS₀) g rfl = FourierA.bcMap K gS₀ g := by
  apply pullback.hom_ext
  · rw [bcM_fst, FourierA.bcMap_fst]
  · rw [bcM_snd, FourierA.bcMap_snd]

end Bcr

section BcrIso

end BcrIso

section Fam

end Fam

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Sw =====
section

/-!
# S4-MomentA, file 1: towers of affine lines over a compactified base, and their swap

For `d : Cpt gS` (a compactification of `gS : S ⟶ Spec K`) the tower `ovX d k = A¹ ×_K (A¹ ×_K (⋯ ×_K S))` with its
structure map `ovf d k` and compactification `ovCpt d k` (`ovData`, the pattern of `AnData`).
* `pb12`, **`prodSwap12 c0 c d : CptIso (c0.prod (c.prod d)) (c.prod (c0.prod d))`**;
* `prodPt d : CptIso (d.prod (Cpt.ofProper (𝟙 _))) d`;
* **`thD d k : CptIso (d.prod (An.cpt K k)) (ovCpt d k)`** over `𝟙`: `S ×_K A^k ≅ A^1 ×_K ⋯ ×_K S`, with the coordinate
  rules `th_zero`, `th_fst` (first coordinate), `th_snd` (recursion).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtArithA

universe u

section Swap

end Swap

section Cpts

/-- The composite of compactification isomorphisms. -/
def isoTrans {X₃ B₃ X₂ B₂ X₁ B₁ : Scheme.{u}} {f₃ : X₃ ⟶ B₃} {f₂ : X₂ ⟶ B₂} {f₁ : X₁ ⟶ B₁}
    {c₃ : Cpt f₃} {c₂ : Cpt f₂} {c₁ : Cpt f₁} (d' : CptIso c₃ c₂) (d : CptIso c₂ c₁) : CptIso c₃ c₁ where
  eX := d'.eX ≪≫ d.eX
  eB := d'.eB ≪≫ d.eB
  eZ := d'.eZ ≪≫ d.eZ
  eP := d'.eP ≪≫ d.eP
  hj := by rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, d'.hj, Category.assoc, d.hj, Category.assoc]
  hi := by rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, d'.hi, Category.assoc, d.hi, Category.assoc]
  hf := by rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, d'.hf, Category.assoc, d.hf, Category.assoc]

/-- The identity of a compactification. -/
def isoRefl {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) : CptIso c c where
  eX := Iso.refl _
  eB := Iso.refl _
  eZ := Iso.refl _
  eP := Iso.refl _
  hj := by simp
  hi := by simp
  hf := by simp

end Cpts

section ProdX

variable {X B X' B' X₂ X₂' : Scheme.{u}} {f : X ⟶ B} {f' : X' ⟶ B'} {f₂ : X₂ ⟶ B} {f₂' : X₂' ⟶ B'}
  {c : Cpt f} {c' : Cpt f'} {c₂ : Cpt f₂} {c₂' : Cpt f₂'} (D : CptIso c c') (D₂ : CptIso c₂ c₂')
  (hB : D.eB = D₂.eB)

theorem cptIsoProd_eX_fst : (cptIsoProd D D₂ hB).eX.hom ≫ pullback.fst f' f₂' = pullback.fst f f₂ ≫ D.eX.hom :=
  pullback.lift_fst _ _ _

theorem cptIsoProd_eX_snd : (cptIsoProd D D₂ hB).eX.hom ≫ pullback.snd f' f₂' = pullback.snd f f₂ ≫ D₂.eX.hom :=
  pullback.lift_snd _ _ _

end ProdX

section Tower

variable {K : Type u} [Field K] {S : Scheme.{u}} {gS : S ⟶ Spec (CommRingCat.of K)} (d : Cpt gS)

/-- The tower of affine lines over `S`: the scheme, its structure map and its compactification. -/
def ovData : ℕ → Σ X : Scheme.{u}, Σ f : X ⟶ Spec (CommRingCat.of K), Cpt f
  | 0 => ⟨S, gS, d⟩
  | k + 1 => ⟨pullback (A1.toSpecK K) (ovData k).2.1, pullback.snd _ _ ≫ (ovData k).2.1,
      (A1.cpt K).prod (ovData k).2.2⟩

/-- `A¹ ×_K (⋯ ×_K (A¹ ×_K S))` with `k` factors `A¹`. -/
abbrev ovX (k : ℕ) : Scheme.{u} := (ovData d k).1

/-- The structure map of `ovX d k`. -/
abbrev ovf (k : ℕ) : ovX d k ⟶ Spec (CommRingCat.of K) := (ovData d k).2.1

/-- The compactification of `ovX d k`. -/
abbrev ovCpt (k : ℕ) : Cpt (ovf d k) := (ovData d k).2.2

/-- The projection to the base `S`. -/
def ovP : (k : ℕ) → (ovX d k ⟶ S)
  | 0 => 𝟙 S
  | k + 1 => pullback.snd (A1.toSpecK K) (ovf d k) ≫ ovP k

theorem ovP_zero : ovP d 0 = 𝟙 S := rfl

theorem ovP_succ (k : ℕ) : ovP d (k + 1) = pullback.snd (A1.toSpecK K) (ovf d k) ≫ ovP d k := rfl

theorem ovP_comp : (k : ℕ) → ovP d k ≫ gS = ovf d k
  | 0 => Category.id_comp gS
  | k + 1 => (Category.assoc _ _ _).trans (congrArg (pullback.snd (A1.toSpecK K) (ovf d k) ≫ ·) (ovP_comp k))

end Tower

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Tow =====
section

/-!
# S4-MomentA, file 7: the tower `ovX d k` is noetherian of locally finite type

The two induction statements every Leray step along the tower needs (templates:
`EtPBC.an_noeth_loft`, `EtLeray.anZ_noeth_loft`):
* **`ov_noeth_loft`**: `IsNoetherian (ovX d k)` and `LocallyOfFiniteType (ovf d k)`;
* **`ovZ_noeth_loft`**: `IsNoetherian (ovCpt d k).Z` and `LocallyOfFiniteType ((ovCpt d k).i ≫ (ovCpt d k).fbar)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray RamanujanPetersson.EtPBC

section Tower

variable {K : Type} [Field K] {S : Scheme.{0}} {gS : S ⟶ Spec (CommRingCat.of K)} [IsNoetherian S]
  [LocallyOfFiniteType gS] (d : Cpt gS) [IsNoetherian d.Z] [LocallyOfFiniteType (d.i ≫ d.fbar)]

omit [AlgebraicGeometry.IsNoetherian d.Z] [LocallyOfFiniteType (d.i ≫ d.fbar)] in
/-- **The tower `ovX d k` is noetherian and of locally finite type over `K`.** -/
theorem ov_noeth_loft : ∀ k : ℕ, IsNoetherian (ovX d k) ∧ LocallyOfFiniteType (ovf d k)
  | 0 => ⟨(inferInstance : IsNoetherian S), (inferInstance : LocallyOfFiniteType gS)⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := ov_noeth_loft k
    refine ⟨(?_ : IsNoetherian (pullback (A1.toSpecK K) (ovf d k))),
      (inferInstance : LocallyOfFiniteType (pullback.snd (A1.toSpecK K) (ovf d k) ≫ ovf d k))⟩
    exact { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }

/-- **The closed complement of the tower's compactification is noetherian**, and `i ≫ fbar` is of
locally finite type. -/
theorem ovZ_noeth_loft : ∀ k : ℕ,
    IsNoetherian (ovCpt d k).Z ∧ LocallyOfFiniteType ((ovCpt d k).i ≫ (ovCpt d k).fbar)
  | 0 => ⟨(inferInstance : IsNoetherian d.Z),
      (inferInstance : LocallyOfFiniteType (d.i ≫ d.fbar))⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := ovZ_noeth_loft k
    have := (ov_noeth_loft d k).1
    have := (ov_noeth_loft d k).2
    refine ⟨(?_ : IsNoetherian (pullback ((A1.cpt K).i ≫ (A1.cpt K).fbar)
        ((ovCpt d k).i ≫ (ovCpt d k).fbar))),
      (inferInstance : LocallyOfFiniteType (prodI (A1.cpt K) (ovCpt d k) ≫
        pullback.snd (A1.cpt K).fbar (ovCpt d k).fbar ≫ (ovCpt d k).fbar))⟩
    exact { toIsLocallyNoetherian := inferInstance, toCompactSpace := inferInstance }

end Tower

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Fre =====
section

/-!
# S4-MomentA, file 8: free closed stalks of tensor products and of a family sheaf

* **`freeClosed_tens`**: `FreeClosedStalks (A ⊗ B)` from the two factors (template
  `FourierC.freeClosed_twSh`, through `EtLpsi.tensStalk`);
* **`freeClosed_fam`**: the family sheaf `L_ψ(Fn) ⊗ pr_T^*M` has free closed stalks whenever `M` does.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4

section Tens

variable {Λ : Type} [CommRing Λ]

/-- **A tensor product of sheaves with free closed stalks has free closed stalks.** -/
theorem freeClosed_tens {X : Scheme.{0}} (A B : EtSh Λ X) (hA : FreeClosedStalks Λ A)
    (hB : FreeClosedStalks Λ B) : FreeClosedStalks Λ (A ⊗ B) := by
  intro y hy
  obtain ⟨ha1, ha2⟩ := hA y hy
  obtain ⟨hb1, hb2⟩ := hB y hy
  have : Module.Free Λ (((geomPtAt y).stalkF Λ).obj A) := ha1
  have : Module.Finite Λ (((geomPtAt y).stalkF Λ).obj A) := ha2
  have : Module.Free Λ (((geomPtAt y).stalkF Λ).obj B) := hb1
  have : Module.Finite Λ (((geomPtAt y).stalkF Λ).obj B) := hb2
  have eT : ((geomPtAt y).stalkF Λ).obj (A ⊗ B) ≅
      ModuleCat.of Λ (TensorProduct Λ (((geomPtAt y).stalkF Λ).obj A)
        (((geomPtAt y).stalkF Λ).obj B)) := tensStalk (geomPtAt y) A B
  exact ⟨Module.Free.of_equiv eT.toLinearEquiv.symm, Module.Finite.equiv eT.toLinearEquiv.symm⟩

end Tens

section Fam

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) {S : Scheme.{0}} [IsNoetherian S]
  (gS : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType gS]

omit [AlgebraicGeometry.IsNoetherian S] in
/-- **The family sheaf has free closed stalks** when `M` does. -/
theorem freeClosed_fam (Fn : Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : EtSh Λ (A1 K))
    (hM : FreeClosedStalks Λ M) : FreeClosedStalks Λ (famSh Fq K Λ ψ gS Fn M) :=
  freeClosed_tens _ _ (FourierA.freeClosedStalks_Lpsi Fq Λ ψ (ιP Fq K gS) Fn)
    (EtCupA.freeClosedStalks_pull (A1.toSpecK K) (pullback.fst (A1.toSpecK K) gS) hM)

end Fam

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Ovw =====
section

/-!
# S4-MomentA, file 9: the coefficient sheaf `ovW` of the tower

For a family `Fn k` of functions on `A¹ × S` and coefficients `M k` on `A¹`:
* **`ovW`**: `ovW 0 = Λ`, `ovW (k+1) = famSh (bcM^♯ (Fn k)) (M k) ⊗ pr^* (ovW k)` on `ovX d (k+1)`;
* **`freeClosed_ovW`**: its closed stalks are free of finite rank.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4

section Ovw

variable (Fq : Type) [Field Fq] [Fintype Fq] {K : Type} [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) {S : Scheme.{0}} [IsNoetherian S]
  {gS : S ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType gS] (d : Cpt gS)
  (Fn : ℕ → Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : ℕ → EtSh Λ (A1 K))

/-- **The coefficient sheaf of the `k`-th floor of the tower**: `ovW 0 = Λ` and
`ovW (k+1) = L_ψ(bcM^♯ (Fn k)) ⊗ pr_T^*(M k) ⊗ pr^*(ovW k)`. -/
def ovW : (k : ℕ) → EtSh Λ (ovX d k)
  | 0 => unitSh Λ S
  | k + 1 =>
    haveI : IsNoetherian (ovX d k) := (ov_noeth_loft d k).1
    haveI : LocallyOfFiniteType (ovf d k) := (ov_noeth_loft d k).2
    famSh Fq K Λ ψ (ovf d k)
        ((bcM K gS (ovf d k) (ovP d k) (ovP_comp d k)).appTop.hom (Fn k)) (M k) ⊗
      (pull (pullback.snd (A1.toSpecK K) (ovf d k)) Λ).obj (ovW k)

theorem ovW_zero : ovW Fq Λ ψ d Fn M 0 = unitSh Λ S := rfl

theorem ovW_succ (k : ℕ) :
    ovW Fq Λ ψ d Fn M (k + 1) =
      haveI : IsNoetherian (ovX d k) := (ov_noeth_loft d k).1
      haveI : LocallyOfFiniteType (ovf d k) := (ov_noeth_loft d k).2
      famSh Fq K Λ ψ (ovf d k)
          ((bcM K gS (ovf d k) (ovP d k) (ovP_comp d k)).appTop.hom (Fn k)) (M k) ⊗
        (pull (pullback.snd (A1.toSpecK K) (ovf d k)) Λ).obj (ovW Fq Λ ψ d Fn M k) := rfl

/-- **The closed stalks of `ovW k` are free of finite rank.** -/
theorem freeClosed_ovW (hM : ∀ k : ℕ, FreeClosedStalks Λ (M k)) :
    ∀ k : ℕ, FreeClosedStalks Λ (ovW Fq Λ ψ d Fn M k)
  | 0 => EtCupB.freeClosedStalks_unitSh S
  | k + 1 => by
    haveI : IsNoetherian (ovX d k) := (ov_noeth_loft d k).1
    haveI : LocallyOfFiniteType (ovf d k) := (ov_noeth_loft d k).2
    haveI : LocallyOfFiniteType (pullback.snd (A1.toSpecK K) (ovf d k) ≫ ovf d k) :=
      (ov_noeth_loft d (k + 1)).2
    exact freeClosed_tens _ _
      (freeClosed_fam Fq K Λ ψ (ovf d k) _ (M k) (hM k))
      (EtCupA.freeClosedStalks_pull (ovf d k) (pullback.snd (A1.toSpecK K) (ovf d k))
        (freeClosed_ovW hM k))

end Ovw

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Rws =====
section

/-!
# S4-MomentA, file 26: the rows `G`, `Ḡ` pulled back to the tower model of `A²`

Along `a2Iso : A² ≅ Spec K[z₀, z₁]` (`z₀ ↦ T1A`, `z₁ ↦ T2A`):
* **`rowGIso`**: `a2^*(auxR F N e 1) ≅ R¹ pr_! famSh (famFn X^N X X^e T1A T2A) F`;
* **`rowGbIso`**: `a2^*(auxRbar F N e) ≅ R¹ pr_! famSh (famFn (-X^N) (-X) (-X^e) T1A T2A) F^∨`;
* the transported vanishing `rowG_van`, `rowGb_van` (`q ≠ 1`).
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.AuxSheaf RamanujanPetersson.EtCupB
  RamanujanPetersson.EtFinite RamanujanPetersson.Lisse2D RamanujanPetersson.FourierA
  RamanujanPetersson.EtPD2B

section Fn

variable (K : Type) [Field K] [IsAlgClosed K] {S S₀ : Scheme.{0}} (gS₀ : S₀ ⟶ Spec (CommRingCat.of K))
  (gS : S ⟶ Spec (CommRingCat.of K)) (g : S ⟶ S₀) (hg : g ≫ gS₀ = gS)

omit [IsAlgClosed K] in
theorem bcM_famFn (a b c : K[X]) (z₁ z₂ : Γ(S₀, ⊤)) :
    (bcM K gS₀ gS g hg).appTop.hom (famFn K gS₀ a b c z₁ z₂) =
      famFn K gS a b c (g.appTop.hom z₁) (g.appTop.hom z₂) := by
  rw [famFn, famFn, liftT, liftT, liftT, liftT, liftT, liftT, liftP, liftP, liftP, liftP, map_add,
    map_add, map_mul, map_mul, ← appTop_comp_apply, ← appTop_comp_apply, ← appTop_comp_apply,
    ← appTop_comp_apply, ← appTop_comp_apply, bcM_fst, bcM_snd, appTop_comp_apply, appTop_comp_apply]

end Fn

section Rows

end Rows

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Tot =====
section

/-!
# S4-MomentA, file 14: the coefficient sheaf of the tower in `L_ψ(total) ⊗ (outside)` form

* **`totF k`**: the total function `Σ_j pr^♯(Fn j)` on `ovX d k`, **`extSh k`**: `⊗_j pr_j^*(M j)`;
* **`totIso`**: `ovW k ≅ L_ψ(totF k) ⊗ extSh k` (`sumIso`, `zeroIso`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C4

/-- `(A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D)`. -/
def tens4 {Λ : Type} [CommRing Λ] {X : Scheme.{0}} (A B C D : EtSh Λ X) :
    (A ⊗ B) ⊗ (C ⊗ D) ≅ (A ⊗ C) ⊗ (B ⊗ D) :=
  α_ A B (C ⊗ D) ≪≫ whiskerLeftIso A ((α_ B C D).symm ≪≫
      whiskerRightIso (tensSwap B C) D ≪≫ α_ C B D) ≪≫ (α_ A C (B ⊗ D)).symm

section Tot

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) {S : Scheme.{0}} [IsNoetherian S]
  {gS : S ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType gS] (d : Cpt gS)
  (Fn : ℕ → Γ(pullback (A1.toSpecK K) gS, ⊤)) (M : ℕ → EtSh Λ (A1 K))

/-- The total function `Σ_j pr^♯(Fn j)` on the `k`-th floor. -/
def totF : (k : ℕ) → Γ(ovX d k, ⊤)
  | 0 => 0
  | k + 1 =>
    haveI : IsNoetherian (ovX d k) := (ov_noeth_loft d k).1
    haveI : LocallyOfFiniteType (ovf d k) := (ov_noeth_loft d k).2
    (bcM K gS (ovf d k) (ovP d k) (ovP_comp d k)).appTop.hom (Fn k) +
      (pullback.snd (A1.toSpecK K) (ovf d k)).appTop.hom (totF k)

/-- The coefficients outside the character: `⊗_j pr_j^*(M j)`. -/
def extSh : (k : ℕ) → EtSh Λ (ovX d k)
  | 0 => unitSh Λ S
  | k + 1 =>
    haveI : IsNoetherian (ovX d k) := (ov_noeth_loft d k).1
    haveI : LocallyOfFiniteType (ovf d k) := (ov_noeth_loft d k).2
    (pull (pullback.fst (A1.toSpecK K) (ovf d k)) Λ).obj (M k) ⊗
      (pull (pullback.snd (A1.toSpecK K) (ovf d k)) Λ).obj (extSh k)

/-- **The coefficient sheaf of the tower is `L_ψ(total) ⊗ (pullbacks of the `M j`)`.** -/
def totIso : (k : ℕ) → ovW Fq Λ ψ d Fn M k ≅
    Lpsi Fq Λ ψ (ovX d k) (ιOf Fq K (ovf d k)) (totF K d Fn k) ⊗ extSh K Λ d M k
  | 0 => (λ_ (unitSh Λ S)).symm ≪≫
      whiskerRightIso (zeroIso Fq Λ ψ S (ιOf Fq K (ovf d 0))).symm (unitSh Λ S)
  | k + 1 => by
    haveI : IsNoetherian (ovX d k) := (ov_noeth_loft d k).1
    haveI : LocallyOfFiniteType (ovf d k) := (ov_noeth_loft d k).2
    exact whiskerLeftIso _ ((pull (pullback.snd (A1.toSpecK K) (ovf d k)) Λ).mapIso
          (totIso k) ≪≫ pullTensIsoGen Λ _ _ _ ≪≫
        whiskerRightIso (pullLpsiIso Fq Λ ψ (pullback.snd (A1.toSpecK K) (ovf d k)) _ _ ≪≫
          lpsiCongr Fq Λ ψ (ιOf_comp Fq K (pullback.snd (A1.toSpecK K) (ovf d k)) (ovf d k)) rfl) _) ≪≫
      tens4 _ _ _ _ ≪≫
      whiskerRightIso (sumIso Fq Λ ψ (ovX d (k + 1)) (ιOf Fq K (ovf d (k + 1))) _ _).symm _

end Tot

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Thf =====
section

/-!
# S4-MomentA, file 15: the total function in the coordinates of `A² × A^k`

Along `th d k : A² × A^k ≅ ovX d k` the total function of the tower becomes a linear form in the
two coordinates of the base `A²`:
* **`anSum P k`** `= Σ_j P j (T_j)` on `A^k`;
* **`th_totF`**: `th^♯ (totF k) = lin2 (anSum Q k) (anSum R k) + pr₂^♯ (anSum P k)` for the family
  `Fn j = famFn (P j) (Q j) (R j) T1A T2A`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.FourierA

section AnSum

variable (K : Type) [Field K] [IsAlgClosed K]

/-- The last coordinate `T_k : A^(k+1) ⟶ A¹`. -/
abbrev anFst (k : ℕ) : An K (k + 1) ⟶ A1 K := pullback.fst (A1.toSpecK K) (An.toSpecK K k)

/-- `Σ_j P j (T_j)` on `A^k`. -/
def anSum (P : ℕ → K[X]) : (k : ℕ) → Γ(An K k, ⊤)
  | 0 => 0
  | k + 1 => (anFst K k).appTop.hom (γA K[X] (P k)) + (An.proj K k).appTop.hom (anSum P k)

end AnSum

section Th

end Th

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Ext =====
section

/-!
# S4-MomentA, file 17: the outside coefficients come from `A^k`

* **`anExt k`** `= ⊗_j T_j^*(M j)` on `A^k`;
* **`th_extSh`**: `th^*(extSh k) ≅ pr₂^*(anExt k)` -- the coefficients outside the character are
  pulled back from the `A^k` factor of `A² × A^k`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C4

section Ext

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] (M : ℕ → EtSh Λ (A1 K))

/-- `⊗_j T_j^*(M j)` on `A^k`. -/
def anExt : (k : ℕ) → EtSh Λ (An K k)
  | 0 => unitSh Λ (An K 0)
  | k + 1 => (pull (anFst K k) Λ).obj (M k) ⊗ (pull (An.proj K k) Λ).obj (anExt k)

end Ext

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Csh =====
section

/-!
# S4-MomentA, file 20: the coefficient sheaf of the tower on `A² × A^k`

**`coefIso`**: `th^*(ovW k) ≅ L_ψ(lin2 (anSum Q k) (anSum R k)) ⊗ pr₂^*(L_ψ(anSum P k) ⊗ anExt k)`
for the family `Fn j = famFn (P j) (Q j) (R j) T1A T2A`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLpsi
  RamanujanPetersson.EtOrth RamanujanPetersson.FourierA

section Csh

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  (Λ : Type) [CommRing Λ] (ψ : AddChar Fq Λ) (d : Cpt (An.toSpecK K 2)) (P Q R : ℕ → K[X])
  (M : ℕ → EtSh Λ (A1 K))

/-- The coefficient sheaf `W` on `A^k`: `L_ψ(anSum P k) ⊗ anExt k`. -/
def coefW (k : ℕ) : EtSh Λ (An K k) :=
  Lpsi Fq Λ ψ (An K k) (ιOf Fq K (An.toSpecK K k)) (anSum K P k) ⊗ anExt K Λ M k

end Csh

end RamanujanPetersson.MomentA

end

end

-- ===== S4.Def_RP_MomentA_Orth =====
section

/-!
# S4-MomentA, file 23: the second Leray and Fourier orthogonality on the top floor

**`orthIso`**: for the family `Fn j = famFn (P j) (Q j) (R j) T1A T2A` over `S = A²`,
`H^(m+4)_c(ovX 4, ovW 4) ≅ H^m_c(A⁴, iV_* iV^*(L_ψ(anSum P 4) ⊗ anExt 4))`, where
`iV : V ⟶ A⁴` is the closed subscheme `V(anSum Q 4, anSum R 4)`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Polynomial

noncomputable section

namespace RamanujanPetersson.MomentA

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtLpsi RamanujanPetersson.FourierA RamanujanPetersson.EtPBC.C4
  RamanujanPetersson.EtOrth

section Orth

variable (Fq : Type) [Field Fq] [Fintype Fq] (K : Type) [Field K] [IsAlgClosed K] [Algebra Fq K]
  [Algebra.IsAlgebraic Fq K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ] (ψ : AddChar Fq Λ)
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) (hψ : ∃ a, IsUnit (ψ a - 1)) (P Q R : ℕ → K[X])
  (M : ℕ → EtSh Λ (A1 K)) (hM : ∀ k : ℕ, FreeClosedStalks Λ (M k))

omit [IsNoetherianRing Λ] [Finite Λ] in
include hM in
theorem freeClosed_anExt : ∀ k : ℕ, FreeClosedStalks Λ (anExt K Λ M k)
  | 0 => EtCupB.freeClosedStalks_unitSh _
  | k + 1 => freeClosed_tens _ _
      (EtCupA.freeClosedStalks_pull (A1.toSpecK K) (anFst K k) (hM k))
      (EtCupA.freeClosedStalks_pull (An.toSpecK K k) (An.proj K k) (freeClosed_anExt k))

end Orth

end RamanujanPetersson.MomentA

end

end


