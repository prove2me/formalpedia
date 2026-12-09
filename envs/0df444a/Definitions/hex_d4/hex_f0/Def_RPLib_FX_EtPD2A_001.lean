-- Prove2me | Definitions.hex_d4.hex_f0.Def_RPLib_FX_EtPD2A_001
-- name    : RPLib_FX_EtPD2A_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T05:34:24.107203+00:00
-- url     : https://prove2.me/theorems/d4f07178-9603-5200-8122-cb1426c74f1d
-- title:
--   Trace on compactly supported cohomology of open curves in the affine line, library file 001
-- statement:
--   File 001 of the library for the trace on compactly supported cohomology of open curves in the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
--   * `S4.Def_RP_EtPBC_C1_PbcCN`: S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`
--   * `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
--   * `S4.Def_RP_EtPBC_C2_FibP1`: S4-EtPBC-C2, part 6b: fibres that are opens of `P¹_K` land in `CurveHn.P1.cptOf` (FIB-TR)
--   * `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
--   * `S4.Def_RP_EtPD2_A_FibVan`: S4-EtPD2-A (T'), part 1: higher cohomology of `i_* j_! G` vanishes when `G` is zero on a nonempty open
--   * `S4.Def_RP_EtPD2_A_FibExc`: S4-EtPD2-A (T'), part 4a: excision on the fibre of `A^1_S` at a `K`-rational point with `U_s` nonempty
--   * `S4.Def_RP_EtPD2_A_FrgIso`: S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`
--   * `S4.Def_RP_EtPD2_A_StkBij`: S4-EtPD2-A (T'), part 2: `R^(p+1) f_!` of `F_W ⟶ F` is bijective on stalks when the fibre of `F_Z` is acyclic
--   * `S4.Def_RP_EtPD2_A_TrAbsA`: S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`
--   * `S4.Def_RP_EtPD2_A_TrAbsB`: S4-EtPD2-A (T'), part 5b: the stalk of the relative trace is the absolute trace of the fibre
--
--   **Formalization note.** One file of a library formalizing the trace map on compactly supported étale cohomology of open subschemes of the affine line, for étale sheaves of $\Lambda$-modules (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`; $\Lambda$ finite noetherian with $\ell^m \Lambda = 0$, $\ell$ invertible in the algebraically closed base field $K$). For an open immersion $U \to \mathbb{A}^1_S$ ($S$ noetherian of finite type over $K$): the compactification of $U \to S$ induced by that of $\mathbb{A}^1_S$ (`openCpt`), the forget map $R^q f_{U!} \to R^q f_!$ (`rForget`), the relative trace $R^2 f_{U!}\Lambda(1) \to \Lambda_S$ (`trOpen`), its stalks through proper base change (`pbcHcF`), and the absolute trace $H^2_c(U_s, \Lambda(1)) \to \Lambda$ of the fibre at a $K$-rational geometric point (`trAbs`, bijective when $U_s \neq \emptyset$). It builds on the étale sheaf, compact support and proper base change libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 4, Exposé XVIII, §2 (the trace morphism) and Exposé XVII, §5 (cohomology with proper support), Lecture Notes in Math. 305, Springer (1973); SGA 4 1/2, [Cycle], §2 and [Arcata] (the trace of a curve); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I, §8 and Chapter II, §1

import Mathlib
import Definitions.hex_a7.hex_15.Def_RPLib_FX_EtPBCC1_011
import Definitions.hex_45.hex_06.Def_RPLib_FX_EtPBCC3_001

/-!
# The trace of compactly supported cohomology of open curves in the affine line, library file 001

Declarations of the formalization of the trace map on H^2_c of open subschemes of the affine line: the
compactification of an open U ⊆ A^1_S induced by that of A^1_S (openCpt), the forget map R^q f_! of U to
R^q f_! of A^1_S, the relative trace trOpen : R^2 f_! Λ(1) ⟶ Λ_S of U, its stalks through proper base
change, and the absolute trace trAbs : H^2_c(U_s, Λ(1)) ⟶ Λ of a fibre at a K-rational geometric point,
which is bijective when U_s is nonempty (trAbs_bijective), re-hosted declaration by declaration from the
library modules below, on top of the published étale sheaf, compact support and proper base change
libraries RPLib_FX_EtPBC* and RPLib_FX_EtPBCC1..C4. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtCompact_HcBd`: S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`
* `S4.Def_RP_EtPBC_C1_PbcCN`: S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`
* `S4.Def_RP_EtPBC_C1_RcEx`: S4-EtPBC-C1, part 21: exactness of `R^q f_!` (E0Probe A7, exactness form; REMEDY_v5 row A7-RC)
* `S4.Def_RP_EtPBC_C2_FibP1`: S4-EtPBC-C2, part 6b: fibres that are opens of `P¹_K` land in `CurveHn.P1.cptOf` (FIB-TR)
* `S4.Def_RP_EtPD2_A_OpCpt`: S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map
* `S4.Def_RP_EtPD2_A_FibVan`: S4-EtPD2-A (T'), part 1: higher cohomology of `i_* j_! G` vanishes when `G` is zero on a nonempty open
* `S4.Def_RP_EtPD2_A_FibExc`: S4-EtPD2-A (T'), part 4a: excision on the fibre of `A^1_S` at a `K`-rational point with `U_s` nonempty
* `S4.Def_RP_EtPD2_A_FrgIso`: S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`
* `S4.Def_RP_EtPD2_A_StkBij`: S4-EtPD2-A (T'), part 2: `R^(p+1) f_!` of `F_W ⟶ F` is bijective on stalks when the fibre of `F_Z` is acyclic
* `S4.Def_RP_EtPD2_A_TrAbsA`: S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`
* `S4.Def_RP_EtPD2_A_TrAbsB`: S4-EtPD2-A (T'), part 5b: the stalk of the relative trace is the absolute trace of the fibre
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtCompact_HcBd =====
section

/-!
# S4-EtCompact, E5 (O7): the dimension bound `H^i_c = 0` for `i > 2 dim` for curves in `P¹`

* `StkTr.isIso_residueFieldMap`: maps surjective on stalks (closed immersions) induce isomorphisms of residue fields;
  `StkTr.mapPtIso'`, **`StkTr.isZero_push_closed`**: `(i_* G)_(i t) = 0` when `G_t = 0` (`i` a closed immersion);
* `hc_genStalk`: the generic stalk of `ι_* i_* j_! F_S` vanishes when no point of `S` lies over the generic point;
* **`Cpt.hc_add_three_eq_zero_P1`**: `H^(n+3)_c(S, F) = 0` for every compactification `c` whose ambient embeds into
  `P¹` by a closed immersion, every `S` and every `F` (`dim ≤ 1`);
* **`Cpt.hc_succ_eq_zero_P1`**: `H^(n+1)_c(S, F) = 0` when no point of `S` lies over the generic point of `P¹`
  (`dim S = 0`);
* `A1.hc_add_three_eq_zero_all`: the case `A¹ ⊆ P¹`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial

noncomputable section

namespace RamanujanPetersson.EtCompact.StkTr

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

universe u

variable {Z X : Scheme.{u}} (i : Z ⟶ X)

/-- A map surjective on stalks induces isomorphisms of residue fields. -/
theorem isIso_residueFieldMap [SurjectiveOnStalks i] (z : Z) : IsIso (i.residueFieldMap z) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(i.residueFieldMap z).hom.injective, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨b, rfl⟩ := i.stalkMap_surjective z a
  exact ⟨X.residue (i z) b, congrArg (fun φ : X.presheaf.stalk (i z) ⟶ Z.residueField z => φ.hom b)
    (Scheme.residue_residueFieldMap (f := i) z)⟩

theorem pt_map' (t : Z) : ((geomPtAt t).map i).pt =
    Spec.map (i.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (Z.residueField t)
      (SeparableClosure (Z.residueField t)))) ≫ X.fromSpecResidueField (i t) := by
  change (Spec.map (CommRingCat.ofHom (algebraMap (Z.residueField t) (SeparableClosure (Z.residueField t)))) ≫
    Z.fromSpecResidueField t) ≫ i = _
  rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc]
  exact congrArg (· ≫ X.fromSpecResidueField (i t)) (Spec.map_comp _ _).symm

theorem sep_map' (t : Z) [IsIso (i.residueFieldMap t)] :
    @Algebra.IsSeparable (X.residueField (i t)) (SeparableClosure (Z.residueField t)) _ _
    (i.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (Z.residueField t)
      (SeparableClosure (Z.residueField t)))).hom.toAlgebra := by
  let _ : Algebra (X.residueField (i t)) (SeparableClosure (Z.residueField t)) :=
    (i.residueFieldMap t ≫ CommRingCat.ofHom (algebraMap (Z.residueField t)
      (SeparableClosure (Z.residueField t)))).hom.toAlgebra
  refine Algebra.IsSeparable.of_equiv_equiv (A₁ := Z.residueField t) (B₁ := SeparableClosure (Z.residueField t))
    (asIso (i.residueFieldMap t)).symm.commRingCatIsoToRingEquiv (RingEquiv.refl _) ?_
  refine RingHom.ext fun r => ?_
  have e : (i.residueFieldMap t).hom ((inv (i.residueFieldMap t)).hom r) = r :=
    congrArg (fun f => f.hom r) (IsIso.inv_hom_id (i.residueFieldMap t))
  exact congrArg (algebraMap (Z.residueField t) (SeparableClosure (Z.residueField t))) e

end RamanujanPetersson.EtCompact.StkTr

namespace RamanujanPetersson.EtCompact.CurveHn

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact

end RamanujanPetersson.EtCompact.CurveHn


end

-- ===== S4.Def_RP_EtPBC_C1_PbcCN =====
section

/-!
# S4-EtPBC-C1, part 20c: naturality of `pbcEquivC` and the `H_c` form `pbcEquivHc`

* **`pbcEquivC_natural`**: `pbcEquivC (stalk of R^q f_!(φ) y) = H^q(ext_s (φ|X_s)) (pbcEquivC y)`;
* **`pbcEquivHc c s hg F q : (R^q f_! F)_s ≃+ H^q_c(X_s, F|X_s)`**, the named form of `rshriek_stalk`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C1

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact

universe u

set_option backward.isDefEq.respectTransparency false

section Shriek

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- **Naturality in `F` of `pbcEquivC`** (every degree). -/
theorem pbcEquivC_natural (hg : PBCGood Λ c.fbar s) {F F' : EtSh Λ X} (φ : F ⟶ F') (q : ℕ)
    (y : (s.stalkF Λ).obj ((c.Rshriek Λ q).obj F)) :
    pbcEquivC c s hg F' q (((s.stalkF Λ).map ((c.Rshriek Λ q).map φ)).hom y) =
      Hmap Λ (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map φ)) q (pbcEquivC c s hg F q y) := by
  show Hiso Λ (extFib c s F') q (pbcEquiv c.fbar s hg ((c.ext Λ).obj F') q
    (((s.stalkF Λ).map (((push c.fbar Λ).rightDerived q).map ((c.ext Λ).map φ))).hom y)) = _
  rw [pbcEquiv_natural]
  exact hiso_hmap _ _ _ _ (extFib_natural c s φ) q _

end Shriek

end RamanujanPetersson.EtPBC.C1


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

variable {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*} [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
  [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup Y₃]

/-- Injectivity transported along additive equivalences. -/
theorem injective_of_equivs (a : X₁ → X₂) (A : Y₁ → Y₂) (e₁ : X₁ ≃+ Y₁) (e₂ : X₂ ≃+ Y₂)
    (ha : ∀ y, e₂ (a y) = A (e₁ y)) (h : Function.Injective A) : Function.Injective a :=
  fun y y' hy => e₁.injective (h (by rw [← ha, ← ha, hy]))

/-- Surjectivity transported along additive equivalences. -/
theorem surjective_of_equivs (a : X₁ → X₂) (A : Y₁ → Y₂) (e₁ : X₁ ≃+ Y₁) (e₂ : X₂ ≃+ Y₂)
    (ha : ∀ y, e₂ (a y) = A (e₁ y)) (h : Function.Surjective A) : Function.Surjective a := by
  intro y
  obtain ⟨w, hw⟩ := h (e₂ y)
  exact ⟨e₁.symm w, e₂.injective (by rw [ha, AddEquiv.apply_symm_apply, hw])⟩

end Transport

section ExtGen

open Abelian

/- Kernel cost (laptop): each declaration whose statement mentions `H Λ F n`/`Hmap` costs ~2.5 s (the H/Ext
crossing of kb/lean_kernel_syntactic_hypothesis_match.md); so `hmap_exact₂` is inlined in `rshriek_stalk_exact`. -/
variable {C : Type*} [Category C] [Abelian C] {hE : HasExt C} {A₁ A₂ A₃ : C} (a : A₁ ⟶ A₂) (b : A₂ ⟶ A₃)
  (w : a ≫ b = 0) (Z : C)

/-- `Ext^n(Z, A₁) ⟶ Ext^n(Z, A₂) ⟶ Ext^n(Z, A₃)` is exact. -/
theorem ext_exact₂ (hS : (ShortComplex.mk a b w).ShortExact) (n : ℕ) (x : Ext Z A₂ n)
    (hx : x.comp (Ext.mk₀ b) (add_zero n) = 0) :
    ∃ y : Ext Z A₁ n, y.comp (Ext.mk₀ a) (add_zero n) = x :=
  Ext.covariant_sequence_exact₂ _ hS x hx

/-- `Ext^(p+1)(Z, A₁) ⟶ Ext^(p+1)(Z, A₂)` is injective when `Ext^p(Z, A₃) = 0`. -/
theorem ext_injective (hS : (ShortComplex.mk a b w).ShortExact) (p : ℕ)
    (h0 : ∀ z : Ext Z A₃ p, z = 0) (x x' : Ext Z A₁ (p + 1))
    (h : x.comp (Ext.mk₀ a) (add_zero (p + 1)) = x'.comp (Ext.mk₀ a) (add_zero (p + 1))) : x = x' := by
  have hx : (x - x').comp (Ext.mk₀ a) (add_zero (p + 1)) = 0 := by
    rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, h, add_neg_cancel]
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₁ _ hS (x - x') hx rfl
  rw [← sub_eq_zero, ← hz, h0 z, Ext.zero_comp]

end ExtGen

section HGen

end HGen

section Closed

open ZeroObject

end Closed

section RC

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- The fibre of a short exact sequence, `ext_s ((-)|X_s)`, is short exact. -/
theorem fibSC_shortExact {S : ShortComplex (EtSh Λ X)} (hS : S.ShortExact) :
    (ShortComplex.mk (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map S.f))
      (((fibCpt c s).ext Λ).map ((pull (cptιX c s) Λ).map S.g))
      (by rw [← Functor.map_comp, ← Functor.map_comp, S.zero, Functor.map_zero,
        Functor.map_zero])).ShortExact :=
  (hS.map_of_exact (pull (cptιX c s) Λ)).map_of_exact ((fibCpt c s).ext Λ)

end RC

end RamanujanPetersson.EtPBC.C1

end

end

-- ===== S4.Def_RP_EtPBC_C2_FibP1 =====
section

/-! # S4-EtPBC-C2, part 6b: fibres that are opens of `P¹_K` land in `CurveHn.P1.cptOf` (FIB-TR)

* `fibJ c s eP`, `fibP1Iso c s eP eB hf`: if `c.i` is an isomorphism and the fibre `P_s` of the ambient is
  `eP : P_s ≅ P¹_K` over `eB : Spec Ω ≅ Spec K`, then `fibCpt c s` is isomorphic, as compactification data, to
  `CurveHn.P1.cptOf (fibJ c s eP)` (`fibJ = j_s ≫ i_s ≫ eP`, an open immersion);
* `P1.cptOver gS jS`: the compactification `U ⊆ P¹_S → S` of an open `jS : U ⟶ P¹_S` (`Z = P = P¹_S`, `i = 𝟙`);
  `fibOverP1 gS s : P¹_S` fibre `≅ P¹_K` and **`P1.fibOverIso gS jS s`**:
  `CptIso (fibCpt (P1.cptOver gS jS) s) (CurveHn.P1.cptOf (fibJ ..))` at a `K`-rational `s`.
With `hcTr` (C2_HcTr), `h1cEquiv` and the `P1.cptOf` results apply to the fibres.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPBC.C2

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtCompact.CurveHn

section Gen

end Gen

section Over
variable {K : Type} [Field K] [IsAlgClosed K] {S : Scheme.{0}} (gS : S ⟶ Spec (CommRingCat.of K))

/-- **The compactification `U ⊆ P¹_S → S`** of an open `jS : U ⟶ P¹_S` (`Z = P = P¹_S`, `i = 𝟙`). -/
abbrev P1.cptOver {U : Scheme.{0}} (jS : U ⟶ pullback (P1.toSpecK K) gS) [IsOpenImmersion jS] :
    Cpt (jS ≫ pullback.snd (P1.toSpecK K) gS) where
  P := pullback (P1.toSpecK K) gS
  Z := pullback (P1.toSpecK K) gS
  j := jS
  i := 𝟙 _
  fbar := pullback.snd (P1.toSpecK K) gS
  isOpenImmersion_j := inferInstance
  isClosedImmersion_i := inferInstance
  isProper_fbar := inferInstance
  comm := by rw [Category.id_comp]

instance isIso_cptOver_i {U : Scheme.{0}} (jS : U ⟶ pullback (P1.toSpecK K) gS) [IsOpenImmersion jS] :
    IsIso (P1.cptOver gS jS).i :=
  inferInstanceAs (IsIso (𝟙 _))

variable (s : GeomPt S)

theorem isPb_P1 : IsPullback (fibι (pullback.snd (P1.toSpecK K) gS) s ≫ pullback.fst (P1.toSpecK K) gS)
    (pullback.snd (pullback.snd (P1.toSpecK K) gS) s.pt) (P1.toSpecK K) (s.pt ≫ gS) :=
  (IsPullback.of_hasPullback (pullback.snd (P1.toSpecK K) gS) s.pt).paste_horiz
    (IsPullback.of_hasPullback (P1.toSpecK K) gS)

variable [IsIso (s.pt ≫ gS)]

instance isIso_fibP1 : IsIso (fibι (pullback.snd (P1.toSpecK K) gS) s ≫ pullback.fst (P1.toSpecK K) gS) :=
  (isPb_P1 gS s).isIso_fst_of_isIso

end Over

end RamanujanPetersson.EtPBC.C2


end

-- ===== S4.Def_RP_EtPD2_A_OpCpt =====
section

/-!
# S4-EtPD2-A (trace, generic part): the compactification of an open and the forget map

For `c₀ : Cpt f₀` and an open immersion `ι : U ⟶ X₀`, `openCpt c₀ ι : Cpt (ι ≫ f₀)` keeps `P`, `Z`, `i`, `fbar`
and uses `ι ≫ c₀.j`. The counit `ι_! ι^* ⟶ 𝟭` gives the natural map (extension by zero)
`extForget : ι^* ⋙ ext_U ⟶ ext` and `rForget q : ι^* ⋙ R^q (ι ≫ f₀)_! ⟶ R^q f₀_!`.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe u

variable {U X₀ B : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι]

/-- **The compactification of an open `ι : U ⟶ X₀`** inside that of `X₀` (same `P`, `Z`, `i`, `fbar`). -/
abbrev openCpt : Cpt (ι ≫ f₀) where
  P := c₀.P
  Z := c₀.Z
  j := ι ≫ c₀.j
  i := c₀.i
  fbar := c₀.fbar
  isOpenImmersion_j := inferInstance
  isClosedImmersion_i := inferInstance
  isProper_fbar := inferInstance
  comm := by rw [Category.assoc, c₀.comm]

theorem openCpt_fbar : (openCpt c₀ ι).fbar = c₀.fbar := rfl

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_FibVan =====
section

/-!
# S4-EtPD2-A (T'), part 1: higher cohomology of `i_* j_! G` vanishes when `G` is zero on a nonempty open

For a compactification `c` whose ambient embeds into `P¹_k` by a closed immersion `ι` and a sheaf `G` on `X` whose
stalks vanish on a nonempty open `T ⊆ X`: the point of `X` over the generic point of `P¹` (if any) lies in `T`
(it specializes to every point of `X`), so the generic stalk of `ι_* i_* j_! G` vanishes (`genStalk_ext`) and
`H^(n+1)(c.P, i_* j_! G) = 0` (`H_ext_succ_eq_zero`, from `P1.H_closed`). This is the excision input of (T').
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits Topology

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtCompact.CurveHn

variable (k : Type) [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ]

/-- A point of `X` over the generic point of `P¹` lies in every nonempty open of `X`. -/
theorem mem_of_genPt {X B : Scheme.{0}} {f : X ⟶ B} (c : Cpt f) (ι : c.P ⟶ P1 k) [IsClosedImmersion ι]
    {T : Set X} (hT : IsOpen T) (hTne : T.Nonempty) (x : X) (hx : ι (c.i (c.j x)) = P1.genPt k) : x ∈ T := by
  obtain ⟨y, hy⟩ := hTne
  have hJ : IsEmbedding (fun z : X => ι (c.i (c.j z))) :=
    ι.isClosedEmbedding.isEmbedding.comp (c.i.isClosedEmbedding.isEmbedding.comp c.j.isOpenEmbedding.isEmbedding)
  have h : (fun z : X => ι (c.i (c.j z))) x ⤳ (fun z : X => ι (c.i (c.j z))) y := by
    simp only [hx]
    exact (P1.isGenericPoint_genPt k).specializes (Set.mem_univ _)
  exact (hJ.isInducing.specializes_iff.mp h).mem_open hT hy

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_FibExc =====
section

/-!
# S4-EtPD2-A (T'), part 4a: excision on the fibre of `A^1_S` at a `K`-rational point with `U_s` nonempty

For `U ⊆ A^1_S` open and a `K`-rational geometric point `s` of `S` (`s.pt ≫ gS` an isomorphism) whose fibre `U_s`
is nonempty: the fibre of `A^1_S` meets `U` in a nonempty open (`nonempty_fibMeet`), so the fibre of the closed part
`F_Z` vanishes there and has `H^(n+1) = 0` on `P¹_K` (`H_fibQuot_eq_zero`, excision of the finitely many points of
`A^1_s \ U_s`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2

section Gen

variable {U X₀ B : Scheme.{0}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι] (s : GeomPt B)

/-- The fibre `U_s ⟶ X₀_s` of `ι`. -/
def fibOpenMap : cptXs (openCpt c₀ ι) s ⟶ cptXs c₀ s :=
  pullback.lift (pullback.fst _ _ ≫ ι) (pullback.snd _ _) (by rw [Category.assoc]; exact pullback.condition)

/-- The points of the fibre `X₀_s` lying in `U` form an open set. -/
theorem isOpen_fibMeet : IsOpen ((cptιX c₀ s) ⁻¹' Set.range ι) :=
  ι.isOpenEmbedding.isOpen_range.preimage (cptιX c₀ s).continuous

variable {Λ : Type} [CommRing Λ]

/-- The fibre of `F_Z` (`Z = X₀ \ U`) vanishes at the points of `X₀_s` lying in `U`. -/
theorem isZero_stalk_fibQuot (F : EtSh Λ X₀) (x : cptXs c₀ s) (hx : x ∈ (cptιX c₀ s) ⁻¹' Set.range ι) :
    IsZero (stalk Λ ((pull (cptιX c₀ s) Λ).obj (quotCut Λ ι.opensRange F)) x) :=
  (isZero_stalk_quotCut ι.opensRange F ((geomPtAt x).map (cptιX c₀ s))
    (by rw [GeomPt.center_map, center_geomPtAt]; exact hx)).of_iso ((pullStalkIso (cptιX c₀ s) Λ (geomPtAt x)).app _)

theorem bij_of_isIso {M N : ModuleCat.{0} Λ} (φ : M ⟶ N) [IsIso φ] : Function.Bijective φ.hom :=
  (asIso φ).toLinearEquiv.bijective

end Gen

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_FrgIso =====
section

/-!
# S4-EtPD2-A (T'), part 3: extension by zero is an isomorphism followed by `F_W ⟶ F`

For `c₀ : Cpt f₀` and an open immersion `ι : U ⟶ X₀` with image `W`, `extForget` factors as the isomorphism
`extOpenIso : i_* (ι ≫ j)_! ι^* F ≅ i_* j_! F_W` followed by `i_* j_!(F_W ⟶ F)` (`extForget_app_eq`), so
`rForget q = R^q fbar_*(extOpenIso) ≫ R^q f₀_!(F_W ⟶ F)` (`rForget_app_eq`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtLeray

universe u

variable {U X₀ B : Scheme.{u}} {f₀ : X₀ ⟶ B} (c₀ : Cpt f₀) (ι : U ⟶ X₀) [IsOpenImmersion ι] (Λ : Type u)
  [CommRing Λ]

/-- The counit of `ι_! ⊣ ι^*` through `ι^* ≅ res ι`. -/
theorem lshPullAdj_counit_app (F : EtSh Λ X₀) : (lshPullAdj ι Λ).counit.app F =
    (lsh ι Λ).map ((pullIsoRes ι Λ).hom.app F) ≫ (lshAdj ι Λ).counit.app F := by
  simp [lshPullAdj]

/-- **`i_* (ι ≫ j)_! ι^* F ≅ i_* j_! F_W`** (`W` the image of `ι`). -/
def extOpenIso (F : EtSh Λ X₀) :
    ((openCpt c₀ ι).ext Λ).obj ((pull ι Λ).obj F) ≅ (c₀.ext Λ).obj (openCut Λ ι.opensRange F) :=
  (push c₀.i Λ).mapIso ((lshCompIso ι c₀.j).app ((pull ι Λ).obj F) ≪≫
    (lsh c₀.j Λ).mapIso ((lsh ι Λ).mapIso ((pullIsoRes ι Λ).app F) ≪≫ asIso (lshToOpenCut ι F)))

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_StkBij =====
section

/-!
# S4-EtPD2-A (T'), part 2: `R^(p+1) f_!` of `F_W ⟶ F` is bijective on stalks when the fibre of `F_Z` is acyclic

For a compactification `c`, a `PBCGood` geometric point `s`, an open `W ⊆ X` and a sheaf `F`: if the fibre
`ext_s (F_Z|X_s)` of the closed part `F_Z = quotCut W F` has `H^p = H^(p+1) = 0`, then
`((R^(p+1) f_!)(F_W ⟶ F))_s` is bijective (`stalk_rshriek_openCutι_bijective`): through `pbcEquivC_natural` it is
`H^(p+1)` of the fibre of `0 ⟶ F_W ⟶ F ⟶ F_Z ⟶ 0` (`fibSC_shortExact`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtPBC RamanujanPetersson.EtCompact
  RamanujanPetersson.EtPBC.C1

universe u

variable {Λ : Type u} [CommRing Λ] {X B : Scheme.{u}} {f : X ⟶ B} (c : Cpt f) (s : GeomPt B)

/-- `0 ⟶ A ⟶ B ⟶ B / A ⟶ 0` for a monomorphism `f` (in any abelian category). -/
theorem cok_shortExact {C : Type*} [Category C] [Abelian C] {A B : C} (f : A ⟶ B) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_TrAbsA =====
section

/-!
# S4-EtPD2-A (T'), part 5a: plain-function forms of `Hmap`, `Hiso`, stalk maps and `pbcEquiv`

`HmapF`, `HisoF`, `stk`, `pbcF` are `Hmap`, `Hiso`, the stalk map at `s` and S4-EtPBC-C1's `pbcEquiv` as plain
functions; statements about them keep the additive-structure instances on `H Λ F n` (whose `Ext` instance terms the
kernel re-checks per declaration) out of later declarations. Naturality, composition and bijectivity lemmas.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC
  RamanujanPetersson.EtPBC.C1

variable {Λ : Type} [CommRing Λ] {B : Scheme.{0}} (s : GeomPt B)

/-- `Hmap` as a plain function. -/
def HmapF {X : Scheme.{0}} {F G : EtSh Λ X} (φ : F ⟶ G) (n : ℕ) (x : H Λ F n) : H Λ G n := Hmap Λ φ n x

/-- The stalk map at `s` as a plain function. -/
def stk {M N : EtSh Λ B} (φ : M ⟶ N) (y : (s.stalkF Λ).obj M) : (s.stalkF Λ).obj N := ((s.stalkF Λ).map φ).hom y

theorem stk_comp {M N L : EtSh Λ B} (φ : M ⟶ N) (ψ : N ⟶ L) (y : (s.stalkF Λ).obj M) :
    stk s (φ ≫ ψ) y = stk s ψ (stk s φ y) := by
  unfold stk
  rw [Functor.map_comp]
  rfl

end RamanujanPetersson.EtPD2A


end

-- ===== S4.Def_RP_EtPD2_A_TrAbsB =====
section

/-!
# S4-EtPD2-A (T'), part 5b: the stalk of the relative trace is the absolute trace of the fibre

At a `K`-rational geometric point `s` of `S`: `trFib s : H^2_c(A^1_s, Λ(1)) ⟶ Λ` is the trace of the fibre of `A^1_S`
(the stalk of S4-EtPBC-C3's `A1.rTr` through `pbcEquivHc`, then `(Λ_S)_s ≅ Λ`); the **absolute trace** of the fibre
`U_s` is `trAbs s := trFib s ∘ H^2(fibForget (twPull ι 1)⁻¹) : H^2_c(U_s, Λ(1)) ⟶ Λ` (extension by zero to `A^1_s`).
**`trOpen_stalk_eq`** (T'): `(trOpen)_s = trAbs s ∘ pbcHcF` (`pbcHcF` is `pbcEquivHc`: `pbcEquiv`, then `Hiso`s); with part 4 (`trOpen_stalk_bijective`), `trAbs s` is
bijective when `U_s ≠ ∅` (`trAbs_bijective`, `trAbsEquiv`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

namespace RamanujanPetersson.EtPD2A

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtPBC RamanujanPetersson.EtPBC.C1 RamanujanPetersson.EtPBC.C2

variable (K : Type) [Field K] [IsAlgClosed K] (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] [Finite Λ]
  (p : ℕ) [ExpChar K p] [PerfectRing K p] (l : ℕ) [Fact l.Prime] (hl : (l : K) ≠ 0) (m : ℕ)
  (hΛ : ∀ x : Λ, (l ^ m) • x = 0) {S : Scheme.{0}} [IsNoetherian S] (gS : S ⟶ Spec (CommRingCat.of K))
  [LocallyOfFiniteType gS] {U : Scheme.{0}} (ι : U ⟶ pullback (A1.toSpecK K) gS) [IsOpenImmersion ι]
  (s : GeomPt S)

/-- `(Λ_S)_s ≅ Λ`. -/
def unitStalkEquiv : ToType ((s.stalkF Λ).obj (unitSh Λ S)) ≃ₗ[Λ] Λ :=
  (constStalkIso Λ s (ModuleCat.of Λ Λ)).toLinearEquiv

end RamanujanPetersson.EtPD2A


end


