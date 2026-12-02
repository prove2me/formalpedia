-- Prove2me | Definitions.hex_e5.hex_d2.Def_HodgeComputerFormal_CechDeRham_Complex1
-- name    : HodgeComputerFormal_CechDeRham_Complex1
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:02:24.795153+00:00
-- url     : https://prove2.me/theorems/e5d2875b-bbcf-5121-8798-e4d7b26e0ad1
-- title:
--   Concrete Finite-Cover Čech–de Rham Cohomology & Cover Independence
-- statement:
--   Over an arbitrary commutative base ring `K`, this module establishes:
--   1. **Finite affine covers `FinAffineCover X`** on separated `K`-schemes, intersections,
--   compactness, affine single-open cover, and refinement of preimages under any morphism.
--   2. **Čech–de Rham bicomplex `cechDeRhamBicomplex sX U`** and total complex
--   `cechDeRhamComplex sX U`, plus `cechDeRhamAug_isQuasiIso` for affine schemes.
--   3. **Refinement maps `refinementMap` & pullback chain maps `pullbackChainMap`.**
--   4. **Double-Čech bicomplex `doubleCechBicomplex sX U V` & Cover Independence:**
--   - `doubleCechIncl_isQuasiIso` (columns exact by `cechAugExact_of_affine` + `augToTot_isQuasiIso`).
--   - `doubleCechSwap` involution (`(-1)^{a*b}`), yielding `coverIso sX U V n`.
--   - Explicit prism homotopy proving `(refinementMap ρ).mapH n = coverIso sX U V n`.
--   - Transitive cocycle laws `coverIso_self`, `coverIso_symm`, `coverIso_trans`.
--   5. **Canonical algebraic de Rham cohomology `H_dR sX hX n`** with canonical cover identification
--   `H_dR_equiv` and functorial pullback `H_dR_pullback` (`id`, `comp`, compatible with
--   `pullbackChainMap`).
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Complex.lean

import Definitions.hex_dd.hex_f7.Def_HodgeComputerFormal_CechDeRham_Core
import Definitions.hex_61.hex_ec.Def_HodgeComputerFormal_CechDeRham_BicomplexAPI
import Definitions.hex_8e.hex_cf.Def_HodgeComputerFormal_CechDeRham_LocalAPI

/-!
# Concrete Finite-Cover Čech–de Rham Cohomology & Cover Independence

Over an arbitrary commutative base ring `K`, this module establishes:
1. **Finite affine covers `FinAffineCover X`** on separated `K`-schemes, intersections,
   compactness, affine single-open cover, and refinement of preimages under any morphism.
2. **Čech–de Rham bicomplex `cechDeRhamBicomplex sX U`** and total complex
   `cechDeRhamComplex sX U`, plus `cechDeRhamAug_isQuasiIso` for affine schemes.
3. **Refinement maps `refinementMap` & pullback chain maps `pullbackChainMap`.**
4. **Double-Čech bicomplex `doubleCechBicomplex sX U V` & Cover Independence:**
   - `doubleCechIncl_isQuasiIso` (columns exact by `cechAugExact_of_affine` + `augToTot_isQuasiIso`).
   - `doubleCechSwap` involution (`(-1)^{a*b}`), yielding `coverIso sX U V n`.
   - Explicit prism homotopy proving `(refinementMap ρ).mapH n = coverIso sX U V n`.
   - Transitive cocycle laws `coverIso_self`, `coverIso_symm`, `coverIso_trans`.
5. **Canonical algebraic de Rham cohomology `H_dR sX hX n`** with canonical cover identification
   `H_dR_equiv` and functorial pullback `H_dR_pullback` (`id`, `comp`, compatible with
   `pullbackChainMap`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [CommRing K]

/-! ## Part 1: Finite Affine Covers of Separated Schemes -/

/-- A finite affine open cover of a scheme `X`. -/
structure FinAffineCover (X : Scheme.{u}) where
  m : ℕ
  open_ : Fin m → X.Opens
  isAffine : ∀ i : Fin m, IsAffineOpen (open_ i)
  covers : ⨆ i : Fin m, open_ i = ⊤

namespace FinAffineCover

/-- Finite intersection `U_{α 0} ∩ … ∩ U_{α q}` of opens in a cover `U`. -/
abbrev inter {X : Scheme.{u}} (U : FinAffineCover X) {q : ℕ}
    (α : Fin (q + 1) → Fin U.m) : X.Opens :=
  opensInter U.open_ α

lemma inter_isAffine {X : Scheme.{u}} [X.IsSeparated] (U : FinAffineCover X)
    {q : ℕ} (α : Fin (q + 1) → Fin U.m) : IsAffineOpen (U.inter α) :=
  IsAffineOpen.iInf fun k => U.isAffine (α k)

/-- The trivial 1-open cover of an affine scheme `X`. -/
def ofAffine (X : Scheme.{u}) [IsAffine X] : FinAffineCover X where
  m := 1
  open_ := fun _ => ⊤
  isAffine := fun _ => isAffineOpen_top X
  covers := by
    refine le_antisymm le_top ?_
    exact le_iSup (fun _ : Fin 1 => (⊤ : X.Opens)) 0

/-- Common refinement `U ∩ V` of two finite affine covers on a separated scheme. -/
def interCover {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X) : FinAffineCover X where
  m := U.m * V.m
  open_ := fun k =>
    let ij := finProdFinEquiv.symm k
    U.open_ ij.1 ⊓ V.open_ ij.2
  isAffine := fun k =>
    let ij := finProdFinEquiv.symm k
    (U.isAffine ij.1).inf (V.isAffine ij.2)
  covers := by
    refine le_antisymm le_top ?_
    intro x _
    have hxU : x ∈ ⨆ i : Fin U.m, U.open_ i := by rw [U.covers]; trivial
    have hxV : x ∈ ⨆ j : Fin V.m, V.open_ j := by rw [V.covers]; trivial
    rw [Opens.mem_iSup] at hxU hxV ⊢
    obtain ⟨i, hi⟩ := hxU
    obtain ⟨j, hj⟩ := hxV
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    simpa [Equiv.symm_apply_apply] using And.intro hi hj

/-- First refinement projection `U ∩ V → U`. -/
def interCoverLeft {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X) :
    Fin (U.interCover V).m → Fin U.m :=
  fun k => (finProdFinEquiv.symm k).1

lemma interCoverLeft_le {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X)
    (k : Fin (U.interCover V).m) :
    (U.interCover V).open_ k ≤ U.open_ (U.interCoverLeft V k) :=
  inf_le_left

/-- Second refinement projection `U ∩ V → V`. -/
def interCoverRight {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X) :
    Fin (U.interCover V).m → Fin V.m :=
  fun k => (finProdFinEquiv.symm k).2

lemma interCoverRight_le {X : Scheme.{u}} [X.IsSeparated] (U V : FinAffineCover X)
    (k : Fin (U.interCover V).m) :
    (U.interCover V).open_ k ≤ V.open_ (U.interCoverRight V k) :=
  inf_le_right

/-- Any scheme admitting a finite affine open cover is compact (quasi-compact). -/
lemma compactSpace {X : Scheme.{u}} (U : FinAffineCover X) : CompactSpace X := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set X) = ⋃ i : Fin U.m, (U.open_ i : Set X) := by
    have h := congrArg (fun W : X.Opens => (W : Set X)) U.covers.symm
    simpa [Opens.coe_iSup] using h
  rw [huniv]
  exact isCompact_iUnion fun i => (U.isAffine i).isCompact

/-- Any morphism `f : X ⟶ Y` from a scheme admitting a finite affine cover admits a finite affine
cover `U` of `X` refining the preimage `f ⁻¹ᵁ V` of any finite affine cover `V` of `Y`. -/
lemma exists_refining_preimage {X Y : Scheme.{u}} (hX : Nonempty (FinAffineCover X))
    (f : X ⟶ Y) (V : FinAffineCover Y) :
    ∃ (U : FinAffineCover X) (ρ : Fin U.m → Fin V.m),
      ∀ i : Fin U.m, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i) := by
  have : CompactSpace X := (Classical.choice hX).compactSpace
  have hpt : ∀ x : X, ∃ (j : Fin V.m) (W : X.Opens),
      IsAffineOpen W ∧ x ∈ W ∧ W ≤ f ⁻¹ᵁ V.open_ j := by
    intro x
    have hfx : f x ∈ ⨆ j : Fin V.m, V.open_ j := by rw [V.covers]; trivial
    rw [Opens.mem_iSup] at hfx
    obtain ⟨j, hj⟩ := hfx
    obtain ⟨W, hWaff, hxW, hWsub⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V.open_ j) hj
    exact ⟨j, W, hWaff, hxW, hWsub⟩
  choose idx op haff hmem hle using hpt
  obtain ⟨t, ht⟩ := CompactSpace.isCompact_univ.elim_finite_subcover
    (fun x : X => (op x : Set X)) (fun x => (op x).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  let e : Fin t.card ≃ t := (finCongr (Fintype.card_coe t).symm).trans (Fintype.equivFin t).symm
  refine ⟨{
    m := t.card
    open_ := fun i => op (e i).1
    isAffine := fun i => haff (e i).1
    covers := by
      refine le_antisymm le_top ?_
      intro x _
      have hx := ht (Set.mem_univ x)
      simp only [Set.mem_iUnion, exists_prop] at hx
      obtain ⟨y, hyt, hxy⟩ := hx
      rw [Opens.mem_iSup]
      exact ⟨e.symm ⟨y, hyt⟩, by simpa using hxy⟩
  }, fun i => idx (e i).1, fun i => hle (e i).1⟩

end FinAffineCover

/-! ## Part 2: Čech–de Rham Bicomplex & Total Complex -/

section CechDeRham

variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Pointwise exterior derivative on degree-`(p, q)` Čech cochains. -/
def cechDeRhamDH (U : FinAffineCover X) (p q : ℕ) :
    cechObj sX U.open_ p q →ₗ[K] cechObj sX U.open_ (p + 1) q where
  toFun c α := deRhamDiff K (Sec sX (U.inter α)) p (c α)
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' r c := by funext α; exact map_smul (deRhamDiff K (Sec sX (U.inter α)) p) r (c α)

/-- The Čech–de Rham bicomplex `B^{p, q} = C^q(U, Ω^p)` of a finite affine cover `U`. -/
def cechDeRhamBicomplex (U : FinAffineCover X) : KBicomplex.{u, u} K where
  obj p q := cechObj sX U.open_ p q
  dH p q := cechDeRhamDH sX U p q
  dV p q := cechDiff sX U.open_ p q
  dH_dH p q := by
    refine LinearMap.ext fun c => ?_
    funext α
    exact LinearMap.congr_fun (deRhamDiff_comp_eq_zero K (Sec sX (U.inter α)) p) (c α)
  dV_dV p q := cechDiff_comp_cechDiff sX U.open_ p q
  comm p q := by
    refine LinearMap.ext fun c => ?_
    funext α
    change ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
        deRhamSecRes sX (opensInter_le_face U.open_ α k) (p + 1)
          (deRhamDiff K (Sec sX (U.inter (α ∘ k.succAbove))) p (c (α ∘ k.succAbove))) =
      deRhamDiff K (Sec sX (U.inter α)) p
        (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.1 •
          deRhamSecRes sX (opensInter_le_face U.open_ α k) p (c (α ∘ k.succAbove)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, deRhamMap_diff]

/-- The total Čech–de Rham cochain complex `Tot(C•(U, Ω•))`. -/
def cechDeRhamComplex (U : FinAffineCover X) : KComplex.{u, u} K :=
  (cechDeRhamBicomplex sX U).tot

/-- For an affine scheme `X`, augmentation `Ω•(X) → Tot(C•(U, Ω•))` is a chain map. -/
def cechDeRhamAug (U : FinAffineCover X) :
    KChainMap (deRhamComplex K (Sec sX ⊤)) (cechDeRhamComplex sX U) :=
  (cechDeRhamBicomplex sX U).augToTot
    (fun p => deRhamModule K (Sec sX ⊤) p)
    (fun p => deRhamDiff K (Sec sX ⊤) p)
    (fun p => deRhamDiff_comp_eq_zero K (Sec sX ⊤) p)
    (fun p => cechAug sX U.open_ ⊤ (fun _ => le_top) p)
    (fun p => by
      refine LinearMap.ext fun ω => ?_
      funext α
      exact (deRhamMap_diff (secRes sX (opensInter_le_of_le (fun _ => le_top) α)) p ω).symm)
    (fun p => cechDiff_comp_cechAug sX U.open_ ⊤ (fun _ => le_top) p)

/-- **Affine Acyclicity:** For any affine `K`-scheme `X` and any finite affine cover `U` of `X`,
`Ω•(X) → Tot(C•(U, Ω•))` is a quasi-isomorphism! -/
theorem cechDeRhamAug_isQuasiIso [IsAffine X] (U : FinAffineCover X) :
    (cechDeRhamAug sX U).IsQuasiIso := by
  have hex : ∀ p, CechAugExact sX U.open_ ⊤ (fun _ => le_top) p := fun p => by
    have h := cechAugExact_of_affine sX (isAffineOpen_top X) U.open_ U.isAffine U.covers p
    exact h
  exact (cechDeRhamBicomplex sX U).augToTot_isQuasiIso
    (fun p => deRhamModule K (Sec sX ⊤) p)
    (fun p => deRhamDiff K (Sec sX ⊤) p)
    (fun p => deRhamDiff_comp_eq_zero K (Sec sX ⊤) p)
    (fun p => cechAug sX U.open_ ⊤ (fun _ => le_top) p)
    (fun p => by
      refine LinearMap.ext fun ω => ?_
      funext α
      exact (deRhamMap_diff (secRes sX (opensInter_le_of_le (fun _ => le_top) α)) p ω).symm)
    (fun p => cechDiff_comp_cechAug sX U.open_ ⊤ (fun _ => le_top) p)
    (fun p => (hex p).inj)
    (fun p => (hex p).exact0)
    (fun p q => (hex p).exactSucc q)

end CechDeRham

/-! ## Part 3: Refinement Maps & Pullback Chain Maps -/

section Maps

/-- Pullback of Čech–de Rham cochains along a `K`-morphism `f : X ⟶ Y` and a cover refinement
`ρ : Fin U.m → Fin V.m` with `U_i ≤ f ⁻¹ᵁ V_{ρ i}`. -/
def pullbackChainMap {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    (U : FinAffineCover X) (V : FinAffineCover Y) (ρ : Fin U.m → Fin V.m)
    (hρ : ∀ i : Fin U.m, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ i)) :
    KChainMap (cechDeRhamComplex sY V) (cechDeRhamComplex sX U) := by
  have hinter : ∀ {q : ℕ} (α : Fin (q + 1) → Fin U.m), U.inter α ≤ f ⁻¹ᵁ V.inter (ρ ∘ α) := by
    intro q α x hx
    rw [Scheme.Hom.mem_preimage]
    simp only [FinAffineCover.inter, mem_opensInter] at hx ⊢
    intro k
    exact hρ (α k) (hx k)
  let mapB : ∀ (n : ℕ), (cechDeRhamBicomplex sY V).totObj n →ₗ[K]
      (cechDeRhamBicomplex sX U).totObj n := fun n =>
    { toFun := fun c p q h α =>
        deRhamMap (secPullback hf (hinter α)) p (c p q h (ρ ∘ α))
      map_add' := fun _ _ => by funext p q h α; exact map_add _ _ _
      map_smul' := fun r c => by
        funext p q h α
        exact map_smul (deRhamMap (secPullback hf (hinter α)) p) r (c p q h (ρ ∘ α)) }
  refine {
    f := fun n => match n with
      | Int.ofNat m => mapB m
      | Int.negSucc _ => 0
    comm := fun n => match n with
      | Int.ofNat m => by
        refine LinearMap.ext fun (c : (cechDeRhamBicomplex sY V).totObj m) => ?_
        funext p q h α
        have hdp : p + q = m + 1 := h.down
        have hcomp_face : ∀ {q' : ℕ} (β : Fin (q' + 2) → Fin U.m) (k : Fin (q' + 2)),
            (secRes sX (opensInter_le_face U.open_ β k)).comp
              (secPullback hf (hinter (β ∘ k.succAbove))) =
            (secPullback hf (hinter β)).comp
              (secRes sY (opensInter_le_face V.open_ (ρ ∘ β) k)) := by
          intro q' β k
          ext a
          change (f.appLE _ _ _ ≫ X.presheaf.map _).hom a =
            (Y.presheaf.map _ ≫ f.appLE _ _ _).hom a
          rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
          rfl
        change (cechDeRhamBicomplex sX U).totD m (mapB m c) p q h α =
          deRhamMap (secPullback hf (hinter α)) p
            ((cechDeRhamBicomplex sY V).totD m c p q h (ρ ∘ α))
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            rw [KBicomplex.totD_zero_succ, KBicomplex.totD_zero_succ]
            change ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                deRhamSecRes sX (opensInter_le_face U.open_ α k) 0
                  (deRhamMap (secPullback hf (hinter (α ∘ k.succAbove))) 0
                    (c 0 q' ⟨by omega⟩ (ρ ∘ α ∘ k.succAbove))) =
              deRhamMap (secPullback hf (hinter α)) 0
                (∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                  deRhamSecRes sY (opensInter_le_face V.open_ (ρ ∘ α) k) 0
                    (c 0 q' ⟨by omega⟩ ((ρ ∘ α) ∘ k.succAbove)))
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_zsmul]
            congr 1
            change ((deRhamSecRes sX (opensInter_le_face U.open_ α k) 0).comp
                (deRhamMap (secPullback hf (hinter (α ∘ k.succAbove))) 0)) _ =
              ((deRhamMap (secPullback hf (hinter α)) 0).comp
                (deRhamSecRes sY (opensInter_le_face V.open_ (ρ ∘ α) k) 0)) _
            rw [deRhamSecRes, deRhamSecRes, ← deRhamMap_comp, ← deRhamMap_comp, hcomp_face α k]
            rfl
        | succ p' =>
          cases q with
          | zero =>
            rw [KBicomplex.totD_succ_zero, KBicomplex.totD_succ_zero]
            change deRhamDiff K _ p'
                (deRhamMap (secPullback hf (hinter α)) p' (c p' 0 ⟨by omega⟩ (ρ ∘ α))) =
              deRhamMap (secPullback hf (hinter α)) (p' + 1)
                (deRhamDiff K _ p' (c p' 0 ⟨by omega⟩ (ρ ∘ α)))
            exact (deRhamMap_diff _ p' _).symm
          | succ q' =>
            rw [KBicomplex.totD_succ_succ, KBicomplex.totD_succ_succ]
            change deRhamDiff K _ p'
                (deRhamMap (secPullback hf (hinter α)) p' (c p' (q' + 1) ⟨by omega⟩ (ρ ∘ α))) +
              (-1 : ℤ) ^ (p' + 1) •
                ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                  deRhamSecRes sX (opensInter_le_face U.open_ α k) (p' + 1)
                    (deRhamMap (secPullback hf (hinter (α ∘ k.succAbove))) (p' + 1)
                      (c (p' + 1) q' ⟨by omega⟩ (ρ ∘ α ∘ k.succAbove))) =
              deRhamMap (secPullback hf (hinter α)) (p' + 1)
                (deRhamDiff K _ p' (c p' (q' + 1) ⟨by omega⟩ (ρ ∘ α)) +
                  (-1 : ℤ) ^ (p' + 1) •
                    ∑ k : Fin (q' + 2), (-1 : ℤ) ^ k.1 •
                      deRhamSecRes sY (opensInter_le_face V.open_ (ρ ∘ α) k) (p' + 1)
                        (c (p' + 1) q' ⟨by omega⟩ ((ρ ∘ α) ∘ k.succAbove)))
            rw [map_add, map_zsmul, map_sum, ← deRhamMap_diff]
            congr 2
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_zsmul]
            congr 1
            change ((deRhamSecRes sX (opensInter_le_face U.open_ α k) (p' + 1)).comp
                (deRhamMap (secPullback hf (hinter (α ∘ k.succAbove))) (p' + 1))) _ =
              ((deRhamMap (secPullback hf (hinter α)) (p' + 1)).comp
                (deRhamSecRes sY (opensInter_le_face V.open_ (ρ ∘ α) k) (p' + 1))) _
            rw [deRhamSecRes, deRhamSecRes, ← deRhamMap_comp, ← deRhamMap_comp, hcomp_face α k]
            rfl
      | Int.negSucc 0 => LinearMap.ext fun _ => by
        funext p q h α
        change (0 : deRhamSec sX (U.inter α) p) =
          deRhamMap (secPullback hf (hinter α)) p 0
        exact (map_zero _).symm
      | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl }

/-- Refinement chain map `C(U) → C(V)` when `V` refines `U` (`V_j ≤ U_{ρ j}`). -/
def refinementMap {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j)) :
    KChainMap (cechDeRhamComplex sX U) (cechDeRhamComplex sX V) :=
  pullbackChainMap (f := 𝟙 X) (Category.id_comp sX) V U ρ (fun j => hρ j)

lemma refinementMap_apply {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m)
    (hρ : ∀ j : Fin V.m, V.open_ j ≤ U.open_ (ρ j))
    (m p q : ℕ) (h : PLift (p + q = m))
    (c : (cechDeRhamBicomplex sX U).totObj m) (β : Fin (q + 1) → Fin V.m) :
    (refinementMap sX U V ρ hρ).f (Int.ofNat m) c p q h β =
      deRhamSecRes sX
        ((le_iInf fun k => (opensInter_le V.open_ β k).trans (hρ (β k))) :
          V.inter β ≤ opensInter U.open_ (ρ ∘ β)) p
        (c p q h (ρ ∘ β)) := by
  have heq : secPullback (f := 𝟙 X) (Category.id_comp sX)
      ((le_iInf fun k => (opensInter_le V.open_ β k).trans (hρ (β k))) :
        V.inter β ≤ 𝟙 X ⁻¹ᵁ opensInter U.open_ (ρ ∘ β)) =
      secRes sX
        ((le_iInf fun k => (opensInter_le V.open_ β k).trans (hρ (β k))) :
          V.inter β ≤ opensInter U.open_ (ρ ∘ β)) := by
    ext a
    change (Scheme.Hom.appLE (𝟙 X) _ _ _).hom a = (X.presheaf.map _).hom a
    simp only [Scheme.Hom.appLE]
    change (𝟙 _ ≫ X.presheaf.map _).hom a = (X.presheaf.map _).hom a
    rw [Category.id_comp]
    rfl
  exact congrArg (fun φ => deRhamMap φ p (c p q h (ρ ∘ β))) heq

lemma refinementMap_id {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U : FinAffineCover X) :
    refinementMap sX U U id (fun _ => le_refl _) = KChainMap.id (cechDeRhamComplex sX U) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat m =>
    refine LinearMap.ext fun (c : (cechDeRhamBicomplex sX U).totObj m) => ?_
    funext p q h α
    change (refinementMap sX U U id (fun _ => le_refl _)).f (Int.ofNat m) c p q h α = c p q h α
    rw [refinementMap_apply]
    exact LinearMap.congr_fun (deRhamSecRes_id sX (U.inter α) p) (c p q h α)
  | negSucc _ => exact LinearMap.ext fun _ => rfl

lemma pullbackChainMap_comp {X Y Z : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (U : FinAffineCover X) (V : FinAffineCover Y) (W : FinAffineCover Z)
    (ρ₁ : Fin U.m → Fin V.m) (hρ₁ : ∀ i, U.open_ i ≤ f ⁻¹ᵁ V.open_ (ρ₁ i))
    (ρ₂ : Fin V.m → Fin W.m) (hρ₂ : ∀ j, V.open_ j ≤ g ⁻¹ᵁ W.open_ (ρ₂ j)) :
    (pullbackChainMap hf U V ρ₁ hρ₁).comp (pullbackChainMap hg V W ρ₂ hρ₂) =
      pullbackChainMap (f := f ≫ g) (by rw [Category.assoc, hg, hf]) U W (ρ₂ ∘ ρ₁)
        (fun i => (hρ₁ i).trans (by intro x hx; exact hρ₂ (ρ₁ i) hx)) := by
  apply KChainMap.ext
  intro n
  cases n with
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    change ((deRhamMap (secPullback hf _) p).comp (deRhamMap (secPullback hg _) p))
        (c p q h (ρ₂ ∘ ρ₁ ∘ α)) =
      deRhamMap (secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf]) _) p
        (c p q h ((ρ₂ ∘ ρ₁) ∘ α))
    rw [← deRhamMap_comp]
    refine congrArg (fun φ => deRhamMap φ p (c p q h ((ρ₂ ∘ ρ₁) ∘ α))) ?_
    ext a
    change (g.appLE _ _ _ ≫ f.appLE _ _ _).hom a = ((f ≫ g).appLE _ _ _).hom a
    rw [Scheme.Hom.appLE, Category.assoc, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
        ← Category.assoc, ← Scheme.Hom.comp_app]
    rfl
  | negSucc _ => exact LinearMap.ext fun _ => rfl

lemma refinementMap_comp {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U V W : FinAffineCover X)
    (ρ₁ : Fin V.m → Fin U.m) (hρ₁ : ∀ j, V.open_ j ≤ U.open_ (ρ₁ j))
    (ρ₂ : Fin W.m → Fin V.m) (hρ₂ : ∀ k, W.open_ k ≤ V.open_ (ρ₂ k)) :
    (refinementMap sX V W ρ₂ hρ₂).comp (refinementMap sX U V ρ₁ hρ₁) =
      refinementMap sX U W (ρ₁ ∘ ρ₂) (fun k => (hρ₂ k).trans (hρ₁ (ρ₂ k))) := by
  have h := pullbackChainMap_comp (f := 𝟙 X) (g := 𝟙 X) (Category.id_comp sX) (Category.id_comp sX)
    W V U ρ₂ hρ₂ ρ₁ hρ₁
  simpa [refinementMap] using h

end Maps

/-! ## Part 4: Double-Čech Bicomplex, Cover Independence & Canonical `H_dR` -/

section CoverIndependence

variable {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))

/-- Degree-`(r, b)` object of the double-Čech–de Rham bicomplex `E(U, V)`:
`p + a = r` is the Čech–de Rham degree along `U`, and `b` is the Čech degree along `V`. -/
abbrev doubleCechObj (U V : FinAffineCover X) (r b : ℕ) : Type u :=
  ∀ (p a : ℕ), PLift (p + a = r) →
    (α : Fin (a + 1) → Fin U.m) → (β : Fin (b + 1) → Fin V.m) →
      deRhamSec sX (U.inter α ⊓ V.inter β) p

instance doubleCechObj.addCommGroup (U V : FinAffineCover X) (r b : ℕ) :
    AddCommGroup (doubleCechObj sX U V r b) :=
  Pi.addCommGroup

instance doubleCechObj.module (U V : FinAffineCover X) (r b : ℕ) :
    Module K (doubleCechObj sX U V r b) :=
  Pi.module _ _ K

/-- Horizontal differential `dH : E(U, V)^{r, b} → E(U, V)^{r+1, b}` (total differential along `U`
on each fixed `V_β`). -/
def doubleCechDH (U V : FinAffineCover X) (r b : ℕ) :
    doubleCechObj sX U V r b →ₗ[K] doubleCechObj sX U V (r + 1) b where
  toFun x p a h α β :=
    have hd : p + a = r + 1 := h.down
    match p, a with
    | 0, 0 => 0
    | 0, a' + 1 =>
      ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
        deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
          (x 0 a' ⟨by omega⟩ (α ∘ i.succAbove) β)
    | p' + 1, 0 =>
      deRhamDiff K (Sec sX (U.inter α ⊓ V.inter β)) p' (x p' 0 ⟨by omega⟩ α β)
    | p' + 1, a' + 1 =>
      deRhamDiff K (Sec sX (U.inter α ⊓ V.inter β)) p' (x p' (a' + 1) ⟨by omega⟩ α β) +
        (-1 : ℤ) ^ (p' + 1) •
          ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i))
              (p' + 1) (x (p' + 1) a' ⟨by omega⟩ (α ∘ i.succAbove) β)
  map_add' x y := by
    funext p a h α β
    cases p with
    | zero =>
      cases a with
      | zero => exact (add_zero 0).symm
      | succ a' =>
        have h' : 0 + a' = r := by have := h.down; omega
        change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) β + y 0 a' ⟨h'⟩ (α ∘ i.succAbove) β) =
          (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) β)) +
          (∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (y 0 a' ⟨h'⟩ (α ∘ i.succAbove) β))
        simp_rw [map_add, smul_add, Finset.sum_add_distrib]
    | succ p' =>
      cases a with
      | zero => exact map_add _ _ _
      | succ a' =>
        have h1 : p' + (a' + 1) = r := by have := h.down; omega
        have h2 : (p' + 1) + a' = r := by have := h.down; omega
        change deRhamDiff K _ p' (x p' (a' + 1) ⟨h1⟩ α β + y p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β + y (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β) =
          (deRhamDiff K _ p' (x p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β)) +
          (deRhamDiff K _ p' (y p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (y (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β))
        simp_rw [map_add, smul_add, Finset.sum_add_distrib, smul_add]
        abel
  map_smul' k x := by
    funext p a h α β
    cases p with
    | zero =>
      cases a with
      | zero => exact (smul_zero k).symm
      | succ a' =>
        have h' : 0 + a' = r := by have := h.down; omega
        change ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (k • x 0 a' ⟨h'⟩ (α ∘ i.succAbove) β) =
          k • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
            deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) 0
              (x 0 a' ⟨h'⟩ (α ∘ i.succAbove) β)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]
    | succ p' =>
      cases a with
      | zero => exact map_smul (deRhamDiff K _ p') k _
      | succ a' =>
        have h1 : p' + (a' + 1) = r := by have := h.down; omega
        have h2 : (p' + 1) + a' = r := by have := h.down; omega
        change deRhamDiff K _ p' (k • x p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (k • x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β) =
          k • (deRhamDiff K _ p' (x p' (a' + 1) ⟨h1⟩ α β) +
            (-1 : ℤ) ^ (p' + 1) • ∑ i : Fin (a' + 2), (-1 : ℤ) ^ i.1 •
              deRhamSecRes sX (inf_le_inf_right (V.inter β) (opensInter_le_face U.open_ α i)) (p' + 1)
                (x (p' + 1) a' ⟨h2⟩ (α ∘ i.succAbove) β))
        rw [smul_add, map_smul, smul_comm k ((-1 : ℤ) ^ (p' + 1))]
        congr 2
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_comm]

/-- Vertical differential `dV : E(U, V)^{r, b} → E(U, V)^{r, b+1}` (Čech differential along `V`). -/
def doubleCechDV (U V : FinAffineCover X) (r b : ℕ) :
    doubleCechObj sX U V r b →ₗ[K] doubleCechObj sX U V r (b + 1) where
  toFun x p a h α β :=
    ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
      deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
        (x p a h α (β ∘ j.succAbove))
  map_add' x y := by
    funext p a h α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (x p a h α (β ∘ j.succAbove) + y p a h α (β ∘ j.succAbove)) =
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (x p a h α (β ∘ j.succAbove))) +
      (∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (y p a h α (β ∘ j.succAbove)))
    simp_rw [map_add, smul_add, Finset.sum_add_distrib]
  map_smul' k x := by
    funext p a h α β
    change ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (k • x p a h α (β ∘ j.succAbove)) =
      k • ∑ j : Fin (b + 2), (-1 : ℤ) ^ j.1 •
        deRhamSecRes sX (inf_le_inf_left (U.inter α) (opensInter_le_face V.open_ β j)) p
          (x p a h α (β ∘ j.succAbove))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_comm]

/-- Helper: `opensInter (fun i => U_i ⊓ W) α = U.inter α ⊓ W`. -/
lemma opensInter_inf_right {m : ℕ} (U : Fin m → X.Opens) (W : X.Opens)
    {q : ℕ} (α : Fin (q + 1) → Fin m) :
    opensInter (fun i => U i ⊓ W) α = opensInter U α ⊓ W :=
  opensInter_inf_right_fam U W α

/-- Helper: `opensInter (fun j => W ⊓ V_j) β = W ⊓ V.inter β`. -/
lemma opensInter_inf_left {m : ℕ} (W : X.Opens) (V : Fin m → X.Opens)
    {q : ℕ} (β : Fin (q + 1) → Fin m) :
    opensInter (fun j => W ⊓ V j) β = W ⊓ opensInter V β :=
  opensInter_inf_left_fam W V β

end CoverIndependence

/-- Bicomplex differential laws (`dH² = 0`, `dV² = 0`, `dV ∘ dH = dH ∘ dV`) for the double-Čech bicomplex. -/
structure DoubleCechLaws : Prop where
  dH_dH : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U V : FinAffineCover X) (r b : ℕ),
    (doubleCechDH sX U V (r + 1) b).comp (doubleCechDH sX U V r b) = 0
  dV_dV : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U V : FinAffineCover X) (r b : ℕ),
    (doubleCechDV sX U V r (b + 1)).comp (doubleCechDV sX U V r b) = 0
  comm : ∀ {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U V : FinAffineCover X) (r b : ℕ),
    (doubleCechDV sX U V (r + 1) b).comp (doubleCechDH sX U V r b) =
      (doubleCechDH sX U V r (b + 1)).comp (doubleCechDV sX U V r b)

end HodgeComputer.CechDeRham


