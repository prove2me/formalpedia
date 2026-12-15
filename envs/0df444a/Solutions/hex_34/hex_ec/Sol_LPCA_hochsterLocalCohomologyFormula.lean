-- Prove2me | solution 1 for LPCA.hochsterLocalCohomologyFormula
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-15T00:55:37.583866+00:00
-- url     : https://prove2.me/submissions/3f295875-5ad5-458f-a586-89c64d9aa3c2

import Definitions.hex_65.hex_73.Def_LPCA_Solutions_LPCA_HochsterPersistence_Defs

set_option autoImplicit false

open LPCA

open CategoryTheory

/-! Theorem 2.8 (Hochster's formula, multidegreewise form and vanishing).
Isomorphism: published `canonicalHochsterSupportPieceIso`.
Non-face vanishing: copied verbatim from `Solutions/LPCA_HochsterNonfaceVanishing.lean`
(only `localizationCriterion_negativeSupport_subset` of that file is published).
Positive-support vanishing: the explicit contracting homotopy of the accepted solution of
`LPCA.coordinatePersistentHochster` (namespace `LPCA.PositiveVanishing`, verbatim), built on
the published contraction identity `Proofs.BassLyubeznik.SignedCore.hc_inc_sum`. -/

namespace LPCA

open CategoryTheory CategoryTheory.Limits

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]

theorem negativeSupport_face_of_localizationCriterion
    (K : Complex V) (F : Finset V) (a : V → ℤ)
    (h : LocalizationCriterion K F a) : negativeSupport a ∈ K.faces :=
  K.down_closed h.2
    ((localizationCriterion_negativeSupport_subset K F a h).trans Finset.subset_union_right)

theorem nonfaceCechBasis_isEmpty (K : Complex V) (T : Finset V) (a : V → ℤ)
    (p : ℕ) (ha : negativeSupport a ∉ K.faces) : IsEmpty (CechBasis K T a p) :=
  ⟨fun F => ha (negativeSupport_face_of_localizationCriterion K F.1 a F.2.2.2)⟩

variable (k : Type u) [Field k]

theorem nonfaceActualTerm_subsingleton (K : Complex V) (T : Finset V) (a : V → ℤ)
    (p : ℕ) (ha : negativeSupport a ∉ K.faces) :
    Subsingleton (LocalizedCechTerm k K T a p) := by
  haveI := nonfaceCechBasis_isEmpty K T a p ha
  constructor
  intro x y
  apply (actualTermEquivModel k K T a p).injective
  exact Subsingleton.elim _ _

theorem nonfaceCechComplex_isZero (rank : V ↪ ℕ) (K : Complex V) (T : Finset V)
    (a : V → ℤ) (ha : negativeSupport a ∉ K.faces) :
    IsZero (localizedCechComplex k rank K T a) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro p
  haveI : Subsingleton ((localizedCechComplex k rank K T a).X p) :=
    nonfaceActualTerm_subsingleton k K T a p ha
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

theorem nonfaceCechCohomology_isZero (rank : V ↪ ℕ) (K : Complex V) (T : Finset V)
    (a : V → ℤ) (q : ℕ) (ha : negativeSupport a ∉ K.faces) :
    IsZero (localizedCechCohomology k rank K T a q) :=
  Functor.map_isZero
    (HomologicalComplex.homologyFunctor (ModuleCat k) (ComplexShape.up ℕ) q)
    (nonfaceCechComplex_isZero k rank K T a ha)

theorem nonfaceSupportPiece_isZero (rank : V ↪ ℕ) (K : Complex V) (T : Finset V)
    (a : V → ℤ) (q : ℕ) (ha : negativeSupport a ∉ K.faces) :
    IsZero (ModuleCat.of k (supportCohomologyPiece k rank K T a q)) :=
  (nonfaceCechCohomology_isZero k rank K T a q ha).of_iso
    (supportCohomologyPieceIso k rank K T a q)

theorem nonfaceSupportPiece_eq_bot (rank : V ↪ ℕ) (K : Complex V) (T : Finset V)
    (a : V → ℤ) (q : ℕ) (ha : negativeSupport a ∉ K.faces) :
    supportCohomologyPiece k rank K T a q = ⊥ := by
  haveI : Subsingleton (supportCohomologyPiece k rank K T a q) :=
    ModuleCat.isZero_iff_subsingleton.mp (nonfaceSupportPiece_isZero k rank K T a q ha)
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨x, hx⟩ : supportCohomologyPiece k rank K T a q) 0)

end LPCA

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace LPCA.PositiveVanishing

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- The faces indexing the degree-`a` Čech terms with support `T`, in all cardinalities. -/
def fam (K : Complex V) (T : Finset V) (a : V → ℤ) (B : Finset V) : Prop :=
  B ⊆ T ∧ LocalizationCriterion K B a

theorem fam_toggle (K : Complex V) (T : Finset V) (a : V → ℤ) (j : V)
    (hjT : j ∈ T) (hj : 0 < a j) (B : Finset V) :
    fam K T a B ↔ fam K T a (insert j B) := by
  have hpos : j ∈ positiveSupport a := by simp [positiveSupport, hj]
  have hU : positiveSupport a ∪ insert j B = positiveSupport a ∪ B := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl hpos
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  unfold fam LocalizationCriterion
  constructor
  · rintro ⟨hBT, hnn, hface⟩
    refine ⟨Finset.insert_subset hjT hBT, ?_, ?_⟩
    · intro l hl
      exact hnn l (fun h => hl (Finset.mem_insert_of_mem h))
    · rw [hU]; exact hface
  · rintro ⟨hBT, hnn, hface⟩
    refine ⟨(Finset.subset_insert j B).trans hBT, ?_, ?_⟩
    · intro l hl
      by_cases hlj : l = j
      · subst hlj; exact hj.le
      · exact hnn l (by simp [hlj, hl])
    · rw [hU] at hface; exact hface

theorem contraction_coeff (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (hjT : j ∈ T) (hj : 0 < a j) (X F : Finset V)
    (hX : fam K T a X) (hF : fam K T a F) [DecidablePred (fam K T a)] :
    ∑ C ∈ (Finset.univ : Finset (Finset V)).filter (fam K T a),
      (insertionCoefficient k rank j X C * cechCoefficient k rank C F +
        cechCoefficient k rank X C * insertionCoefficient k rank j C F) =
      if X = F then 1 else 0 := by
  let decV : DecidableEq V := inferInstance
  let orderV : LinearOrder V := LinearOrder.lift' rank rank.injective
  let _ : LinearOrder V := {
    orderV with
    toDecidableEq := decV
    compare := fun v w => @compareOfLessAndEq V v w orderV.toLT (orderV.toDecidableLT v w) decV
    compare_eq_compareOfLessAndEq := by intro v w; rfl }
  have hinc : ∀ B C : Finset V, cechCoefficient k rank B C =
      Proofs.BassLyubeznik.SignedCore.inc k B C := fun _ _ => rfl
  have hins : ∀ B C : Finset V, insertionCoefficient k rank j B C =
      Proofs.BassLyubeznik.SignedCore.hc k j B C := fun _ _ => rfl
  have hsum := Proofs.BassLyubeznik.SignedCore.hc_inc_sum
    (k := k) (j := j) (𝓕 := fam K T a)
    (fam_toggle K T a j hjT hj) hX hF
  simpa only [← hinc, ← hins] using hsum

theorem sum_filter_eq_sum_basis (K : Complex V) (T : Finset V) (a : V → ℤ) (n : ℕ)
    [DecidablePred (fam K T a)] (g : Finset V → k)
    (hg : ∀ C, fam K T a C → C.card ≠ n → g C = 0) :
    ∑ C ∈ (Finset.univ : Finset (Finset V)).filter (fam K T a), g C =
      ∑ C : CechBasis K T a n, g C.1 := by
  classical
  have hmem : ∀ C : Finset V,
      C ∈ (Finset.univ : Finset (Finset V)).filter
          (fun C => C ⊆ T ∧ C.card = n ∧ LocalizationCriterion K C a) ↔
        (C ⊆ T ∧ C.card = n ∧ LocalizationCriterion K C a) := by
    intro C; simp
  rw [← Finset.sum_subtype _ hmem]
  symm
  apply Finset.sum_subset
  · intro C hC
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
    exact ⟨hC.1, hC.2.2⟩
  · intro C hC hC'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC hC'
    apply hg C hC
    intro hcard
    exact hC' ⟨hC.1, hcard, hC.2⟩

theorem insertionCoefficient_ne_zero {rank : V ↪ ℕ} {j : V} {A F : Finset V}
    (h : insertionCoefficient k rank j A F ≠ 0) : j ∈ A ∧ F = A.erase j := by
  classical
  unfold insertionCoefficient at h
  by_contra hc
  exact h (by simp [hc])

theorem cechCoefficient_ne_zero {rank : V ↪ ℕ} {A F : Finset V}
    (h : cechCoefficient k rank A F ≠ 0) : A ⊆ F ∧ F.card = A.card + 1 := by
  classical
  unfold cechCoefficient at h
  by_contra hc
  exact h (by simp [hc])

/-- The contracting homotopy in normalized coordinates. -/
noncomputable def homotopy (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (p : ℕ) :
    (CechBasis K T a (p + 1) → k) →ₗ[k] (CechBasis K T a p → k) where
  toFun y F := ∑ A, insertionCoefficient k rank j A.1 F.1 * y A
  map_add' x y := by
    funext F
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext F
    simp [Finset.mul_sum, mul_left_comm]

theorem bracket_eq (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (hjT : j ∈ T) (hj : 0 < a j) (p : ℕ) (X F : CechBasis K T a (p + 1)) :
    (∑ B : CechBasis K T a p,
        insertionCoefficient k rank j X.1 B.1 * cechCoefficient k rank B.1 F.1) +
      (∑ A : CechBasis K T a (p + 1 + 1),
        cechCoefficient k rank X.1 A.1 * insertionCoefficient k rank j A.1 F.1) =
      if X.1 = F.1 then 1 else 0 := by
  classical
  have hX : fam K T a X.1 := ⟨X.2.1, X.2.2.2⟩
  have hF : fam K T a F.1 := ⟨F.2.1, F.2.2.2⟩
  rw [← contraction_coeff k rank K T a j hjT hj X.1 F.1 hX hF, Finset.sum_add_distrib]
  congr 1
  · symm
    apply sum_filter_eq_sum_basis k K T a p
    intro C _ hC
    by_contra hne
    have h1 := insertionCoefficient_ne_zero k (left_ne_zero_of_mul hne)
    apply hC
    rw [h1.2, Finset.card_erase_of_mem h1.1, X.2.2.1]
    rfl
  · symm
    apply sum_filter_eq_sum_basis k K T a (p + 1 + 1)
    intro C _ hC
    by_contra hne
    have h1 := cechCoefficient_ne_zero k (left_ne_zero_of_mul hne)
    apply hC
    rw [h1.2, X.2.2.1]

theorem bracket_eq_zero (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (hjT : j ∈ T) (hj : 0 < a j) (X F : CechBasis K T a 0) :
    (∑ A : CechBasis K T a (0 + 1),
        cechCoefficient k rank X.1 A.1 * insertionCoefficient k rank j A.1 F.1) =
      if X.1 = F.1 then 1 else 0 := by
  classical
  have hX : fam K T a X.1 := ⟨X.2.1, X.2.2.2⟩
  have hF : fam K T a F.1 := ⟨F.2.1, F.2.2.2⟩
  rw [← contraction_coeff k rank K T a j hjT hj X.1 F.1 hX hF, Finset.sum_add_distrib]
  have hfirst : ∑ C ∈ (Finset.univ : Finset (Finset V)).filter (fam K T a),
      insertionCoefficient k rank j X.1 C * cechCoefficient k rank C F.1 = 0 := by
    apply Finset.sum_eq_zero
    intro C _
    by_contra hne
    have h1 := insertionCoefficient_ne_zero k (left_ne_zero_of_mul hne)
    have hX0 : X.1 = ∅ := Finset.card_eq_zero.mp X.2.2.1
    rw [hX0] at h1
    exact Finset.notMem_empty j h1.1
  rw [hfirst, show ∀ x : k, (0 : k) + x = x from zero_add]
  symm
  apply sum_filter_eq_sum_basis k K T a (0 + 1)
  intro C _ hC
  by_contra hne
  have h1 := cechCoefficient_ne_zero k (left_ne_zero_of_mul hne)
  apply hC
  rw [h1.2, X.2.2.1]

theorem sum_delta {ι : Type*} [Fintype ι] [DecidableEq ι] (y : ι → k) (F : ι) :
    ∑ X, y X * (if X = F then 1 else 0) = y F := by
  simp

theorem model_homotopy (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (hjT : j ∈ T) (hj : 0 < a j) (p : ℕ) (y : CechBasis K T a (p + 1) → k) :
    basisDifferential k (cechCoefficient k rank) K T a p (homotopy k rank K T a j p y) +
      homotopy k rank K T a j (p + 1)
        (basisDifferential k (cechCoefficient k rank) K T a (p + 1) y) = y := by
  classical
  funext F
  change (∑ B : CechBasis K T a p, cechCoefficient k rank B.1 F.1 *
      ∑ A : CechBasis K T a (p + 1), insertionCoefficient k rank j A.1 B.1 * y A) +
    (∑ A : CechBasis K T a (p + 1 + 1), insertionCoefficient k rank j A.1 F.1 *
      ∑ X : CechBasis K T a (p + 1), cechCoefficient k rank X.1 A.1 * y X) = y F
  have e1 : (∑ B : CechBasis K T a p, cechCoefficient k rank B.1 F.1 *
      ∑ A : CechBasis K T a (p + 1), insertionCoefficient k rank j A.1 B.1 * y A) =
      ∑ X : CechBasis K T a (p + 1), y X * ∑ B : CechBasis K T a p,
        insertionCoefficient k rank j X.1 B.1 * cechCoefficient k rank B.1 F.1 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun B _ => by ring))
  have e2 : (∑ A : CechBasis K T a (p + 1 + 1), insertionCoefficient k rank j A.1 F.1 *
      ∑ X : CechBasis K T a (p + 1), cechCoefficient k rank X.1 A.1 * y X) =
      ∑ X : CechBasis K T a (p + 1), y X * ∑ A : CechBasis K T a (p + 1 + 1),
        cechCoefficient k rank X.1 A.1 * insertionCoefficient k rank j A.1 F.1 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun A _ => by ring))
  rw [e1, e2, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  have e3 : ∀ X : CechBasis K T a (p + 1),
      y X * ((∑ B : CechBasis K T a p,
        insertionCoefficient k rank j X.1 B.1 * cechCoefficient k rank B.1 F.1) +
      (∑ A : CechBasis K T a (p + 1 + 1),
        cechCoefficient k rank X.1 A.1 * insertionCoefficient k rank j A.1 F.1)) =
      y X * (if X = F then 1 else 0) := by
    intro X
    rw [bracket_eq k rank K T a j hjT hj p X F]
    simp only [Subtype.ext_iff]
  rw [Finset.sum_congr rfl (fun X _ => e3 X)]
  exact sum_delta k y F

theorem model_homotopy_zero (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (hjT : j ∈ T) (hj : 0 < a j) (y : CechBasis K T a 0 → k) :
    homotopy k rank K T a j 0
        (basisDifferential k (cechCoefficient k rank) K T a 0 y) = y := by
  classical
  funext F
  change (∑ A : CechBasis K T a (0 + 1), insertionCoefficient k rank j A.1 F.1 *
      ∑ X : CechBasis K T a 0, cechCoefficient k rank X.1 A.1 * y X) = y F
  have e2 : (∑ A : CechBasis K T a (0 + 1), insertionCoefficient k rank j A.1 F.1 *
      ∑ X : CechBasis K T a 0, cechCoefficient k rank X.1 A.1 * y X) =
      ∑ X : CechBasis K T a 0, y X * ∑ A : CechBasis K T a (0 + 1),
        cechCoefficient k rank X.1 A.1 * insertionCoefficient k rank j A.1 F.1 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun X _ => Finset.sum_congr rfl (fun A _ => by ring))
  rw [e2]
  have e3 : ∀ X : CechBasis K T a 0,
      y X * (∑ A : CechBasis K T a (0 + 1),
        cechCoefficient k rank X.1 A.1 * insertionCoefficient k rank j A.1 F.1) =
      y X * (if X = F then 1 else 0) := by
    intro X
    rw [bracket_eq_zero k rank K T a j hjT hj X F]
    simp only [Subtype.ext_iff]
  rw [Finset.sum_congr rfl (fun X _ => e3 X)]
  exact sum_delta k y F

/-- Normalized coordinates on the actual Čech terms. -/
noncomputable def coordEquiv (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ)
    (p : ℕ) : (localizedCechComplex k rank K T a).X p ≃ₗ[k] (CechBasis K T a p → k) :=
  actualTermEquivModel k K T a p

theorem coordEquiv_d (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ) (p : ℕ)
    (x : (localizedCechComplex k rank K T a).X p) :
    coordEquiv k rank K T a (p + 1) (((localizedCechComplex k rank K T a).d p (p + 1)).hom x) =
      basisDifferential k (cechCoefficient k rank) K T a p (coordEquiv k rank K T a p x) := by
  rw [localizedCechComplex_d]
  change actualToModel k K T a (p + 1)
      (actualDifferential k (cechCoefficient k rank) K T a p x) = _
  rw [actualDifferential_coordinates, incidenceCoefficient_cech]
  rfl

theorem cycle_zero (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (hjT : j ∈ T) (hj : 0 < a j) (x : (localizedCechComplex k rank K T a).X 0)
    (hx : ((localizedCechComplex k rank K T a).d 0 (0 + 1)).hom x = 0) : x = 0 := by
  apply (coordEquiv k rank K T a 0).injective
  rw [map_zero, ← model_homotopy_zero k rank K T a j hjT hj (coordEquiv k rank K T a 0 x),
    ← coordEquiv_d k rank K T a 0 x, hx, map_zero, map_zero]

theorem cycle_succ (rank : V ↪ ℕ) (K : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (hjT : j ∈ T) (hj : 0 < a j) (p : ℕ)
    (x : (localizedCechComplex k rank K T a).X (p + 1))
    (hx : ((localizedCechComplex k rank K T a).d (p + 1) (p + 1 + 1)).hom x = 0) :
    ∃ z : (localizedCechComplex k rank K T a).X p,
      ((localizedCechComplex k rank K T a).d p (p + 1)).hom z = x := by
  refine ⟨(coordEquiv k rank K T a p).symm
    (homotopy k rank K T a j p (coordEquiv k rank K T a (p + 1) x)), ?_⟩
  apply (coordEquiv k rank K T a (p + 1)).injective
  have h0 : basisDifferential k (cechCoefficient k rank) K T a (p + 1)
      (coordEquiv k rank K T a (p + 1) x) = 0 := by
    rw [← coordEquiv_d k rank K T a (p + 1) x, hx, map_zero]
  have hh := model_homotopy k rank K T a j hjT hj p (coordEquiv k rank K T a (p + 1) x)
  rw [h0, map_zero, add_zero] at hh
  rw [coordEquiv_d k rank K T a p, LinearEquiv.apply_symm_apply, hh]

theorem localizedCechCohomology_isZero (rank : V ↪ ℕ) (K : Complex V) (T : Finset V)
    (a : V → ℤ) (j : V) (hjT : j ∈ T) (hj : 0 < a j) (q : ℕ) :
    Limits.IsZero (localizedCechCohomology k rank K T a q) := by
  unfold localizedCechCohomology
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  cases q with
  | zero =>
    rw [HomologicalComplex.exactAt_iff' _ 0 0 (0 + 1) (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact (cycle_zero k rank K T a j hjT hj x hx).symm
  | succ p =>
    rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 1 + 1) (by simp) (by simp)]
    rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    exact cycle_succ k rank K T a j hjT hj p x hx


theorem isZero_of_eq_bot {M : Type u} [AddCommGroup M] [Module k M] (p : Submodule k M)
    (hp : p = ⊥) : Limits.IsZero (ModuleCat.of k p) := by
  subst hp
  exact ModuleCat.isZero_of_subsingleton _

theorem piece_isZero_of_positive (rank : V ↪ ℕ) (L : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (hjT : j ∈ T) (hj : 0 < a j) (q : ℕ) :
    Limits.IsZero (ModuleCat.of k (supportCohomologyPiece k rank L T a q)) :=
  Limits.IsZero.of_iso (localizedCechCohomology_isZero k rank L T a j hjT hj q)
    (supportCohomologyPieceIso k rank L T a q)

end LPCA.PositiveVanishing

namespace LPCA

open CategoryTheory CategoryTheory.Limits

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

/-- Certified statement of `LPCA_HochsterPositiveVanishing.lean`; the proof here goes
through the published contraction identity `hc_inc_sum` (block above) instead of the
unpublished signed-complex route. -/
theorem positiveSupportPiece_eq_bot (rank : V ↪ ℕ) (K : Complex V)
    (T : Finset V) (a : V → ℤ) (j : V) (hjT : j ∈ T) (hj : 0 < a j) (q : ℕ) :
    supportCohomologyPiece k rank K T a q = ⊥ := by
  haveI : Subsingleton (supportCohomologyPiece k rank K T a q) :=
    ModuleCat.isZero_iff_subsingleton.mp
      (LPCA.PositiveVanishing.piece_isZero_of_positive k rank K T a j hjT hj q)
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨x, hx⟩ : supportCohomologyPiece k rank K T a q) 0)

/-- Verbatim from `LPCA_HochsterFormula.lean`. -/
theorem hochster_invalidDegree_eq_bot (rank : V ↪ ℕ) (K : Complex V)
    (a : V → ℤ) (q : ℕ)
    (ha : positiveSupport a ≠ ∅ ∨ negativeSupport a ∉ K.faces) :
    supportCohomologyPiece k rank K Finset.univ a q = ⊥ := by
  rcases ha with hpos | hneg
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hpos
    have hdeg : 0 < a j := (Finset.mem_filter.mp hj).2
    exact positiveSupportPiece_eq_bot k rank K Finset.univ a j (Finset.mem_univ j) hdeg q
  · exact nonfaceSupportPiece_eq_bot k rank K Finset.univ a q hneg

end LPCA

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem solution (rank : V ↪ ℕ) (K : Complex V) (a : V → ℤ) (q : ℕ) :
    (positiveSupport a = ∅ → negativeSupport a ∈ K.faces →
      Nonempty (ModuleCat.of k (supportCohomologyPiece k rank K Finset.univ a q) ≅
        reducedFaceCohomology k rank (link K (negativeSupport a))
          ((q : ℤ) - ((negativeSupport a).card : ℤ) - 1)) ∧
      Module.finrank k (supportCohomologyPiece k rank K Finset.univ a q) =
        Module.finrank k (reducedFaceCohomology k rank (link K (negativeSupport a))
          ((q : ℤ) - ((negativeSupport a).card : ℤ) - 1))) ∧
    ((positiveSupport a ≠ ∅ ∨ negativeSupport a ∉ K.faces) →
      supportCohomologyPiece k rank K Finset.univ a q = ⊥) := by
  constructor
  · intro hp _
    exact ⟨⟨canonicalHochsterSupportPieceIso k rank K a q hp⟩,
      (canonicalHochsterSupportPieceIso k rank K a q hp).toLinearEquiv.finrank_eq⟩
  · intro h
    exact hochster_invalidDegree_eq_bot k rank K a q h
