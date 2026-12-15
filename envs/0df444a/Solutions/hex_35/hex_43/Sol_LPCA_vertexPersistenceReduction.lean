-- Prove2me | solution 1 for LPCA.vertexPersistenceReduction
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-15T00:59:46.306716+00:00
-- url     : https://prove2.me/submissions/e06e5580-9e82-4e1d-bd81-1638fb659674

import Definitions.hex_d0.hex_4b.Def_LPCA_Solutions_LPCA_VertexHochsterPersistence_MinusOne20261025_Defs
import Definitions.hex_c2.hex_65.Def_LPCA_Solutions_LPCA_VertexSupportPieces_SixTwo20261211_Defs
import Definitions.hex_d8.hex_71.Def_LPCA_Solutions_LPCA_SupportCohomologyPieces_SixTwo20261211_Defs
import Definitions.hex_c4.hex_29.Def_LPCA_Solutions_LPCA_FiniteCochainHomology_CriticalModel20261025_Defs
import Definitions.hex_55.hex_e6.Def_LPCA_Solutions_LPCA_SimplexContraction_Defs
import Definitions.hex_97.hex_ea.Def_LPCA_Proofs_BassLyubeznik_SignedCore_hc_inc_sum_Defs
import Definitions.hex_04.hex_4f.Def_LPCA_Solutions_LPCA_AmbientHochsterRanks_Defs

set_option autoImplicit false
/-! Nonface vanishing: copied verbatim from the certified
`Solutions/LPCA_HochsterNonfaceVanishing.lean` (declarations absent from the published
bundle `Def_LPCA_Solutions_LPCA_HochsterNonfaceVanishing_Defs`). -/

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

end LPCA

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open LPCA

open CategoryTheory

/-! Positive-support vanishing: copied verbatim from the accepted Prove2Me solution of
`LPCA.coordinatePersistentHochster` (Theorem 6.3), namespace `LPCA.PositiveVanishing`
(only the declarations needed here). -/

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


theorem piece_isZero_of_positive (rank : V ↪ ℕ) (L : Complex V) (T : Finset V) (a : V → ℤ)
    (j : V) (hjT : j ∈ T) (hj : 0 < a j) (q : ℕ) :
    Limits.IsZero (ModuleCat.of k (supportCohomologyPiece k rank L T a q)) :=
  Limits.IsZero.of_iso (localizedCechCohomology_isZero k rank L T a j hjT hj q)
    (supportCohomologyPieceIso k rank L T a q)

end LPCA.PositiveVanishing


/-! Relabelling of reduced cohomology: copied verbatim from the certified
`Solutions/LPCA_FaceLabelNaturality.lean`. -/

namespace LPCA

open CategoryTheory HomologicalComplex

universe u

variable {V W : Type u} [DecidableEq V] [DecidableEq W] [Fintype V] [Fintype W]

variable (k : Type u) [Field k]

noncomputable def reducedFaceLabelCohomologyIso (rank : V ↪ ℕ)
    (K : Complex V) (e : W ↪ V)
    (hK : ∀ F ∈ K.faces, ∀ v ∈ F, v ∈ Set.range e) (r : ℤ) :
    reducedFaceCohomology k rank K r ≅
      reducedFaceCohomology k (e.trans rank) (restrictComplex K e) r :=
  (homologyFunctor (ModuleCat k) (ComplexShape.up ℤ) r).mapIso
    (offsetFaceLabelComplexIso k rank K e hK (-1))

end LPCA

/-! Non-finiteness of the total sum: copied verbatim from the certified
`Solutions/LPCA_InfiniteDegreeSupport.lean` and `Solutions/LPCA_FullDegreeSumNonfinite.lean`. -/

namespace LPCA

open CategoryTheory CategoryTheory.Limits

universe u

variable (k : Type u) [Field k]

theorem isoPiece_ne_bot {M : Type u} [AddCommGroup M] [Module k M]
    (P : Submodule k M) (Q : ModuleCat.{u} k) (e : ModuleCat.of k P ≅ Q)
    (hQ : ¬ IsZero Q) : P ≠ ⊥ := by
  intro hP
  apply hQ
  have hz : IsZero (ModuleCat.of k P) := by
    rw [hP]
    exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  exact hz.of_iso e.symm

/-- In a finite-dimensional internally graded space only finitely many
homogeneous subspaces can be nonzero. -/
theorem not_finiteDimensional_of_infinite_pieces
    {M : Type u} [AddCommGroup M] [Module k M] {I : Type u} [DecidableEq I]
    (A : I → Submodule k M) (hA : DirectSum.IsInternal A)
    (g : ℕ → I) (hg : Function.Injective g) (hng : ∀ n, A (g n) ≠ ⊥) :
    ¬ FiniteDimensional k M := by
  intro hfin
  letI : FiniteDimensional k M := hfin
  letI : Fintype {i : I // A i ≠ ⊥} :=
    hA.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  let j : ℕ → {i : I // A i ≠ ⊥} := fun n => ⟨g n, hng n⟩
  have hj : Function.Injective j := fun n m h => hg (congrArg Subtype.val h)
  haveI : Finite ℕ := Finite.of_injective j hj
  exact not_finite ℕ

theorem finiteDimensional_of_internal_sum {M : Type u} [AddCommGroup M] [Module k M]
    {I : Type u} [DecidableEq I] (A : I → Submodule k M) (hA : DirectSum.IsInternal A)
    [FiniteDimensional k (DirectSum I (fun i => A i))] : FiniteDimensional k M :=
  Module.Finite.equiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA)


variable {V : Type u} [DecidableEq V] [Fintype V]

/-- A nonzero link piece is repeated in every positive i-degree, so
the original ungraded vertex local-cohomology vector space is not finite. -/
theorem vertex_not_finiteDimensional_of_link_piece (rank : V ↪ ℕ)
    (K : Complex V) (i : V) (q : ℕ) (b : {v : V // v ≠ i} → ℤ)
    (hb : supportCohomologyPiece k ((complementEmbedding i).trans rank)
      (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q ≠ ⊥) :
    ¬ FiniteDimensional k (supportCohomologyField k K (vertexSupport i) q) := by
  classical
  let Q := ModuleCat.of k (supportCohomologyPiece k ((complementEmbedding i).trans rank)
    (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q)
  have hQ : ¬ IsZero Q := by
    intro hz
    exact hb (Submodule.subsingleton_iff_eq_bot.mp (ModuleCat.isZero_iff_subsingleton.mp hz))
  let g : ℕ → (V → ℤ) := fun n => extendVertexDegree i ((n : ℤ) + 1) b
  have hg : Function.Injective g := by
    intro n m hnm
    have he := congrArg (fun a => a i) hnm
    simp only [g, extendVertexDegree_self] at he
    omega
  apply not_finiteDimensional_of_infinite_pieces k
    (fun a => supportCohomologyPiece k rank K (vertexSupport i) a q)
    (supportCohomologyGradingIsInternal k rank K (vertexSupport i) q) g hg
  intro n
  apply isoPiece_ne_bot k _ Q _ hQ
  have he : g n ∘ complementEmbedding i = b :=
    extendVertexDegree_complement i ((n : ℤ) + 1) b
  exact positiveDegreeVertexSupportPieceIso k rank K i (g n) q (by
      dsimp only [g]
      simp only [extendVertexDegree_self]
      omega) ≪≫
    eqToIso (congrArg (fun b' => ModuleCat.of k (supportCohomologyPiece k
      ((complementEmbedding i).trans rank)
      (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b' q)) he)

/-- Vary one negative exponent through -1,-2,... inside the same orthant. -/
def negativeOrthantDegree (σ : Finset V) (j : V) (n : ℕ) : V → ℤ :=
  Function.update (squarefreeNegativeDegree σ) j (-((n : ℤ) + 1))

theorem positiveSupport_negativeOrthantDegree (σ : Finset V) (j : V) (n : ℕ) :
    positiveSupport (negativeOrthantDegree σ j n) = ∅ := by
  ext v
  by_cases hvj : v = j
  · subst v
    simp [positiveSupport, negativeOrthantDegree]
  · by_cases hv : v ∈ σ <;>
      simp [positiveSupport, negativeOrthantDegree, squarefreeNegativeDegree, hvj, hv]

theorem negativeSupport_negativeOrthantDegree (σ : Finset V) (j : V)
    (hj : j ∈ σ) (n : ℕ) : negativeSupport (negativeOrthantDegree σ j n) = σ := by
  ext v
  by_cases hvj : v = j
  · subst v
    simp [negativeSupport, negativeOrthantDegree, hj]
    omega
  · by_cases hv : v ∈ σ <;>
      simp [negativeSupport, negativeOrthantDegree, squarefreeNegativeDegree, hvj, hv]

/-- Nonzero deletion-link cohomology at a nonempty negative support is
repeated infinitely often even in distinguished degree zero. -/
theorem vertex_not_finiteDimensional_of_deletion_orthant (rank : V ↪ ℕ)
    (K : Complex V) (i : V) (q : ℕ) (σ : Finset {v : V // v ≠ i}) (hσ : σ.Nonempty)
    (hH : ¬ IsZero (reducedFaceCohomology k ((complementEmbedding i).trans rank)
      (link (restrictComplex (deletion K i) (complementEmbedding i)) σ)
      ((q : ℤ) - (σ.card : ℤ) - 1))) :
    ¬ FiniteDimensional k (supportCohomologyField k K (vertexSupport i) q) := by
  classical
  obtain ⟨j, hj⟩ := hσ
  let b : ℕ → ({v : V // v ≠ i} → ℤ) := fun n => negativeOrthantDegree σ j n
  let g : ℕ → (V → ℤ) := fun n => extendVertexDegree i 0 (b n)
  have hg : Function.Injective g := by
    intro n m hnm
    have he := congrArg (fun a => a j.1) hnm
    have hcomp := extendVertexDegree_complement i 0 (b n)
    have hcomp' := extendVertexDegree_complement i 0 (b m)
    have hn : g n j.1 = -((n : ℤ) + 1) := by
      change (extendVertexDegree i 0 (b n) ∘ complementEmbedding i) j = _
      rw [hcomp]
      simp only [b, negativeOrthantDegree, Function.update_self]
    have hm : g m j.1 = -((m : ℤ) + 1) := by
      change (extendVertexDegree i 0 (b m) ∘ complementEmbedding i) j = _
      rw [hcomp']
      simp only [b, negativeOrthantDegree, Function.update_self]
    rw [hn, hm] at he
    omega
  apply not_finiteDimensional_of_infinite_pieces k
    (fun a => supportCohomologyPiece k rank K (vertexSupport i) a q)
    (supportCohomologyGradingIsInternal k rank K (vertexSupport i) q) g hg
  intro n
  let P := fun b' => ModuleCat.of k (supportCohomologyPiece k ((complementEmbedding i).trans rank)
    (restrictComplex (deletion K i) (complementEmbedding i)) Finset.univ b' q)
  let E₀ : ModuleCat.of k (supportCohomologyPiece k rank K (vertexSupport i) (g n) q) ≅ P (b n) :=
    zeroDegreeVertexSupportPieceIso k rank K i (g n) q (by
      simp only [g, extendVertexDegree_self]) ≪≫
      eqToIso (congrArg P (extendVertexDegree_complement i 0 (b n)))
  let E₁ := canonicalHochsterSupportPieceIso k ((complementEmbedding i).trans rank)
    (restrictComplex (deletion K i) (complementEmbedding i)) (b n) q
    (positiveSupport_negativeOrthantDegree σ j n)
  have E : ModuleCat.of k (supportCohomologyPiece k rank K (vertexSupport i) (g n) q) ≅
      reducedFaceCohomology k ((complementEmbedding i).trans rank)
        (link (restrictComplex (deletion K i) (complementEmbedding i)) σ)
        ((q : ℤ) - (σ.card : ℤ) - 1) := by
    exact E₀ ≪≫ E₁ ≪≫ eqToIso (congrArg
      (fun τ => reducedFaceCohomology k ((complementEmbedding i).trans rank)
        (link (restrictComplex (deletion K i) (complementEmbedding i)) τ)
        ((q : ℤ) - (τ.card : ℤ) - 1))
      (show negativeSupport (b n) = σ from negativeSupport_negativeOrthantDegree σ j hj n))
  exact isoPiece_ne_bot k _ _ E hH

theorem vertex_full_degree_sum_not_finite_of_deletion_orthant (rank : V ↪ ℕ)
    (K : Complex V) (i : V) (q : ℕ) (σ : Finset {v : V // v ≠ i}) (hσ : σ.Nonempty)
    (hH : ¬ IsZero (reducedFaceCohomology k ((complementEmbedding i).trans rank)
      (link (restrictComplex (deletion K i) (complementEmbedding i)) σ)
      ((q : ℤ) - (σ.card : ℤ) - 1))) :
    ¬ FiniteDimensional k (DirectSum (V → ℤ)
      (fun a => supportCohomologyPiece k rank K (vertexSupport i) a q)) := by
  classical
  intro hfin
  haveI := hfin
  apply vertex_not_finiteDimensional_of_deletion_orthant k rank K i q σ hσ hH
  exact finiteDimensional_of_internal_sum k _
    (supportCohomologyGradingIsInternal k rank K (vertexSupport i) q)

/-- A nonzero link cohomology contribution supplies a nonzero homogeneous
link piece, hence infinitely many positive distinguished degrees. -/
theorem vertex_full_degree_sum_not_finite_of_link_cohomology (rank : V ↪ ℕ)
    (K : Complex V) (i : V) (q : ℕ) (σ : Finset {v : V // v ≠ i})
    (hH : ¬ IsZero (reducedFaceCohomology k ((complementEmbedding i).trans rank)
      (link (restrictComplex (link K {i}) (complementEmbedding i)) σ)
      ((q : ℤ) - (σ.card : ℤ) - 1))) :
    ¬ FiniteDimensional k (DirectSum (V → ℤ)
      (fun a => supportCohomologyPiece k rank K (vertexSupport i) a q)) := by
  classical
  let b := squarefreeNegativeDegree σ
  have E : ModuleCat.of k (supportCohomologyPiece k ((complementEmbedding i).trans rank)
      (restrictComplex (link K {i}) (complementEmbedding i)) Finset.univ b q) ≅
      reducedFaceCohomology k ((complementEmbedding i).trans rank)
        (link (restrictComplex (link K {i}) (complementEmbedding i)) σ)
        ((q : ℤ) - (σ.card : ℤ) - 1) :=
    canonicalHochsterSupportPieceIso k ((complementEmbedding i).trans rank)
      (restrictComplex (link K {i}) (complementEmbedding i)) b q
      (positiveSupport_squarefreeNegativeDegree σ) ≪≫
      eqToIso (congrArg (fun τ => reducedFaceCohomology k ((complementEmbedding i).trans rank)
        (link (restrictComplex (link K {i}) (complementEmbedding i)) τ)
        ((q : ℤ) - (τ.card : ℤ) - 1)) (negativeSupport_squarefreeNegativeDegree σ))
  have hb := isoPiece_ne_bot k _ _ E hH
  intro hfin
  haveI := hfin
  apply vertex_not_finiteDimensional_of_link_piece k rank K i q b hb
  exact finiteDimensional_of_internal_sum k _
    (supportCohomologyGradingIsInternal k rank K (vertexSupport i) q)

end LPCA

/-! Glue for Proposition 3.6 (small, new): renaming the complementary degree, relabelling
link cohomology to the ambient vertex set, and assembling the clauses. -/

namespace LPCA.VertexReductionPub

open CategoryTheory CategoryTheory.Limits

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem zero_piece (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (a : V → ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (ha : a i = 0) (hab : a ∘ complementEmbedding i = b) :
    Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q ≅
      vertexDeletionPiecePersistence k rank K f hf i b q) := by
  subst hab
  exact ⟨zeroDegreeVertexPersistenceIso k rank K f hf i a q ha⟩

theorem pos_piece (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (a : V → ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (ha : 0 < a i) (hab : a ∘ complementEmbedding i = b) :
    Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q ≅
      vertexLinkPiecePersistence k rank K f hf i b q) := by
  subst hab
  exact ⟨positiveDegreeVertexPersistenceIso k rank K f hf i a q ha⟩

theorem zero_reduced (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (a : V → ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (ha : a i = 0) (hab : a ∘ complementEmbedding i = b) (hb : positiveSupport b = ∅) :
    Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q ≅
      vertexDeletionReducedPersistence k rank K f hf i (negativeSupport b)
        ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)) := by
  subst hab
  exact ⟨zeroDegreeVertexHochsterPersistenceIso k rank K f hf i a q ha hb⟩

theorem pos_reduced (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (a : V → ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (ha : 0 < a i) (hab : a ∘ complementEmbedding i = b) (hb : positiveSupport b = ∅) :
    Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i) a q ≅
      vertexLinkReducedPersistence k rank K f hf i (negativeSupport b)
        ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)) := by
  subst hab
  exact ⟨positiveDegreeVertexHochsterPersistenceIso k rank K f hf i a q ha hb⟩

theorem neg_zero (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (c : ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (hc : c ≤ -1) :
    IsZero (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
      (extendVertexDegree i c b) q) :=
  Functor.isZero _ (fun t =>
    negativeDegreeVertexSupportPiece_isZero k rank (level K f hf (OrderDual.ofDual t)) i
      (extendVertexDegree i c b) q (by rw [extendVertexDegree_self]; omega))

theorem possupp_zero (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (c : ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (hb : positiveSupport b ≠ ∅) :
    IsZero (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
      (extendVertexDegree i c b) q) := by
  obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hb
  have hw' : 0 < extendVertexDegree i c b (complementEmbedding i w) := by
    have h1 : extendVertexDegree i c b (complementEmbedding i w) = b w :=
      congrFun (extendVertexDegree_complement i c b) w
    rw [h1]
    simpa [positiveSupport] using hw
  exact Functor.isZero _ (fun t =>
    LPCA.PositiveVanishing.piece_isZero_of_positive k rank (level K f hf (OrderDual.ofDual t))
      (vertexSupport i) (extendVertexDegree i c b) (complementEmbedding i w)
      (Finset.mem_map_of_mem _ (Finset.mem_univ w)) hw' q)

theorem not_mem_map_complement (i : V) (σ : Finset {v : V // v ≠ i}) :
    i ∉ σ.map (complementEmbedding i) := by
  intro h
  obtain ⟨w, -, hw⟩ := Finset.mem_map.mp h
  exact w.2 hw

/-- `H̃(link_{(del_L i)|_{V∖i}}(σ))` relabelled as `H̃(link_{del_L(i)}(σ))` on `V`. -/
noncomputable def delLinkIso (rank : V ↪ ℕ) (L : Complex V) (i : V)
    (σ : Finset {v : V // v ≠ i}) (r : ℤ) :
    reducedFaceCohomology k ((complementEmbedding i).trans rank)
        (link (restrictComplex (deletion L i) (complementEmbedding i)) σ) r ≅
      reducedFaceCohomology k rank (link (deletion L i) (σ.map (complementEmbedding i))) r :=
  eqToIso (congrArg (fun A => reducedFaceCohomology k ((complementEmbedding i).trans rank) A r)
      (link_deletion_complement L i σ)) ≪≫
    (reducedFaceLabelCohomologyIso k rank (deletion (link L (σ.map (complementEmbedding i))) i)
      (complementEmbedding i) (deletion_faces_in_complement _ i) r).symm ≪≫
    eqToIso (congrArg (fun A => reducedFaceCohomology k rank A r)
      (link_deletion L i (σ.map (complementEmbedding i)) (not_mem_map_complement i σ)).symm)

/-- `H̃(link_{(link_L i)|_{V∖i}}(σ))` relabelled as `H̃(link_{link_L(i)}(σ))` on `V`. -/
noncomputable def linkLinkIso (rank : V ↪ ℕ) (L : Complex V) (i : V)
    (σ : Finset {v : V // v ≠ i}) (r : ℤ) :
    reducedFaceCohomology k ((complementEmbedding i).trans rank)
        (link (restrictComplex (link L {i}) (complementEmbedding i)) σ) r ≅
      reducedFaceCohomology k rank (link (link L {i}) (σ.map (complementEmbedding i))) r :=
  eqToIso (congrArg (fun A => reducedFaceCohomology k ((complementEmbedding i).trans rank) A r)
      (link_link_complement L i σ)) ≪≫
    (reducedFaceLabelCohomologyIso k rank (link L (σ.map (complementEmbedding i) ∪ {i}))
      (complementEmbedding i)
      (link_union_singleton_faces_in_complement L i (σ.map (complementEmbedding i))) r).symm ≪≫
    eqToIso (congrArg (fun A => reducedFaceCohomology k rank A r)
      (link_link_singleton L i (σ.map (complementEmbedding i)) (not_mem_map_complement i σ)).symm)

theorem pfd (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (a : V → ℤ) (q : ℕ) (t : ℝ) :
    FiniteDimensional k ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
      a q).obj (OrderDual.toDual t)) :=
  finiteDimensional_supportCohomologyPiece k rank _ (vertexSupport i) a q

theorem del_nonface_obj (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (c : ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (hc : c = 0) (t : ℝ)
    (hσ : (negativeSupport b).map (complementEmbedding i) ∉ (deletion (level K f hf t) i).faces) :
    IsZero ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
      (extendVertexDegree i c b) q).obj (OrderDual.toDual t)) := by
  obtain ⟨E⟩ := zero_piece k rank K f hf i (extendVertexDegree i c b) b q
    ((extendVertexDegree_self i c b).trans hc) (extendVertexDegree_complement i c b)
  have hn : negativeSupport b ∉
      (restrictComplex (deletion (level K f hf t) i) (complementEmbedding i)).faces :=
    fun h => hσ ((mem_restrictComplex _ _ _).mp h)
  exact (nonfaceSupportPiece_isZero k ((complementEmbedding i).trans rank) _ Finset.univ b q
    hn).of_iso (E.app (OrderDual.toDual t))

theorem link_nonface_obj (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (c : ℤ) (b : {v : V // v ≠ i} → ℤ) (q : ℕ)
    (hc : 1 ≤ c) (t : ℝ)
    (hσ : (negativeSupport b).map (complementEmbedding i) ∉ (link (level K f hf t) {i}).faces) :
    IsZero ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
      (extendVertexDegree i c b) q).obj (OrderDual.toDual t)) := by
  obtain ⟨E⟩ := pos_piece k rank K f hf i (extendVertexDegree i c b) b q
    (by rw [extendVertexDegree_self]; omega) (extendVertexDegree_complement i c b)
  have hn : negativeSupport b ∉
      (restrictComplex (link (level K f hf t) {i}) (complementEmbedding i)).faces :=
    fun h => hσ ((mem_restrictComplex _ _ _).mp h)
  exact (nonfaceSupportPiece_isZero k ((complementEmbedding i).trans rank) _ Finset.univ b q
    hn).of_iso (E.app (OrderDual.toDual t))

theorem constancy (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (q : ℕ) (c c' : ℤ) (b b' : {v : V // v ≠ i} → ℤ)
    (hb : positiveSupport b = ∅) (hb' : positiveSupport b' = ∅)
    (hσ : negativeSupport b = negativeSupport b')
    (hcc : (c = 0 ∧ c' = 0) ∨ (1 ≤ c ∧ 1 ≤ c')) :
    Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        (extendVertexDegree i c b) q ≅
      supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        (extendVertexDegree i c' b') q) := by
  rcases hcc with ⟨hc, hc'⟩ | ⟨hc, hc'⟩
  · have h₁ := zero_reduced k rank K f hf i (extendVertexDegree i c b) b q
      ((extendVertexDegree_self i c b).trans hc) (extendVertexDegree_complement i c b) hb
    have h₂ := zero_reduced k rank K f hf i (extendVertexDegree i c' b') b' q
      ((extendVertexDegree_self i c' b').trans hc') (extendVertexDegree_complement i c' b') hb'
    rw [hσ] at h₁
    obtain ⟨e₁⟩ := h₁
    obtain ⟨e₂⟩ := h₂
    exact ⟨e₁ ≪≫ e₂.symm⟩
  · have h₁ := pos_reduced k rank K f hf i (extendVertexDegree i c b) b q
      (by rw [extendVertexDegree_self]; omega) (extendVertexDegree_complement i c b) hb
    have h₂ := pos_reduced k rank K f hf i (extendVertexDegree i c' b') b' q
      (by rw [extendVertexDegree_self]; omega) (extendVertexDegree_complement i c' b') hb'
    rw [hσ] at h₁
    obtain ⟨e₁⟩ := h₁
    obtain ⟨e₂⟩ := h₂
    exact ⟨e₁ ≪≫ e₂.symm⟩

theorem representative (rank : V ↪ ℕ) (K : Complex V) (f : Finset V → ℝ)
    (hf : FiltrationMonotone K f) (i : V) (q : ℕ) (c : ℤ) (b : {v : V // v ≠ i} → ℤ)
    (hb : positiveSupport b = ∅) :
    (c = 0 →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i 0 (squarefreeNegativeDegree (negativeSupport b))) q)) ∧
    (1 ≤ c →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i 1 (squarefreeNegativeDegree (negativeSupport b))) q)) :=
  ⟨fun hc => constancy k rank K f hf i q c 0 b (squarefreeNegativeDegree (negativeSupport b)) hb
      (positiveSupport_squarefreeNegativeDegree _)
      (negativeSupport_squarefreeNegativeDegree (negativeSupport b)).symm (Or.inl ⟨hc, rfl⟩),
    fun hc => constancy k rank K f hf i q c 1 b (squarefreeNegativeDegree (negativeSupport b)) hb
      (positiveSupport_squarefreeNegativeDegree _)
      (negativeSupport_squarefreeNegativeDegree (negativeSupport b)).symm
      (Or.inr ⟨hc, le_refl 1⟩)⟩

end LPCA.VertexReductionPub

universe u

variable {V : Type u} [DecidableEq V] [Fintype V]
variable (k : Type u) [Field k]

theorem solution (rank : V ↪ ℕ)
    (K : Complex V) (f : Finset V → ℝ) (hf : FiltrationMonotone K f) (i : V) (q : ℕ) :
    -- (a) support: vanishing for `c ≤ -1` or `supp₊(b) ≠ ∅`
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), (c ≤ -1 ∨ positiveSupport b ≠ ∅) →
      Limits.IsZero (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        (extendVertexDegree i c b) q)) ∧
    -- (a) finiteness and Hochster identification, `c = 0` (`Γᵗ = del_{Δᵗ}(i)`)
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), c = 0 → positiveSupport b = ∅ → ∀ t : ℝ,
      Nonempty ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t) ≅
        ModuleCat.of k (supportCohomologyPiece k ((complementEmbedding i).trans rank)
          (restrictComplex (deletion (level K f hf t) i) (complementEmbedding i))
          Finset.univ b q)) ∧
      Nonempty ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t) ≅
        reducedFaceCohomology k rank
          (link (deletion (level K f hf t) i) ((negativeSupport b).map (complementEmbedding i)))
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)) ∧
      FiniteDimensional k ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t)) ∧
      ((negativeSupport b).map (complementEmbedding i) ∉ (deletion (level K f hf t) i).faces →
        Limits.IsZero ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t)))) ∧
    -- (a) finiteness and Hochster identification, `c ≥ 1` (`Γᵗ = link_{Δᵗ}(i)`)
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), 1 ≤ c → positiveSupport b = ∅ → ∀ t : ℝ,
      Nonempty ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t) ≅
        ModuleCat.of k (supportCohomologyPiece k ((complementEmbedding i).trans rank)
          (restrictComplex (link (level K f hf t) {i}) (complementEmbedding i))
          Finset.univ b q)) ∧
      Nonempty ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t) ≅
        reducedFaceCohomology k rank
          (link (link (level K f hf t) {i}) ((negativeSupport b).map (complementEmbedding i)))
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)) ∧
      FiniteDimensional k ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t)) ∧
      ((negativeSupport b).map (complementEmbedding i) ∉ (link (level K f hf t) {i}).faces →
        Limits.IsZero ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q).obj (OrderDual.toDual t)))) ∧
    -- (b) constancy: dependence on `b` only through `σ = supp₋(b)`, and on `c ≥ 1` not at all
    (∀ (c c' : ℤ) (b b' : {v : V // v ≠ i} → ℤ),
      positiveSupport b = ∅ → positiveSupport b' = ∅ → negativeSupport b = negativeSupport b' →
      ((c = 0 ∧ c' = 0) ∨ (1 ≤ c ∧ 1 ≤ c')) →
      Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c b) q ≅
        supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
          (extendVertexDegree i c' b') q)) ∧
    -- (b) the squarefree representatives `b = -1_σ`, and `c = 1` for `c ≥ 1`
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ), positiveSupport b = ∅ →
      (c = 0 →
        Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i c b) q ≅
          supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i 0 (squarefreeNegativeDegree (negativeSupport b))) q)) ∧
      (1 ≤ c →
        Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i c b) q ≅
          supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i 1 (squarefreeNegativeDegree (negativeSupport b))) q))) ∧
    -- (c) reduction to the finite face-indexed collection
    (∀ (c : ℤ) (b : {v : V // v ≠ i} → ℤ),
      Limits.IsZero (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        (extendVertexDegree i c b) q) ∨
      (∃ σ : Finset {v : V // v ≠ i}, σ.map (complementEmbedding i) ∈ (deletion K i).faces ∧
        Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i c b) q ≅
          supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i 0 (squarefreeNegativeDegree σ)) q)) ∨
      (∃ σ : Finset {v : V // v ≠ i}, σ.map (complementEmbedding i) ∈ (link K {i}).faces ∧
        Nonempty (supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i c b) q ≅
          supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
            (extendVertexDegree i 1 (squarefreeNegativeDegree σ)) q))) ∧
    -- (c) every member is pointwise finite-dimensional
    (∀ (α : V → ℤ) (t : ℝ),
      FiniteDimensional k ((supportCohomologyPiecePersistence k rank K f hf (vertexSupport i)
        α q).obj (OrderDual.toDual t))) ∧
    -- (c) the total sum over all multidegrees is not pointwise finite-dimensional
    (∀ t : ℝ,
      ((∃ σ : Finset {v : V // v ≠ i}, ¬ Limits.IsZero (reducedFaceCohomology k rank
          (link (link (level K f hf t) {i}) (σ.map (complementEmbedding i)))
          ((q : ℤ) - (σ.card : ℤ) - 1))) ∨
        (∃ σ : Finset {v : V // v ≠ i}, σ.Nonempty ∧ ¬ Limits.IsZero (reducedFaceCohomology k rank
          (link (deletion (level K f hf t) i) (σ.map (complementEmbedding i)))
          ((q : ℤ) - (σ.card : ℤ) - 1)))) →
      ¬ FiniteDimensional k (DirectSum (V → ℤ)
        (fun α => supportCohomologyPiece k rank (level K f hf t) (vertexSupport i) α q))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) vanishing
    intro c b h
    rcases h with hc | hb
    · exact LPCA.VertexReductionPub.neg_zero k rank K f hf i c b q hc
    · exact LPCA.VertexReductionPub.possupp_zero k rank K f hf i c b q hb
  · -- (a) deletion branch
    intro c b hc hb t
    obtain ⟨E₁⟩ := LPCA.VertexReductionPub.zero_piece k rank K f hf i (extendVertexDegree i c b) b q
      ((extendVertexDegree_self i c b).trans hc) (extendVertexDegree_complement i c b)
    obtain ⟨E₂⟩ := LPCA.VertexReductionPub.zero_reduced k rank K f hf i
      (extendVertexDegree i c b) b q
      ((extendVertexDegree_self i c b).trans hc) (extendVertexDegree_complement i c b) hb
    exact ⟨⟨E₁.app (OrderDual.toDual t)⟩,
      ⟨E₂.app (OrderDual.toDual t) ≪≫
        LPCA.VertexReductionPub.delLinkIso k rank (level K f hf t) i (negativeSupport b)
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)⟩,
      LPCA.VertexReductionPub.pfd k rank K f hf i (extendVertexDegree i c b) q t,
      LPCA.VertexReductionPub.del_nonface_obj k rank K f hf i c b q hc t⟩
  · -- (a) link branch
    intro c b hc hb t
    obtain ⟨E₁⟩ := LPCA.VertexReductionPub.pos_piece k rank K f hf i (extendVertexDegree i c b) b q
      (by rw [extendVertexDegree_self]; omega) (extendVertexDegree_complement i c b)
    obtain ⟨E₂⟩ := LPCA.VertexReductionPub.pos_reduced k rank K f hf i
      (extendVertexDegree i c b) b q
      (by rw [extendVertexDegree_self]; omega) (extendVertexDegree_complement i c b) hb
    exact ⟨⟨E₁.app (OrderDual.toDual t)⟩,
      ⟨E₂.app (OrderDual.toDual t) ≪≫
        LPCA.VertexReductionPub.linkLinkIso k rank (level K f hf t) i (negativeSupport b)
          ((q : ℤ) - ((negativeSupport b).card : ℤ) - 1)⟩,
      LPCA.VertexReductionPub.pfd k rank K f hf i (extendVertexDegree i c b) q t,
      LPCA.VertexReductionPub.link_nonface_obj k rank K f hf i c b q hc t⟩
  · -- (b) constancy
    intro c c' b b' hb hb' hσ hcc
    exact LPCA.VertexReductionPub.constancy k rank K f hf i q c c' b b' hb hb' hσ hcc
  · -- (b) representatives
    intro c b hb
    exact LPCA.VertexReductionPub.representative k rank K f hf i q c b hb
  · -- (c) finite face-indexed family
    intro c b
    by_cases hneg : c ≤ -1
    · exact Or.inl (LPCA.VertexReductionPub.neg_zero k rank K f hf i c b q hneg)
    by_cases hb : positiveSupport b = ∅
    · by_cases hc0 : c = 0
      · by_cases hσ : (negativeSupport b).map (complementEmbedding i) ∈ (deletion K i).faces
        · exact Or.inr (Or.inl ⟨negativeSupport b, hσ,
            (LPCA.VertexReductionPub.representative k rank K f hf i q c b hb).1 hc0⟩)
        · refine Or.inl (Functor.isZero _ (fun X => ?_))
          have hlev : (level K f hf (OrderDual.ofDual X)).faces ⊆ K.faces :=
            Finset.filter_subset _ _
          exact LPCA.VertexReductionPub.del_nonface_obj k rank K f hf i c b q hc0
            (OrderDual.ofDual X) (fun hmem => hσ (deletion_faces_mono hlev i hmem))
      · have hc1 : 1 ≤ c := by omega
        by_cases hσ : (negativeSupport b).map (complementEmbedding i) ∈ (link K {i}).faces
        · exact Or.inr (Or.inr ⟨negativeSupport b, hσ,
            (LPCA.VertexReductionPub.representative k rank K f hf i q c b hb).2 hc1⟩)
        · refine Or.inl (Functor.isZero _ (fun X => ?_))
          have hlev : (level K f hf (OrderDual.ofDual X)).faces ⊆ K.faces :=
            Finset.filter_subset _ _
          exact LPCA.VertexReductionPub.link_nonface_obj k rank K f hf i c b q hc1
            (OrderDual.ofDual X) (fun hmem => hσ (link_faces_mono hlev {i} hmem))
    · exact Or.inl (LPCA.VertexReductionPub.possupp_zero k rank K f hf i c b q hb)
  · -- (c) pointwise finite dimensionality
    intro α t
    exact LPCA.VertexReductionPub.pfd k rank K f hf i α q t
  · -- (c) the total sum is not pointwise finite-dimensional
    intro t h
    rcases h with ⟨σ, hσ⟩ | ⟨σ, hne, hσ⟩
    · exact vertex_full_degree_sum_not_finite_of_link_cohomology k rank (level K f hf t) i q σ
        (fun hz => hσ (hz.of_iso (LPCA.VertexReductionPub.linkLinkIso k rank (level K f hf t) i σ
          ((q : ℤ) - (σ.card : ℤ) - 1)).symm))
    · exact vertex_full_degree_sum_not_finite_of_deletion_orthant k rank (level K f hf t) i q σ hne
        (fun hz => hσ (hz.of_iso (LPCA.VertexReductionPub.delLinkIso k rank (level K f hf t) i σ
          ((q : ℤ) - (σ.card : ℤ) - 1)).symm))
