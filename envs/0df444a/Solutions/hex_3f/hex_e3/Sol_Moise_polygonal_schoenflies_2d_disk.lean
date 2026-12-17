-- Prove2me | solution 1 for Moise.polygonal_schoenflies_2d_disk
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-17T00:28:14.543449+00:00
-- url     : https://prove2.me/submissions/8b70ff5a-2c49-4481-bb29-1beab7264431

import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Definitions.hex_bd.hex_e7.Def_Moise_EuclideanComplex
import Theorems.hex_b9.hex_18.Thm_Moise_polygonal_schoenflies_2d
import Theorems.hex_4a.hex_80.Thm_Moise_isPLMap_of_affine_on_subdivision_finite
import Theorems.hex_d3.hex_ac.Thm_JordanCurve_jordan_curve_theorem

open Moise
open scoped BigOperators

private abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Functional (n : ℕ) := Ambient n →ᵃ[ℝ] ℝ

private def StrictSignCond {n : ℕ} (s : Fin 3) (φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  match s with
  | 0 => φ x = 0
  | 1 => 0 < φ x
  | 2 => φ x < 0

private def ClosedSignCond {n : ℕ} (s : Fin 3) (φ : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  match s with
  | 0 => φ x = 0
  | 1 => 0 ≤ φ x
  | 2 => φ x ≤ 0

private def SignLe {α : Type*} (t s : α → Fin 3) : Prop :=
  ∀ a, t a = 0 ∨ t a = s a

private def OpenCell {n : ℕ} (K₁ : EuclideanComplex n)
    (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (s : Φ → Fin 3) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ K₁.polyhedron | ∀ φ : Φ, StrictSignCond (s φ) φ.1 x}

private def ClosedCell {n : ℕ} (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (s : Φ → Fin 3) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ φ : Φ, ClosedSignCond (s φ) φ.1 x}

private def CellChain {n : ℕ} (K₁ : EuclideanComplex n)
    (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (Γ : Finset (Φ → Fin 3)) : Prop :=
  Γ.Nonempty ∧
  (∀ s ∈ Γ, (OpenCell K₁ Φ s).Nonempty) ∧
  (∀ t₁ ∈ Γ, ∀ t₂ ∈ Γ, SignLe t₁ t₂ ∨ SignLe t₂ t₁)

private lemma strict_zero_iff {n : ℕ} {a : Fin 3} {φ : Functional n} {x : Ambient n}
    (h : StrictSignCond a φ x) : φ x = 0 ↔ a = 0 := by
  fin_cases a <;> simp_all [StrictSignCond, ne_of_gt, ne_of_lt]

private lemma strict_to_closed {n : ℕ} {a : Fin 3} {φ : Functional n} {x : Ambient n}
    (h : StrictSignCond a φ x) : ClosedSignCond a φ x := by
  fin_cases a <;> simp_all [StrictSignCond, ClosedSignCond, le_of_lt]

private lemma closed_of_zero {n : ℕ} (a : Fin 3) {φ : Functional n} {x : Ambient n}
    (h : φ x = 0) : ClosedSignCond a φ x := by
  fin_cases a <;> simp [ClosedSignCond, h]

private lemma closed_of_strict {n : ℕ} {Φ : Finset (Functional n)} {s t : Φ → Fin 3}
    {x : Ambient n} (hst : SignLe t s) (hx : ∀ φ : Φ, StrictSignCond (t φ) φ.1 x) :
    x ∈ ClosedCell Φ s := by
  intro φ
  rcases hst φ with h | h
  · exact closed_of_zero _ ((strict_zero_iff (hx φ)).2 h)
  · exact strict_to_closed (h ▸ hx φ)

private lemma signLe_refl {α : Type*} (s : α → Fin 3) : SignLe s s :=
  fun _ => Or.inr rfl

private lemma signLe_trans {α : Type*} {r s t : α → Fin 3}
    (hrs : SignLe r s) (hst : SignLe s t) : SignLe r t := by
  intro a
  rcases hrs a with h | h
  · exact Or.inl h
  · exact h ▸ hst a

private noncomputable def pointSign {n : ℕ} (Φ : Finset (Functional n)) (x : Ambient n) :
    Φ → Fin 3 :=
  fun φ => if φ.1 x = 0 then 0 else if 0 < φ.1 x then 1 else 2

private lemma strict_pointSign {n : ℕ} (Φ : Finset (Functional n)) (x : Ambient n)
    (φ : Φ) : StrictSignCond (pointSign Φ x φ) φ.1 x := by
  unfold pointSign
  split_ifs with h₀ h₁
  · exact h₀
  · exact h₁
  · exact lt_of_le_of_ne (le_of_not_gt h₁) h₀

private lemma pointSign_eq {n : ℕ} {Φ : Finset (Functional n)} {x : Ambient n}
    {s : Φ → Fin 3} (hx : ∀ φ : Φ, StrictSignCond (s φ) φ.1 x) : pointSign Φ x = s := by
  funext φ
  have h := hx φ
  generalize hs : s φ = a at h ⊢
  fin_cases a <;> simp_all [pointSign, StrictSignCond, ne_of_gt, ne_of_lt, not_lt_of_gt]

private lemma pointSign_le {n : ℕ} {Φ : Finset (Functional n)} {x : Ambient n}
    {s : Φ → Fin 3} (hx : x ∈ ClosedCell Φ s) : SignLe (pointSign Φ x) s := by
  intro φ
  have h := hx φ
  unfold pointSign
  split_ifs with h₀ h₁
  · exact Or.inl rfl
  · right
    generalize hs : s φ = a at h ⊢
    fin_cases a <;> simp_all [ClosedSignCond, not_le_of_gt]
  · right
    generalize hs : s φ = a at h ⊢
    fin_cases a <;> simp_all [ClosedSignCond]
    exact h₀ (le_antisymm h₁ h)

private lemma closedCell_eq_iInter {n : ℕ} (Φ : Finset (Functional n)) (s : Φ → Fin 3) :
    ClosedCell Φ s = ⋂ φ : Φ, {x | ClosedSignCond (s φ) φ.1 x} := by
  ext x
  simp [ClosedCell]

private lemma closedCell_convex {n : ℕ} (Φ : Finset (Functional n)) (s : Φ → Fin 3) :
    Convex ℝ (ClosedCell Φ s) := by
  rw [closedCell_eq_iInter]
  apply convex_iInter
  intro φ
  generalize s φ = a
  fin_cases a
  · exact (convex_singleton (0 : ℝ)).affine_preimage φ.1
  · exact (convex_Ici (0 : ℝ)).affine_preimage φ.1
  · exact (convex_Iic (0 : ℝ)).affine_preimage φ.1

private lemma closedCell_isClosed {n : ℕ} (Φ : Finset (Functional n)) (s : Φ → Fin 3) :
    IsClosed (ClosedCell Φ s) := by
  rw [closedCell_eq_iInter]
  apply isClosed_iInter
  intro φ
  have hc := φ.1.continuous_of_finiteDimensional
  generalize s φ = a
  fin_cases a
  · exact isClosed_eq hc continuous_const
  · exact isClosed_le continuous_const hc
  · exact isClosed_le hc continuous_const

private lemma lineMap_strict {n : ℕ} {Φ : Finset (Functional n)} {s : Φ → Fin 3}
    {p q : Ambient n} (hp : ∀ φ : Φ, StrictSignCond (s φ) φ.1 p)
    (hq : q ∈ ClosedCell Φ s) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∀ φ : Φ, StrictSignCond (s φ) φ.1 (AffineMap.lineMap p q r) := by
  intro φ
  have h₁ := hp φ
  have h₂ := hq φ
  generalize s φ = a at h₁ h₂ ⊢
  have hpos : 0 < 1 - r := sub_pos.mpr hr'
  fin_cases a <;>
    simp only [StrictSignCond, ClosedSignCond] at h₁ h₂ ⊢ <;>
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
  · simp [h₁, h₂]
  · exact add_pos_of_pos_of_nonneg (mul_pos hpos h₁) (mul_nonneg hr h₂)
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hpos h₁)
      (mul_nonpos_of_nonneg_of_nonpos hr h₂)

private lemma rank_lt_of_signLe {α : Type*} [Fintype α] {t s : α → Fin 3}
    (h : SignLe t s) (hne : t ≠ s) :
    (Finset.univ.filter (fun a => t a ≠ 0)).card <
      (Finset.univ.filter (fun a => s a ≠ 0)).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro a ha
    have hn := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h a).resolve_left hn ▸ hn⟩
  · intro he
    apply hne
    funext a
    rcases h a with hz | heq
    · by_contra hn
      have ha : a ∈ Finset.univ.filter (fun a => s a ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz ▸ Ne.symm hn⟩
      rw [← he] at ha
      exact (Finset.mem_filter.mp ha).2 hz
    · exact heq

private lemma chain_max {n : ℕ} {K : EuclideanComplex n} {Φ : Finset (Functional n)}
    {Γ : Finset (Φ → Fin 3)} (hΓ : CellChain K Φ Γ) :
    ∃ s ∈ Γ, ∀ t ∈ Γ, SignLe t s := by
  classical
  obtain ⟨s, hs, hmax⟩ := Γ.exists_max_image
    (fun s => (Finset.univ.filter (fun a => s a ≠ 0)).card) hΓ.1
  refine ⟨s, hs, fun t ht => ?_⟩
  rcases hΓ.2.2 t ht s hs with h | h
  · exact h
  · by_cases he : s = t
    · rw [he]
      exact signLe_refl _
    · exact (not_lt_of_ge (hmax t ht) (rank_lt_of_signLe h he)).elim

private lemma chain_subset {n : ℕ} {K : EuclideanComplex n} {Φ : Finset (Functional n)}
    {Γ Δ : Finset (Φ → Fin 3)} (hΓ : CellChain K Φ Γ) (hΔ : Δ.Nonempty) (hsub : Δ ⊆ Γ) :
    CellChain K Φ Δ :=
  ⟨hΔ, fun s hs => hΓ.2.1 s (hsub hs), fun s hs t ht => hΓ.2.2 s (hsub hs) t (hsub ht)⟩

private lemma chain_hull_subset {n : ℕ} {K : EuclideanComplex n} {Φ : Finset (Functional n)}
    {b : (Φ → Fin 3) → Ambient n} {Γ : Finset (Φ → Fin 3)} {s : Φ → Fin 3}
    (hb : ∀ t, (OpenCell K Φ t).Nonempty → b t ∈ OpenCell K Φ t)
    (hne : ∀ t ∈ Γ, (OpenCell K Φ t).Nonempty) (hle : ∀ t ∈ Γ, SignLe t s) :
    convexHull ℝ (Γ.image b : Set (Ambient n)) ⊆ ClosedCell Φ s := by
  apply convexHull_min (fun x hx => ?_) (closedCell_convex Φ s)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  exact closed_of_strict (hle t ht) (hb t (hne t ht)).2

private lemma affine_weighted_sum {n : ℕ} {ι : Type*} (φ : Functional n)
    (S : Finset ι) (w : ι → ℝ) (p : ι → Ambient n) :
    ∑ i ∈ S, w i * φ (p i) =
      φ.linear (∑ i ∈ S, w i • p i) + (∑ i ∈ S, w i) * φ 0 := by
  have h (u : Ambient n) : φ u = φ.linear u + φ 0 := by
    exact congrFun φ.decomp u
  conv_lhs =>
    arg 2
    ext i
    rw [h, mul_add]
  simp only [Finset.sum_add_distrib, Finset.sum_mul, map_sum, map_smul, smul_eq_mul]

private lemma exists_defining_functionals {n : ℕ} (S : Finset (Simplex n)) :
    ∃ Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ),
      ∀ σ ∈ S, ∃ (Φ_eq Φ_ge : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ)),
        Φ_eq ⊆ Φ ∧ Φ_ge ⊆ Φ ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x) := by
  classical
  have hσ (σ : Simplex n) : ∃ (Φ_eq Φ_ge : Finset (Functional n)),
      ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x) := by
    obtain ⟨T, hT, hind, hspan⟩ := exists_subset_affineIndependent_affineSpan_eq_top σ.affineIndep
    let B : AffineBasis T ℝ (Ambient n) :=
      ⟨Subtype.val, hind, by rwa [Subtype.range_coe]⟩
    let : Finite T := B.finite
    let : Fintype T := Fintype.ofFinite T
    -- The coordinates indexed by the added basis points must vanish.
    let I : Finset T := Finset.univ.filter (fun i : T => (i : Ambient n) ∈ σ.vertices)
    let J : Finset T := Finset.univ \ I
    have hI : I.image B = σ.vertices := by
      ext x
      simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      change (∃ i : T, (i : Ambient n) ∈ σ.vertices ∧ (i : Ambient n) = x) ↔ _
      exact ⟨fun ⟨i, hi, he⟩ => he ▸ hi, fun hx => ⟨⟨x, hT hx⟩, hx, rfl⟩⟩
    refine ⟨J.image B.coord, I.image B.coord, fun x => ?_⟩
    simp only [Finset.forall_mem_image]
    constructor
    · intro hx
      have hrepr : x ∈ convexHull ℝ (I.image B : Set (Ambient n)) := hI.symm ▸ hx
      have hB : x ∈ convexHull ℝ (Set.range B) := by
        apply convexHull_mono _ hrepr
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact Set.mem_range_self i
      rw [B.convexHull_eq_nonneg_coord] at hB
      obtain ⟨w, _, hw₁, hwx⟩ := Finset.mem_convexHull'.mp hrepr
      have hBij : Function.Injective B := B.ind.injective
      rw [Finset.sum_image (fun _ _ _ _ h => hBij h)] at hw₁ hwx
      have hcomb : I.affineCombination ℝ B (fun i => w (B i)) = x := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw₁]
        exact hwx
      refine ⟨fun i hi => ?_, fun i _ => hB i⟩
      rw [← hcomb]
      exact B.coord_apply_combination_of_notMem (Finset.mem_sdiff.mp hi).2 hw₁
    · rintro ⟨heq, hge⟩
      have hsplit (f : T → ℝ) (hz : ∀ i ∈ J, f i = 0) :
          ∑ i ∈ I, f i = ∑ i, f i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i hi hn => hz i (Finset.mem_sdiff.mpr ⟨hi, hn⟩))
      have hw : ∑ i ∈ I, B.coord i x = 1 :=
        (hsplit _ heq).trans (B.sum_coord_apply_eq_one x)
      rw [Simplex.carrier, ← hI]
      have hcomb := I.centerMass_mem_convexHull (w := fun i => B.coord i x) (z := B)
        (fun i hi => hge hi) (hw.symm ▸ zero_lt_one)
        (fun i hi => Finset.mem_coe.mpr (Finset.mem_image_of_mem B hi))
      have hsum : ∑ i ∈ I, B.coord i x • B i = ∑ i, B.coord i x • B i :=
        Finset.sum_subset (Finset.subset_univ _) (fun i hi hn => by
          rw [heq (Finset.mem_sdiff.mpr ⟨hi, hn⟩), zero_smul])
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw, hsum, B.linear_combination_coord_eq_self] at hcomb
  choose eqs ges hcuts using hσ
  let Φ := S.biUnion (fun σ => eqs σ ∪ ges σ)
  exact ⟨Φ, fun σ hσ => ⟨eqs σ, ges σ,
    fun φ hφ => Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_union_left _ hφ⟩,
    fun φ hφ => Finset.mem_biUnion.mpr ⟨σ, hσ, Finset.mem_union_right _ hφ⟩, hcuts σ⟩⟩

private lemma closedCell_subset_simplices {n : ℕ}
    (K₁ K₂ : EuclideanComplex n) (heq : K₁.polyhedron = K₂.polyhedron)
    (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (hcut₁ : ∀ σ ∈ K₁.simplices, ∃ Φ_eq Φ_ge, Φ_eq ⊆ Φ ∧ Φ_ge ⊆ Φ ∧
      ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x))
    (hcut₂ : ∀ σ ∈ K₂.simplices, ∃ Φ_eq Φ_ge, Φ_eq ⊆ Φ ∧ Φ_ge ⊆ Φ ∧
      ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x))
    (s : Φ → Fin 3) (hne : (OpenCell K₁ Φ s).Nonempty) :
    (∃ σ₁ ∈ K₁.simplices, ClosedCell Φ s ⊆ σ₁.carrier) ∧
    (∃ σ₂ ∈ K₂.simplices, ClosedCell Φ s ⊆ σ₂.carrier) ∧
    Bornology.IsBounded (ClosedCell Φ s) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hloc (K : EuclideanComplex n) (hx : x₀ ∈ K.polyhedron)
      (hcut : ∀ σ ∈ K.simplices, ∃ Φ_eq Φ_ge, Φ_eq ⊆ Φ ∧ Φ_ge ⊆ Φ ∧
        ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x)) :
      ∃ σ ∈ K.simplices, ClosedCell Φ s ⊆ σ.carrier := by
    obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨Φ_eq, Φ_ge, heq, hge, hσcut⟩ := hcut σ hσ
    have h₀ := (hσcut x₀).mp hxσ
    refine ⟨σ, hσ, fun x hx => (hσcut x).mpr ⟨fun φ hφ => ?_, fun φ hφ => ?_⟩⟩
    · let i : Φ := ⟨φ, heq hφ⟩
      have hi := (strict_zero_iff (hx₀.2 i)).mp (h₀.1 φ hφ)
      simpa [hi, ClosedSignCond, i] using hx i
    · let i : Φ := ⟨φ, hge hφ⟩
      have hi := hx₀.2 i
      have hxi := hx i
      have hn : 0 ≤ i.1 x₀ := h₀.2 φ hφ
      change 0 ≤ i.1 x
      generalize s i = a at hi hxi
      fin_cases a <;> simp_all [StrictSignCond, ClosedSignCond, not_le_of_gt]
  obtain ⟨σ, hσ, hsub⟩ := hloc K₁ hx₀.1 hcut₁
  exact ⟨⟨σ, hσ, hsub⟩, hloc K₂ (heq ▸ hx₀.1) hcut₂,
    ((σ.vertices.finite_toSet.isCompact_convexHull ℝ).isBounded).subset hsub⟩

private lemma exists_separating_functional {α : Type*} {t s : α → Fin 3}
    (hle : SignLe t s) (hne : t ≠ s) : ∃ a, t a = 0 ∧ s a ≠ 0 := by
  by_contra! h
  apply hne
  funext a
  exact (hle a).elim (fun hz => hz.trans (h a hz).symm) id

private lemma cellChain_affineIndep {n : ℕ}
    (K₁ : EuclideanComplex n) (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (b : (Φ → Fin 3) → EuclideanSpace ℝ (Fin n))
    (hb : ∀ s, (OpenCell K₁ Φ s).Nonempty → b s ∈ OpenCell K₁ Φ s)
    {Γ : Finset (Φ → Fin 3)} (hΓ : CellChain K₁ Φ Γ) :
    AffineIndependent ℝ (fun v : Γ.image b => (v : EuclideanSpace ℝ (Fin n))) := by
  classical
  have hind : AffineIndependent ℝ (fun t : Γ => b t) := by
    rw [affineIndependent_iff]
    intro S w hw hsum i hi
    by_contra hn
    let T := S.filter (fun j => w j ≠ 0)
    have hT : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
    let rank (j : Γ) := (Finset.univ.filter (fun a => j.1 a ≠ 0)).card
    have le_of_rank (j l : Γ) (h : rank j ≤ rank l) : SignLe j.1 l.1 := by
      rcases hΓ.2.2 j j.2 l l.2 with hle | hle
      · exact hle
      · by_cases he : j.1 = l.1
        · rw [he]
          exact signLe_refl _
        · exact (not_lt_of_ge h (rank_lt_of_signLe hle (Ne.symm he))).elim
    obtain ⟨j, hj, hjmax⟩ := T.exists_max_image rank hT
    have hjS := (Finset.mem_filter.mp hj).1
    have hjw := (Finset.mem_filter.mp hj).2
    by_cases htail : (T.erase j).Nonempty
    · -- A coordinate that separates the two largest cells vanishes on the whole tail.
      obtain ⟨l, hl, hlmax⟩ := (T.erase j).exists_max_image rank htail
      have hlj := (Finset.mem_erase.mp hl).2
      have hlne : l.1 ≠ j.1 := fun he => (Finset.mem_erase.mp hl).1 (Subtype.ext he)
      obtain ⟨φ, hφl, hφj⟩ := exists_separating_functional (le_of_rank l j (hjmax l hlj)) hlne
      have ht (a : Γ) (ha : a ∈ T.erase j) : φ.1 (b a) = 0 := by
        apply (strict_zero_iff ((hb a (hΓ.2.1 a a.2)).2 φ)).mpr
        exact (le_of_rank a l (hlmax a ha) φ).elim id (fun he => he.trans hφl)
      have hsumφ : ∑ a ∈ S, w a * φ.1 (b a) = 0 := by
        rw [affine_weighted_sum φ.1 S w (fun a => b a), hw, hsum, map_zero, zero_mul, add_zero]
      rw [Finset.sum_eq_single j] at hsumφ
      · have hbφ := (mul_eq_zero.mp hsumφ).resolve_left hjw
        exact hφj ((strict_zero_iff ((hb j (hΓ.2.1 j j.2)).2 φ)).mp hbφ)
      · intro a ha haj
        by_cases hwa : w a = 0
        · simp [hwa]
        · rw [ht a (Finset.mem_erase.mpr ⟨haj, Finset.mem_filter.mpr ⟨ha, hwa⟩⟩), mul_zero]
      · exact fun h => (h hjS).elim
    · rw [Finset.sum_eq_single j] at hw
      · exact hjw hw
      · intro a ha haj
        by_contra hwa
        exact htail ⟨a, Finset.mem_erase.mpr ⟨haj, Finset.mem_filter.mpr ⟨ha, hwa⟩⟩⟩
      · exact fun h => (h hjS).elim
  let f : Γ → Γ.image b := fun t => ⟨b t, Finset.mem_image_of_mem b t.2⟩
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp v.2
    exact ⟨⟨t, ht⟩, Subtype.ext he⟩
  let e : Γ.image b ↪ Γ := ⟨Function.surjInv hf, Function.injective_surjInv hf⟩
  have he : (fun t : Γ => b t) ∘ e = fun v : Γ.image b => (v : Ambient n) :=
    funext (fun v => congrArg Subtype.val (Function.rightInverse_surjInv hf v))
  simpa only [he] using hind.comp_embedding e


private abbrev ChainHull {n : ℕ} {α : Type*} (b : α → Ambient n) (Γ : Finset α) :=
  convexHull ℝ (Γ.image b : Set (Ambient n))

private lemma chainHull_mono {n : ℕ} {α : Type*} {b : α → Ambient n} {Γ Δ : Finset α}
    (h : Γ ⊆ Δ) : ChainHull b Γ ⊆ ChainHull b Δ :=
  convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image h))

private lemma center_mem_chainHull {n : ℕ} {α : Type*} {b : α → Ambient n} {Γ : Finset α}
    {s : α} (hs : s ∈ Γ) : b s ∈ ChainHull b Γ :=
  subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem b hs))

private lemma chain_tail_boundary {n : ℕ} {K : EuclideanComplex n} {Φ : Finset (Functional n)}
    {b : (Φ → Fin 3) → Ambient n}
    (hb : ∀ t, (OpenCell K Φ t).Nonempty → b t ∈ OpenCell K Φ t)
    {Γ : Finset (Φ → Fin 3)} (hΓ : CellChain K Φ Γ) {s : Φ → Fin 3}
    (hmax : ∀ t ∈ Γ, SignLe t s) [DecidableEq (Φ → Fin 3)]
    {y : Ambient n} (hy : y ∈ ChainHull b (Γ.erase s)) :
    y ∈ ClosedCell Φ s ∧ ¬ (∀ φ : Φ, StrictSignCond (s φ) φ.1 y) := by
  have hne : (Γ.erase s).Nonempty := by
    by_contra hn
    simp [ChainHull, Finset.not_nonempty_iff_eq_empty.mp hn] at hy
  have htail := chain_subset hΓ hne (Finset.erase_subset _ _)
  obtain ⟨t, ht, htmax⟩ := chain_max htail
  obtain ⟨φ, hφt, hφs⟩ := exists_separating_functional
    (hmax t (Finset.erase_subset _ _ ht)) (Finset.mem_erase.mp ht).1
  have hyt := chain_hull_subset hb htail.2.1 htmax hy
  have hyφ : φ.1 y = 0 := by
    simpa [ClosedSignCond, hφt] using hyt φ
  exact ⟨chain_hull_subset hb htail.2.1 (fun u hu => hmax u (Finset.erase_subset _ _ hu)) hy,
    fun h => hφs ((strict_zero_iff (h φ)).mp hyφ)⟩

private lemma chain_hull_top {n : ℕ} {K : EuclideanComplex n} {Φ : Finset (Functional n)}
    {b : (Φ → Fin 3) → Ambient n}
    (hb : ∀ t, (OpenCell K Φ t).Nonempty → b t ∈ OpenCell K Φ t)
    {Γ : Finset (Φ → Fin 3)} (hΓ : CellChain K Φ Γ) {s : Φ → Fin 3} (hs : s ∈ Γ)
    (hmax : ∀ t ∈ Γ, SignLe t s) [DecidableEq (Φ → Fin 3)]
    {x : Ambient n} (hx : x ∈ ChainHull b Γ) (hout : x ∉ ChainHull b (Γ.erase s)) :
    pointSign Φ x = s ∧ (x = b s ∨ ∃ y ∈ ChainHull b (Γ.erase s),
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ AffineMap.lineMap (b s) y r = x) := by
  classical
  have hbs := (hb s (hΓ.2.1 s hs)).2
  by_cases he : x = b s
  · exact ⟨he.symm ▸ pointSign_eq hbs, Or.inl he⟩
  have hins : (Γ.image b : Set (Ambient n)) = insert (b s) ((Γ.erase s).image b : Set (Ambient n)) := by
    rw [← Finset.coe_insert, ← Finset.image_insert, Finset.insert_erase hs]
  change x ∈ convexHull ℝ (Γ.image b : Set (Ambient n)) at hx
  rw [hins] at hx
  have ht : (((Γ.erase s).image b : Finset (Ambient n)) : Set (Ambient n)).Nonempty := by
    by_contra hn
    simp [Set.not_nonempty_iff_eq_empty.mp hn, he] at hx
  rw [convexHull_insert ht] at hx
  obtain ⟨p, hp, y, hy, hx⟩ := mem_convexJoin.mp hx
  obtain rfl : p = b s := hp
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨r, hr, hline⟩ := hx
  have hr₀ : 0 < r := lt_of_le_of_ne hr.1 (fun hz => he (by simpa [← hz] using hline.symm))
  have hr₁ : r < 1 := lt_of_le_of_ne hr.2 (fun ho => by
    rw [ho, AffineMap.lineMap_apply_one] at hline
    exact hout (hline ▸ hy))
  have hyclosed := (chain_tail_boundary hb hΓ hmax hy).1
  refine ⟨pointSign_eq (fun φ => hline ▸ lineMap_strict hbs hyclosed hr₀.le hr₁ φ),
    Or.inr ⟨y, hy, r, hr₀, hr₁, hline⟩⟩

private lemma ray_endpoint_unique {n : ℕ} {Φ : Finset (Functional n)} {s : Φ → Fin 3}
    {p y z x : Ambient n} (hp : ∀ φ : Φ, StrictSignCond (s φ) φ.1 p)
    (hy : y ∈ ClosedCell Φ s) (hz : z ∈ ClosedCell Φ s)
    (hy' : ¬ ∀ φ : Φ, StrictSignCond (s φ) φ.1 y)
    (hz' : ¬ ∀ φ : Φ, StrictSignCond (s φ) φ.1 z)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hry : AffineMap.lineMap p y r = x) (htz : AffineMap.lineMap p z t = x) : y = z := by
  have recover {u : Ambient n} {a : ℝ} (ha : 0 < a) (hu : AffineMap.lineMap p u a = x)
      (c : ℝ) : AffineMap.lineMap p x (c / a) = AffineMap.lineMap p u c := by
    rw [← hu, AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ha.ne']
  have strict_of_lt {u v : Ambient n} {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
      (had : a < d) (hu : AffineMap.lineMap p u a = x) (hv : AffineMap.lineMap p v d = x)
      (huc : u ∈ ClosedCell Φ s) : ∀ φ : Φ, StrictSignCond (s φ) φ.1 v := by
    have he : AffineMap.lineMap p u (a / d) = v := by
      have hratio : a / d / a = 1 / d := by
        field_simp
      rw [← recover ha hu (a / d), hratio, recover hd hv 1, AffineMap.lineMap_apply_one]
    rw [← he]
    exact lineMap_strict hp huc (div_nonneg ha.le hd.le) ((div_lt_one hd).2 had)
  have he : r = t := le_antisymm
    (le_of_not_gt (fun h => hy' (strict_of_lt ht hr h htz hry hz)))
    (le_of_not_gt (fun h => hz' (strict_of_lt hr ht h hry htz hy)))
  have hyx := recover hr hry 1
  have hzx := recover ht htz 1
  rw [AffineMap.lineMap_apply_one, he] at hyx
  rw [AffineMap.lineMap_apply_one] at hzx
  exact hyx.symm.trans hzx

private lemma cellChain_inter {n : ℕ}
    (K₁ : EuclideanComplex n) (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (b : (Φ → Fin 3) → EuclideanSpace ℝ (Fin n))
    (hb : ∀ s, (OpenCell K₁ Φ s).Nonempty → b s ∈ OpenCell K₁ Φ s)
    {Γ₁ Γ₂ : Finset (Φ → Fin 3)} (hΓ₁ : CellChain K₁ Φ Γ₁) (hΓ₂ : CellChain K₁ Φ Γ₂)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x ∈ convexHull ℝ ((Γ₁.image b : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
    (hx₂ : x ∈ convexHull ℝ ((Γ₂.image b : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :
    (Γ₁ ∩ Γ₂).Nonempty ∧
      x ∈ convexHull ℝ (((Γ₁ ∩ Γ₂).image b : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let goal (Γ Δ : Finset (Φ → Fin 3)) (x : Ambient n) :=
    (Γ ∩ Δ).Nonempty ∧ x ∈ ChainHull b (Γ ∩ Δ)
  have mono {Γ Δ Γ' Δ' : Finset (Φ → Fin 3)} (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ')
      {x : Ambient n} (h : goal Γ Δ x) : goal Γ' Δ' x := by
    have hsub : Γ ∩ Δ ⊆ Γ' ∩ Δ' := Finset.inter_subset_inter hΓ hΔ
    exact ⟨h.1.mono hsub, chainHull_mono hsub h.2⟩
  change goal Γ₁ Γ₂ x
  have main (k : ℕ) : ∀ (Γ Δ : Finset (Φ → Fin 3)), Γ.card + Δ.card = k →
      CellChain K₁ Φ Γ → CellChain K₁ Φ Δ →
      ∀ x ∈ ChainHull b Γ, x ∈ ChainHull b Δ → goal Γ Δ x := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro Γ Δ hk hΓ hΔ x hx hx'
      obtain ⟨s, hs, hsmax⟩ := chain_max hΓ
      obtain ⟨t, ht, htmax⟩ := chain_max hΔ
      have hΓlt := Finset.card_erase_lt_of_mem hs
      have hΔlt := Finset.card_erase_lt_of_mem ht
      have nonempty_of_mem {T : Finset (Φ → Fin 3)} {y : Ambient n}
          (hy : y ∈ ChainHull b T) : T.Nonempty := by
        by_contra hn
        simp [ChainHull, Finset.not_nonempty_iff_eq_empty.mp hn] at hy
      by_cases hxt : x ∈ ChainHull b (Γ.erase s)
      · exact mono (Finset.erase_subset _ _) (Finset.Subset.refl _)
          (ih _ (by omega) _ _ rfl
            (chain_subset hΓ (nonempty_of_mem hxt) (Finset.erase_subset _ _)) hΔ x hxt hx')
      by_cases hxt' : x ∈ ChainHull b (Δ.erase t)
      · exact mono (Finset.Subset.refl _) (Finset.erase_subset _ _)
          (ih _ (by omega) _ _ rfl hΓ
            (chain_subset hΔ (nonempty_of_mem hxt') (Finset.erase_subset _ _)) x hx hxt')
      -- The sign of x identifies the common largest cell once neither tail contains x.
      obtain ⟨hxs, hrepr⟩ := chain_hull_top hb hΓ hs hsmax hx hxt
      obtain ⟨hxtop, hrepr'⟩ := chain_hull_top hb hΔ ht htmax hx' hxt'
      have hst := hxs.symm.trans hxtop
      rw [← hst] at ht htmax hΔlt hrepr'
      have hmem : s ∈ Γ ∩ Δ := Finset.mem_inter.mpr ⟨hs, ht⟩
      have hcenter := center_mem_chainHull (b := b) hmem
      by_cases he : x = b s
      · exact ⟨⟨s, hmem⟩, he.symm ▸ hcenter⟩
      obtain ⟨y, hy, r, hr, hr', hry⟩ := hrepr.resolve_left he
      obtain ⟨z, hz, t, ht₀, _, htz⟩ := hrepr'.resolve_left he
      have hyb := chain_tail_boundary hb hΓ hsmax hy
      have hzb := chain_tail_boundary hb hΔ htmax hz
      have heyz := ray_endpoint_unique (hb s (hΓ.2.1 s hs)).2 hyb.1 hzb.1 hyb.2 hzb.2 hr ht₀ hry htz
      subst z
      have hycommon := mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        (ih _ (by omega) _ _ rfl
          (chain_subset hΓ (nonempty_of_mem hy) (Finset.erase_subset _ _))
          (chain_subset hΔ (nonempty_of_mem hz) (Finset.erase_subset _ _)) y hy hz)
      exact ⟨⟨s, hmem⟩, hry ▸ (convex_convexHull ℝ _).segment_subset hcenter hycommon.2
        (lineMap_mem_segment ℝ _ _ ⟨hr.le, hr'.le⟩)⟩
  exact main _ Γ₁ Γ₂ rfl hΓ₁ hΓ₂ x hx₁ hx₂

private lemma ray_to_boundary {n : ℕ} {Φ : Finset (Functional n)} {s : Φ → Fin 3}
    {p x : Ambient n} (hp : ∀ φ : Φ, StrictSignCond (s φ) φ.1 p) (hx : x ∈ ClosedCell Φ s)
    (hne : x ≠ p) (hbdd : Bornology.IsBounded (ClosedCell Φ s)) :
    ∃ r : ℝ, 1 ≤ r ∧ AffineMap.lineMap p x r ∈ ClosedCell Φ s ∧
      ¬ (∀ φ : Φ, StrictSignCond (s φ) φ.1 (AffineMap.lineMap p x r)) := by
  let L : ℝ →ᵃ[ℝ] Ambient n := AffineMap.lineMap p x
  let A := L ⁻¹' ClosedCell Φ s
  have hA₁ : (1 : ℝ) ∈ A := by simpa [A, L] using hx
  have hc : IsClosed A :=
    (closedCell_isClosed Φ s).preimage L.continuous_of_finiteDimensional
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall p).mp hbdd
  have hnorm : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hbound : BddAbove A := by
    refine ⟨max 0 (R / ‖x - p‖), fun t ht => ?_⟩
    by_cases h : 0 ≤ t
    · apply (le_max_right _ _).trans' ((le_div_iff₀ hnorm).mpr ?_)
      have htR := Metric.mem_closedBall.mp (hR ht)
      change dist (AffineMap.lineMap p x t) p ≤ R at htR
      rwa [dist_eq_norm, AffineMap.lineMap_apply_module', add_sub_cancel_right,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg h] at htR
    · exact (le_of_not_ge h).trans (le_max_left _ _)
  -- Closedness gives a last point on the ray. Strict inequalities would allow it to extend.
  obtain ⟨hAr, hmax⟩ := hc.isGreatest_csSup ⟨1, hA₁⟩ hbound
  refine ⟨sSup A, hmax hA₁, hAr, ?_⟩
  intro hstrict
  let B : Set ℝ := ⋂ φ : {φ : Φ // s φ ≠ 0}, {t | StrictSignCond (s φ.1) φ.1.1 (L t)}
  have hB : IsOpen B := by
    apply isOpen_iInter_of_finite
    intro φ
    have hcφ := φ.1.1.continuous_of_finiteDimensional.comp L.continuous_of_finiteDimensional
    have hneφ := φ.2
    generalize s φ.1 = a at hneφ ⊢
    fin_cases a
    · exact (hneφ rfl).elim
    · exact isOpen_lt continuous_const hcφ
    · exact isOpen_lt hcφ continuous_const
  have hrB : sSup A ∈ B := Set.mem_iInter.mpr (fun φ => hstrict φ.1)
  obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hB.mem_nhds hrB)
  obtain ⟨t, hrt, htu⟩ := exists_between hu
  have htB := Set.mem_iInter.mp (hsub ⟨hl.trans hrt, htu⟩)
  have htA : t ∈ A := by
    change L t ∈ ClosedCell Φ s
    intro φ
    by_cases hφ : s φ = 0
    · have hpφ := (strict_zero_iff (hp φ)).mpr hφ
      have hxφ : φ.1 x = 0 := by simpa [ClosedSignCond, hφ] using hx φ
      apply closed_of_zero _
      simp [L, AffineMap.apply_lineMap, hpφ, hxφ]
    · exact strict_to_closed (htB ⟨φ, hφ⟩)
  exact (not_lt_of_ge (hmax htA) hrt)

private lemma mem_convexHull_cellChain_of_mem_closedCell {n : ℕ}
    (K₁ : EuclideanComplex n) (Φ : Finset (EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] ℝ))
    (b : (Φ → Fin 3) → EuclideanSpace ℝ (Fin n))
    (hb : ∀ s, (OpenCell K₁ Φ s).Nonempty → b s ∈ OpenCell K₁ Φ s)
    (hsub_poly : ∀ s, (OpenCell K₁ Φ s).Nonempty → ClosedCell Φ s ⊆ K₁.polyhedron)
    (hbdd : ∀ s, (OpenCell K₁ Φ s).Nonempty → Bornology.IsBounded (ClosedCell Φ s)) :
    ∀ (k : ℕ) (s : Φ → Fin 3),
      (OpenCell K₁ Φ s).Nonempty →
      (Finset.univ.filter (fun φ : Φ => s φ ≠ 0)).card ≤ k →
      ∀ x ∈ ClosedCell Φ s,
        ∃ Γ : Finset (Φ → Fin 3),
          CellChain K₁ Φ Γ ∧
          (∀ t ∈ Γ, SignLe t s) ∧
          x ∈ convexHull ℝ ((Γ.image b : Finset (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hs hk x hx
    by_cases he : x = b s
    · refine ⟨{s}, ⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_, ?_⟩
      · simpa using hs
      · simp [signLe_refl]
      · simp [signLe_refl]
      · exact he.symm ▸ center_mem_chainHull (Finset.mem_singleton_self s)
    obtain ⟨r, hr, hy, hy'⟩ := ray_to_boundary (hb s hs).2 hx he (hbdd s hs)
    let y := AffineMap.lineMap (b s) x r
    let t := pointSign Φ y
    have hts : SignLe t s := pointSign_le hy
    have htne : t ≠ s := by
      intro h
      have hsign : ∀ φ : Φ, StrictSignCond (t φ) φ.1 y := strict_pointSign Φ y
      rw [h] at hsign
      exact hy' hsign
    have htk := (rank_lt_of_signLe hts htne).trans_le hk
    have htopen : y ∈ OpenCell K₁ Φ t := ⟨hsub_poly s hs hy, strict_pointSign Φ y⟩
    have hyCell : y ∈ ClosedCell Φ t :=
      closed_of_strict (signLe_refl _) (strict_pointSign Φ y)
    obtain ⟨Γ, hΓ, hΓt, hyΓ⟩ := ih _ htk t ⟨y, htopen⟩ le_rfl y hyCell
    have hΓs : ∀ u ∈ Γ, SignLe u s := fun u hu => signLe_trans (hΓt u hu) hts
    have hchain : CellChain K₁ Φ (insert s Γ) := by
      refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with heq | hu
        · exact heq.symm ▸ hs
        · exact hΓ.2.1 u hu
      · intro u hu v hv
        rcases Finset.mem_insert.mp hu with heq | hu
        · rw [heq]
          rcases Finset.mem_insert.mp hv with heq' | hv
          · rw [heq']
            exact Or.inl (signLe_refl _)
          · exact Or.inr (hΓs v hv)
        · rcases Finset.mem_insert.mp hv with heq | hv
          · rw [heq]
            exact Or.inl (hΓs u hu)
          · exact hΓ.2.2 u hu v hv
    refine ⟨insert s Γ, hchain, fun u hu => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hu with heq | hu
      · rw [heq]
        exact signLe_refl _
      · exact hΓs u hu
    · have hsegment := (convex_convexHull ℝ _).segment_subset
        (center_mem_chainHull (b := b) (Finset.mem_insert_self s Γ))
        (chainHull_mono (Finset.subset_insert s Γ) hyΓ)
        (lineMap_mem_segment ℝ (b s) y
          ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hr⟩)
      simpa only [y, AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ (show r ≠ 0 by linarith),
        AffineMap.lineMap_apply_one] using hsegment

private lemma closedSign_cases {n : ℕ} (a : Fin 3) (ψ : Functional n) (T : Set (Ambient n))
    (h : ∀ x ∈ T, ClosedSignCond a ψ x) :
    (∀ x ∈ T, 0 ≤ ψ x) ∨ (∀ x ∈ T, ψ x ≤ 0) := by
  match a, h with
  | 0, h => exact Or.inl fun x hx => le_of_eq (h x hx).symm
  | 1, h => exact Or.inl h
  | 2, h => exact Or.inr h

/-- Generalized common-refinement construction: a finite complex admits a finite subdivision
on each simplex of which every functional of a prescribed finite family has constant weak sign. -/
private lemma exists_subdivision_signConst {n : ℕ}
    (K₁ : EuclideanComplex n) (h₁ : K₁.IsFinite) (Ψ : Finset (Functional n)) :
    ∃ K : EuclideanComplex n, K.IsFinite ∧ K.IsSubdivision K₁ ∧
      ∀ σ ∈ K.simplices, ∀ ψ ∈ Ψ,
        (∀ x ∈ σ.carrier, 0 ≤ ψ x) ∨ (∀ x ∈ σ.carrier, ψ x ≤ 0) := by
  classical
  obtain ⟨Φ₀, hΦ₀⟩ := exists_defining_functionals h₁.toFinset
  let Φ : Finset (Functional n) := Φ₀ ∪ Ψ
  have hcut₁ : ∀ σ ∈ K₁.simplices, ∃ Φ_eq Φ_ge, Φ_eq ⊆ Φ ∧ Φ_ge ⊆ Φ ∧
      ∀ x, x ∈ σ.carrier ↔ (∀ φ ∈ Φ_eq, φ x = 0) ∧ (∀ φ ∈ Φ_ge, 0 ≤ φ x) := by
    intro σ hσ
    obtain ⟨Φ_eq, Φ_ge, he, hg, hc⟩ := hΦ₀ σ (h₁.mem_toFinset.mpr hσ)
    exact ⟨Φ_eq, Φ_ge, he.trans Finset.subset_union_left,
      hg.trans Finset.subset_union_left, hc⟩
  have hcell := closedCell_subset_simplices K₁ K₁ rfl Φ hcut₁ hcut₁
  let b (s : Φ → Fin 3) : Ambient n :=
    if h : (OpenCell K₁ Φ s).Nonempty then h.choose else 0
  have hb (s : Φ → Fin 3) (h : (OpenCell K₁ Φ s).Nonempty) : b s ∈ OpenCell K₁ Φ s := by
    simpa [b, dif_pos h] using h.choose_spec
  let chainSimplex (Γ : Finset (Φ → Fin 3)) (hΓ : CellChain K₁ Φ Γ) : Simplex n :=
    ⟨Γ.image b, hΓ.1.image b, cellChain_affineIndep K₁ Φ b hb hΓ⟩
  let S : Set (Simplex n) := Set.range
    (fun Γ : {Γ // CellChain K₁ Φ Γ} => chainSimplex Γ.1 Γ.2)
  have hfin : S.Finite := Set.finite_range _
  let : Finite S := hfin
  have memS (Γ : Finset (Φ → Fin 3)) (hΓ : CellChain K₁ Φ Γ) : chainSimplex Γ hΓ ∈ S :=
    ⟨⟨Γ, hΓ⟩, rfl⟩
  have simplex_eq {σ τ : Simplex n} (h : σ.vertices = τ.vertices) : σ = τ := by
    cases σ
    cases τ
    cases h
    rfl
  let K : EuclideanComplex n := {
    simplices := S
    locallyFinite := locallyFinite_of_finite _
    face_closed := by
      intro σ τ hσ hface
      obtain ⟨⟨Γ, hΓ⟩, rfl⟩ := hσ
      let Δ := Γ.filter (fun t => b t ∈ τ.vertices)
      have him : Δ.image b = τ.vertices := by
        ext v
        constructor
        · intro hv
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_filter.mp ht).2
        · intro hv
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hface hv)
          exact Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨ht, hv⟩)
      have hΔ : CellChain K₁ Φ Δ := chain_subset hΓ
        (Finset.Nonempty.of_image (him ▸ τ.nonempty)) (Finset.filter_subset _ _)
      have hτ : chainSimplex Δ hΔ = τ := simplex_eq him
      exact hτ ▸ memS Δ hΔ
    inter_face := by
      intro σ τ hσ hτ hne
      obtain ⟨⟨Γ, hΓ⟩, rfl⟩ := hσ
      obtain ⟨⟨Δ, hΔ⟩, rfl⟩ := hτ
      obtain ⟨x, hx, hx'⟩ := hne
      have hI := (cellChain_inter K₁ Φ b hb hΓ hΔ hx hx').1
      have hchain := chain_subset hΓ hI Finset.inter_subset_left
      refine ⟨chainSimplex (Γ ∩ Δ) hchain, memS _ hchain,
        Finset.image_subset_image Finset.inter_subset_left,
        Finset.image_subset_image Finset.inter_subset_right, ?_⟩
      exact (Set.subset_inter (chainHull_mono Finset.inter_subset_left)
        (chainHull_mono Finset.inter_subset_right)).antisymm
          (fun y hy => (cellChain_inter K₁ Φ b hb hΓ hΔ hy.1 hy.2).2)
  }
  have contained (σ : Simplex n) (hσ : σ ∈ K.simplices) :
      ∃ s : Φ → Fin 3, σ.carrier ⊆ ClosedCell Φ s ∧
        ∃ τ ∈ K₁.simplices, σ.carrier ⊆ τ.carrier := by
    obtain ⟨⟨Γ, hΓ⟩, rfl⟩ := hσ
    obtain ⟨s, hs, hmax⟩ := chain_max hΓ
    have hsub := chain_hull_subset hb hΓ.2.1 hmax
    obtain ⟨⟨τ₁, hτ₁, hs₁⟩, _, _⟩ := hcell s (hΓ.2.1 s hs)
    exact ⟨s, hsub, τ₁, hτ₁, hsub.trans hs₁⟩
  have hpoly : K.polyhedron = K₁.polyhedron := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨_, _, τ, hτ, hsub⟩ := contained σ hσ
      exact Set.mem_iUnion₂.mpr ⟨τ, hτ, hsub hxσ⟩
    · intro x hx
      let s := pointSign Φ x
      have hs : (OpenCell K₁ Φ s).Nonempty := ⟨x, hx, strict_pointSign Φ x⟩
      have hsub (t : Φ → Fin 3) (ht : (OpenCell K₁ Φ t).Nonempty) :
          ClosedCell Φ t ⊆ K₁.polyhedron := by
        obtain ⟨σ, hσ, hst⟩ := (hcell t ht).1
        exact fun y hy => Set.mem_iUnion₂.mpr ⟨σ, hσ, hst hy⟩
      have hbounded := fun t ht => (hcell t ht).2.2
      have hxcell : x ∈ ClosedCell Φ s :=
        closed_of_strict (signLe_refl _) (strict_pointSign Φ x)
      obtain ⟨Γ, hΓ, _, hxΓ⟩ := mem_convexHull_cellChain_of_mem_closedCell
        K₁ Φ b hb hsub hbounded _ s hs le_rfl x hxcell
      exact Set.mem_iUnion₂.mpr ⟨chainSimplex Γ hΓ, memS Γ hΓ, hxΓ⟩
  refine ⟨K, hfin, ⟨hpoly, fun σ hσ => ?_⟩, fun σ hσ ψ hψ => ?_⟩
  · obtain ⟨_, _, τ, hτ, hsub⟩ := contained σ hσ
    exact ⟨τ, hτ, hsub⟩
  obtain ⟨s, hsub, _⟩ := contained σ hσ
  let i : Φ := ⟨ψ, Finset.mem_union_right _ hψ⟩
  exact closedSign_cases (s i) ψ σ.carrier (fun x hx => hsub hx i)

/-- If an affine functional has constant weak sign on a simplex and is nonnegative at its
centroid, it is nonnegative on the whole simplex. -/
private lemma nonneg_on_of_centroid {n : ℕ} (ρ : Simplex n) (ψ : Functional n)
    (hsign : (∀ x ∈ ρ.carrier, 0 ≤ ψ x) ∨ (∀ x ∈ ρ.carrier, ψ x ≤ 0))
    (h0 : 0 ≤ ψ (∑ v ∈ ρ.vertices, ((ρ.vertices.card : ℝ)⁻¹) • v)) :
    ∀ x ∈ ρ.carrier, 0 ≤ ψ x := by
  rcases hsign with h | h
  · exact h
  have hk : (0 : ℝ) < (ρ.vertices.card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr ρ.nonempty.card_pos)
  have hw1 : ∑ _v ∈ ρ.vertices, (ρ.vertices.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr ρ.nonempty.card_pos.ne')
  have hval : ψ (∑ v ∈ ρ.vertices, ((ρ.vertices.card : ℝ)⁻¹) • v) =
      ∑ v ∈ ρ.vertices, (ρ.vertices.card : ℝ)⁻¹ * ψ v := by
    have hw := affine_weighted_sum ψ ρ.vertices (fun _ => (ρ.vertices.card : ℝ)⁻¹) (fun v => v)
    rw [hw, hw1, one_mul]
    exact congrFun ψ.decomp _
  have hvle : ∀ v ∈ ρ.vertices, (ρ.vertices.card : ℝ)⁻¹ * ψ v ≤ 0 := fun v hv =>
    mul_nonpos_of_nonneg_of_nonpos hk.le (h v (subset_convexHull ℝ _ hv))
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hvle).mp
    (le_antisymm (Finset.sum_nonpos hvle) (hval ▸ h0))
  have hvert : (ρ.vertices : Set (Ambient n)) ⊆ ψ ⁻¹' Set.Ici 0 := by
    intro v hv
    have := hzero v hv
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hk.ne'
    · simp [h']
  intro x hx
  exact convexHull_min hvert ((convex_Ici (0 : ℝ)).affine_preimage ψ) hx


/-! ### The standard triangle -/

private noncomputable def e1 : Ambient 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
private noncomputable def e2 : Ambient 2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]

private noncomputable def V3 : Finset (Ambient 2) := {0, e1, e2}

private noncomputable def Δs : Set (Ambient 2) :=
  convexHull ℝ ({(0 : EuclideanSpace ℝ (Fin 2)),
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]} : Set (EuclideanSpace ℝ (Fin 2)))

private lemma V3_coe : (V3 : Set (Ambient 2)) = {0, e1, e2} := by simp [V3]

private lemma Δs_eq : Δs = convexHull ℝ (V3 : Set (Ambient 2)) := by
  rw [V3_coe]; rfl

private lemma mem_Δs (x : Ambient 2) : x ∈ Δs ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  let fx : Ambient 2 →ᵃ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2) : Ambient 2 →L[ℝ] ℝ).toLinearMap.toAffineMap
  let fy : Ambient 2 →ᵃ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2) : Ambient 2 →L[ℝ] ℝ).toLinearMap.toAffineMap
  have hfx : ∀ z, fx z = z 0 := fun z => rfl
  have hfy : ∀ z, fy z = z 1 := fun z => rfl
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · have := convexHull_min (t := fx ⁻¹' Set.Ici 0) ?_
        ((convex_Ici (0 : ℝ)).affine_preimage fx) hx
      · simpa [hfx] using this
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> simp [hfx]
    · have := convexHull_min (t := fy ⁻¹' Set.Ici 0) ?_
        ((convex_Ici (0 : ℝ)).affine_preimage fy) hx
      · simpa [hfy] using this
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> simp [hfy]
    · have := convexHull_min (t := (fx + fy) ⁻¹' Set.Iic 1) ?_
        ((convex_Iic (1 : ℝ)).affine_preimage (fx + fy)) hx
      · simpa [hfx, hfy] using this
      · intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl <;> simp [hfx, hfy]
  · rintro ⟨h0, h1, h2⟩
    have hmem : ∀ p ∈ ({(0 : EuclideanSpace ℝ (Fin 2)),
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]} : Set (EuclideanSpace ℝ (Fin 2))),
        p ∈ Δs := fun p hp => subset_convexHull ℝ _ hp
    have hc : Convex ℝ Δs := convex_convexHull ℝ _
    have hx : x = (1 - x 0 - x 1) • (0 : Ambient 2) +
        x 0 • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]) +
        x 1 • ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]) := by
      ext i; fin_cases i <;> simp
    rw [hx]
    have key := hc.sum_mem (t := (Finset.univ : Finset (Fin 3)))
      (w := ![1 - x 0 - x 1, x 0, x 1])
      (z := ![(0 : Ambient 2), (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (fun i _ => by
        apply hmem
        fin_cases i <;> simp)
    simpa [Fin.sum_univ_three, add_assoc] using key

/-! ### Subcomplexes -/

private lemma simplex_eq_of_vertices {n : ℕ} {σ τ : Simplex n} (h : σ.vertices = τ.vertices) :
    σ = τ := by
  cases σ
  cases τ
  cases h
  rfl

/-- The subcomplex of `K` spanned by a face-closed family of its simplices. -/
private def subComplex {n : ℕ} (K : EuclideanComplex n) (S : Set (Simplex n))
    (hS : S ⊆ K.simplices) (hface : ∀ {σ τ : Simplex n}, σ ∈ S → τ.IsFace σ → τ ∈ S) :
    EuclideanComplex n where
  simplices := S
  locallyFinite := K.locallyFinite.comp_injective (g := Set.inclusion hS)
    (Set.inclusion_injective hS)
  face_closed := hface
  inter_face := by
    intro σ₁ σ₂ h₁ h₂ hne
    obtain ⟨τ, _, hτ₁, hτ₂, hτc⟩ := K.inter_face (hS h₁) (hS h₂) hne
    exact ⟨τ, hface h₁ hτ₁, hτ₁, hτ₂, hτc⟩

private lemma carrier_subset_polyhedron {n : ℕ} (K : EuclideanComplex n) {σ : Simplex n}
    (hσ : σ ∈ K.simplices) : σ.carrier ⊆ K.polyhedron := fun _ hx =>
  Set.mem_biUnion hσ hx

private lemma polyhedron_isCompact {n : ℕ} (K : EuclideanComplex n) (hK : K.IsFinite) :
    IsCompact K.polyhedron :=
  hK.isCompact_biUnion fun σ _ => by
    unfold Simplex.carrier; exact σ.vertices.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

private lemma face_carrier_subset {n : ℕ} {σ τ : Simplex n} (h : τ.IsFace σ) :
    τ.carrier ⊆ σ.carrier :=
  convexHull_mono (by exact_mod_cast h)

/-- A simplex has finitely many faces. -/
private lemma faces_finite {n : ℕ} (σ : Simplex n) : {τ : Simplex n | τ.IsFace σ}.Finite := by
  classical
  have hinj : Function.Injective (fun τ : Simplex n => τ.vertices) :=
    fun _ _ h => simplex_eq_of_vertices h
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (σ.vertices.powerset.finite_toSet).subset ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hτ)

/-- Simplices meeting a compact set, together with their faces, are finitely many. -/
private lemma faces_meeting_compact_finite {n : ℕ} (K : EuclideanComplex n)
    {C : Set (Ambient n)} (hC : IsCompact C) :
    {τ : Simplex n | ∃ σ ∈ K.simplices, (σ.carrier ∩ C).Nonempty ∧ τ.IsFace σ}.Finite := by
  have hfin := K.locallyFinite.finite_nonempty_inter_compact hC
  have h2 : {σ : Simplex n | σ ∈ K.simplices ∧ (σ.carrier ∩ C).Nonempty}.Finite := by
    have := hfin.image Subtype.val
    refine this.subset ?_
    rintro σ ⟨hσ, hne⟩
    exact ⟨⟨σ, hσ⟩, hne, rfl⟩
  refine (h2.biUnion fun σ _ => faces_finite σ).subset ?_
  rintro τ ⟨σ, hσ, hne, hf⟩
  exact Set.mem_biUnion ⟨hσ, hne⟩ hf

/-! ### The standard triangle as a complex -/

private lemma e1_apply0 : e1 0 = 1 := by simp [e1]
private lemma e1_apply1 : e1 1 = 0 := by simp [e1]
private lemma e2_apply0 : e2 0 = 0 := by simp [e2]
private lemma e2_apply1 : e2 1 = 1 := by simp [e2]

private lemma V3_affineIndep : AffineIndependent ℝ (fun x : V3 => (x : Ambient 2)) := by
  have h3 : AffineIndependent ℝ ![(0 : Ambient 2), e1, e2] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    have hli : LinearIndependent ℝ ![e1, e2] := by
      rw [LinearIndependent.pair_iff]
      intro s t hst
      have h0 := congrArg (fun v : Ambient 2 => v 0) hst
      have h1 := congrArg (fun v : Ambient 2 => v 1) hst
      simp [e1_apply0, e1_apply1, e2_apply0, e2_apply1] at h0 h1
      exact ⟨h0, h1⟩
    let g : {x : Fin 3 // x ≠ 0} → Fin 2 := fun x => ⟨x.1.1 - 1, by omega⟩
    have hg : Function.Bijective g := by
      constructor
      · rintro ⟨⟨a, ha⟩, ha0⟩ ⟨⟨b, hb⟩, hb0⟩ h
        simp only [g, Fin.mk.injEq] at h
        have : a ≠ 0 := fun h' => ha0 (Fin.ext h')
        have : b ≠ 0 := fun h' => hb0 (Fin.ext h')
        apply Subtype.ext; apply Fin.ext; simp only; omega
      · rintro ⟨k, hk⟩
        refine ⟨⟨⟨k + 1, by omega⟩, fun h => by simp [Fin.ext_iff] at h⟩, ?_⟩
        simp [g]
    have hfun : (fun i : {x : Fin 3 // x ≠ 0} =>
        (![(0 : Ambient 2), e1, e2] i -ᵥ ![(0 : Ambient 2), e1, e2] 0)) = ![e1, e2] ∘ g := by
      funext ⟨⟨k, hk⟩, hk0⟩
      have : k ≠ 0 := fun h' => hk0 (Fin.ext h')
      interval_cases k
      · exact absurd rfl this
      · simp [g]
      · simp [g]
    rw [hfun]
    exact hli.comp g hg.injective
  have hr := h3.range
  have hset : Set.range ![(0 : Ambient 2), e1, e2] = (V3 : Set (Ambient 2)) := by
    rw [V3_coe]; ext x; simp; tauto
  rw [hset] at hr
  exact hr

private noncomputable def ΔK : EuclideanComplex 2 where
  simplices := {σ | σ.vertices ⊆ V3}
  locallyFinite := by
    have : Finite {σ : Simplex 2 | σ.vertices ⊆ V3} := by
      have hinj : Function.Injective (fun τ : Simplex 2 => τ.vertices) :=
        fun _ _ h => simplex_eq_of_vertices h
      refine Set.Finite.of_finite_image (f := fun τ : Simplex 2 => τ.vertices) ?_ hinj.injOn
      refine (V3.powerset.finite_toSet).subset ?_
      rintro _ ⟨τ, hτ, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hτ)
    exact locallyFinite_of_finite _
  face_closed := fun hσ hf => hf.trans hσ
  inter_face := by
    classical
    intro σ₁ σ₂ h₁ h₂ hne
    have hhull := V3_affineIndep.convexHull_inter (s := V3) (t₁ := σ₁.vertices)
      (t₂ := σ₂.vertices) h₁ h₂
    have hne' : (σ₁.vertices ∩ σ₂.vertices).Nonempty := by
      by_contra hcon
      rw [Finset.not_nonempty_iff_eq_empty] at hcon
      unfold Simplex.carrier at hne
      rw [← hhull, convexHull_nonempty_iff] at hne
      obtain ⟨x, hx1, hx2⟩ := hne
      have hx := Finset.mem_inter.mpr ⟨hx1, hx2⟩
      rw [hcon] at hx
      simp at hx
    have hai : AffineIndependent ℝ
        (fun v : ((σ₁.vertices ∩ σ₂.vertices : Finset (Ambient 2))) => (v : Ambient 2)) := by
      have := AffineIndependent.mono (t := (V3 : Set (Ambient 2))) V3_affineIndep
        (s := ((σ₁.vertices ∩ σ₂.vertices : Finset _) : Set (Ambient 2)))
        (fun x hx => h₁ (Finset.mem_inter.mp hx).1)
      exact this
    refine ⟨⟨σ₁.vertices ∩ σ₂.vertices, hne', hai⟩, ?_, Finset.inter_subset_left,
      Finset.inter_subset_right, ?_⟩
    · exact fun v hv => h₁ (Finset.mem_inter.mp hv).1
    · unfold Simplex.carrier
      simpa using hhull

private lemma ΔK_finite : ΔK.IsFinite := by
  have hinj : Function.Injective (fun τ : Simplex 2 => τ.vertices) :=
    fun _ _ h => simplex_eq_of_vertices h
  refine Set.Finite.of_finite_image (f := fun τ : Simplex 2 => τ.vertices) ?_ hinj.injOn
  refine (V3.powerset.finite_toSet).subset ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr hτ)

private lemma ΔK_poly : ΔK.polyhedron = Δs := by
  rw [Δs_eq]
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨σ, hσ, hx⟩ := Set.mem_iUnion₂.mp hx
    exact convexHull_mono (by exact_mod_cast hσ) hx
  · intro x hx
    have hne : V3.Nonempty := ⟨0, by simp [V3]⟩
    let σ : Simplex 2 := ⟨V3, hne, V3_affineIndep⟩
    exact Set.mem_biUnion (x := σ) (subset_refl V3) hx

/-! ### Interior of the standard triangle -/

private def Tset : Set (Ambient 2) := {x | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}

private lemma interior_halfspace_ge (p : Ambient 2 →L[ℝ] ℝ) (hp : p ≠ 0) (c : ℝ) :
    interior (p ⁻¹' Set.Ici c) = p ⁻¹' Set.Ioi c := by
  rw [← (ContinuousLinearMap.isOpenMap_of_ne_zero p hp).preimage_interior_eq_interior_preimage
    p.continuous, interior_Ici]

private lemma interior_halfspace_le (p : Ambient 2 →L[ℝ] ℝ) (hp : p ≠ 0) (c : ℝ) :
    interior (p ⁻¹' Set.Iic c) = p ⁻¹' Set.Iio c := by
  rw [← (ContinuousLinearMap.isOpenMap_of_ne_zero p hp).preimage_interior_eq_interior_preimage
    p.continuous, interior_Iic]

private lemma interior_Δs : interior Δs = Tset := by
  let p0 : Ambient 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Ambient 2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp0 : p0 ≠ 0 := by
    intro h; have := congrArg (fun q : Ambient 2 →L[ℝ] ℝ => q e1) h
    simp [p0, e1_apply0] at this
  have hp1 : p1 ≠ 0 := by
    intro h; have := congrArg (fun q : Ambient 2 →L[ℝ] ℝ => q e2) h
    simp [p1, e2_apply1] at this
  have hps : p0 + p1 ≠ 0 := by
    intro h; have := congrArg (fun q : Ambient 2 →L[ℝ] ℝ => q e1) h
    simp [p0, p1, e1_apply0, e1_apply1] at this
  have hΔ : Δs = p0 ⁻¹' Set.Ici 0 ∩ p1 ⁻¹' Set.Ici 0 ∩ (p0 + p1) ⁻¹' Set.Iic 1 := by
    ext x; rw [mem_Δs]; simp [p0, p1, and_assoc]
  rw [hΔ, interior_inter, interior_inter, interior_halfspace_ge p0 hp0,
    interior_halfspace_ge p1 hp1, interior_halfspace_le _ hps]
  ext x; simp [Tset, p0, p1, and_assoc]

private lemma Δs_isCompact : IsCompact Δs := by
  rw [Δs_eq]; exact V3.finite_toSet.isCompact_convexHull (𝕜 := ℝ)

private lemma Tset_subset : Tset ⊆ Δs := interior_Δs ▸ interior_subset

private lemma Tset_isOpen : IsOpen Tset := interior_Δs ▸ isOpen_interior

private lemma Tset_nonempty : Tset.Nonempty := by
  refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1/3, 1/3], ?_⟩
  simp [Tset]; norm_num

private lemma Tset_convex : Convex ℝ Tset := by
  rw [← interior_Δs]; exact (convex_convexHull ℝ _).interior

private lemma Δs_split : Δs = Tset ∪ frontier Δs := by
  rw [← interior_Δs, ← closure_eq_interior_union_frontier, Δs_isCompact.isClosed.closure_eq]

private lemma Tset_disj_frontier : Disjoint Tset (frontier Δs) := by
  rw [Set.disjoint_left]; intro x hx hf
  exact hf.2 (interior_Δs ▸ hx)

/-! ### Identification of complementary domains -/

/-- An open bounded nonempty set which is clopen in the complement of a Jordan curve is its
bounded complementary domain. -/
private lemma eq_inside_of_clopen {C I O S : Set (Ambient 2)}
    (hIo : IsOpen I) (hOo : IsOpen O) (hIc : IsPreconnected I) (hOc : IsPreconnected O)
    (hOb : ¬ Bornology.IsBounded O) (hdisj : Disjoint I O) (hcov : I ∪ O = Cᶜ)
    (hS : S ⊆ Cᶜ) (hSo : IsOpen S) (hScl : closure S ⊆ S ∪ C) (hSne : S.Nonempty)
    (hSb : Bornology.IsBounded S) : S = I := by
  have key : ∀ T : Set (Ambient 2), IsPreconnected T → T ⊆ Cᶜ → (T ∩ S).Nonempty → T ⊆ S := by
    intro T hT hTC hTS
    refine hT.subset_left_of_subset_union hSo isClosed_closure.isOpen_compl
      (Disjoint.mono_left subset_closure disjoint_compl_right) ?_ hTS
    intro x hx
    by_cases hxc : x ∈ closure S
    · rcases hScl hxc with h | h
      · exact Or.inl h
      · exact absurd h (hTC hx)
    · exact Or.inr hxc
  have hOS : ¬ (O ∩ S).Nonempty := by
    intro hne
    exact hOb (hSb.subset (key O hOc (hcov ▸ Set.subset_union_right) hne))
  have hSI : S ⊆ I := by
    intro x hx
    have := hS hx
    rw [← hcov] at this
    rcases this with h | h
    · exact h
    · exact absurd ⟨x, h, hx⟩ hOS
  obtain ⟨x, hx⟩ := hSne
  exact hSI.antisymm (key I hIc (hcov ▸ Set.subset_union_left) ⟨x, hSI hx, hx⟩)

theorem solution (P : EuclideanComplex 2)
    (hfin : P.IsFinite) (hdim : ∀ σ ∈ P.simplices, σ.dim ≤ 1)
    (hS1 : Nonempty (P.polyhedron ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (inside : Set (EuclideanSpace ℝ (Fin 2)))
    (hinside_open : IsOpen inside) (hinside_conn : IsConnected inside)
    (hinside_bdd : Bornology.IsBounded inside)
    (hinside_fr : frontier inside = P.polyhedron)
    (hinside_sub : inside ⊆ P.polyhedronᶜ) :
    ∃ (K_in K_Δ : EuclideanComplex 2),
      K_in.polyhedron = closure inside ∧
      K_Δ.polyhedron = convexHull ℝ
        ({(0 : EuclideanSpace ℝ (Fin 2)),
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∃ f : K_in.polyhedron ≃ₜ K_Δ.polyhedron,
        IsPLHomeomorph K_in K_Δ f ∧
        Subtype.val '' (f '' (Subtype.val ⁻¹' P.polyhedron)) =
          frontier (convexHull ℝ
            ({(0 : EuclideanSpace ℝ (Fin 2)),
              (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0],
              (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  obtain ⟨K₁, K₂, hK₁, hK₂, f, hfPL, hfimg⟩ := polygonal_schoenflies_2d P hfin hdim hS1
  change Subtype.val '' (f '' (Subtype.val ⁻¹' P.polyhedron)) = frontier Δs at hfimg
  -- the global PL homeomorphism of the plane
  let G : Ambient 2 ≃ₜ Ambient 2 :=
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hK₁.symm)).trans
      (f.trans ((Homeomorph.setCongr hK₂).trans (Homeomorph.Set.univ _)))
  have hG : ∀ x (hx : x ∈ K₁.polyhedron), G x = (f ⟨x, hx⟩).1 := fun x hx => rfl
  have hmem₁ : ∀ x, x ∈ K₁.polyhedron := fun x => hK₁ ▸ Set.mem_univ x
  have hGP : G '' P.polyhedron = frontier Δs := by
    rw [← hfimg]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f ⟨x, hmem₁ x⟩, ⟨⟨x, hmem₁ x⟩, hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w.1, hw, rfl⟩
  have hPpre : P.polyhedron = G ⁻¹' frontier Δs := by
    rw [← hGP, G.preimage_image]
  -- the regions
  let W : Set (Ambient 2) := G ⁻¹' Tset
  let Ω : Set (Ambient 2) := G ⁻¹' Δs
  have hΩcpt : IsCompact Ω := by
    rw [show Ω = G.symm '' Δs from (congrFun G.image_symm Δs).symm]
    exact Δs_isCompact.image G.symm.continuous
  have hWΩ : W ⊆ Ω := Set.preimage_mono Tset_subset
  have hPΩ : P.polyhedron ⊆ Ω := by
    rw [hPpre]; exact Set.preimage_mono (fun y hy => Δs_split ▸ Or.inr hy)
  -- the Jordan curve theorem for `|P|`
  obtain ⟨e⟩ := hS1
  let γ : Metric.sphere (0 : Ambient 2) 1 → Ambient 2 := fun s => (e.symm s).1
  have hγc : Continuous γ := continuous_subtype_val.comp e.symm.continuous
  have hγi : Function.Injective γ := Subtype.val_injective.comp e.symm.injective
  have hγr : Set.range γ = P.polyhedron := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩; exact (e.symm s).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp [γ]⟩
  obtain ⟨I, O, hIo, hOo, hIc, hOc, hIb, hOb, hdisj, hcov, -, -⟩ :=
    JordanCurve.jordan_curve_theorem γ hγc hγi
  rw [hγr] at hcov
  have hinI : inside = I := by
    refine eq_inside_of_clopen hIo hOo hIc.isPreconnected hOc.isPreconnected hOb hdisj hcov
      hinside_sub hinside_open ?_ hinside_conn.nonempty hinside_bdd
    rw [closure_eq_interior_union_frontier, hinside_open.interior_eq, hinside_fr]
  have hWI : W = I := by
    refine eq_inside_of_clopen hIo hOo hIc.isPreconnected hOc.isPreconnected hOb hdisj hcov
      ?_ (Tset_isOpen.preimage G.continuous) ?_ ?_ ((hΩcpt.isBounded).subset hWΩ)
    · intro x hx hxP
      rw [hPpre] at hxP
      exact Set.disjoint_left.mp Tset_disj_frontier hx hxP
    · rw [← G.preimage_closure, hPpre, ← Set.preimage_union, ← Δs_split]
      exact Set.preimage_mono (closure_minimal Tset_subset Δs_isCompact.isClosed)
    · obtain ⟨c, hc⟩ := Tset_nonempty
      exact ⟨G.symm c, by simpa [W] using hc⟩
  have hinW : inside = W := hinI.trans hWI.symm
  have hcl : closure inside = Ω := by
    rw [closure_eq_interior_union_frontier, hinside_open.interior_eq, hinside_fr, hinW, hPpre,
      ← Set.preimage_union, ← Δs_split]
  -- affine pieces of `G`
  obtain ⟨-, K₁', K₂', h₁, h₂, hsimp⟩ := hfPL
  have hA : ∀ σ : Simplex 2, ∃ A : Ambient 2 →ᵃ[ℝ] Ambient 2,
      σ ∈ K₁'.simplices → ∀ x ∈ σ.carrier, G x = A x := by
    intro σ
    by_cases hσ : σ ∈ K₁'.simplices
    · obtain ⟨τ, -, A, -, hAσ⟩ := hsimp σ hσ
      refine ⟨A, fun _ x hx => ?_⟩
      have hxp : x ∈ K₁'.polyhedron := carrier_subset_polyhedron K₁' hσ hx
      rw [hG x (h₁.1.subset hxp)]
      exact hAσ ⟨x, hxp⟩ hx
    · exact ⟨0, fun h => absurd h hσ⟩
  choose A hA using hA
  -- the finite subcomplex of `K₁'` around `Ω`
  let S : Set (Simplex 2) :=
    {τ | ∃ σ ∈ K₁'.simplices, (σ.carrier ∩ Ω).Nonempty ∧ τ.IsFace σ}
  have hSsub : S ⊆ K₁'.simplices := fun τ ⟨σ, hσ, _, hf⟩ => K₁'.face_closed hσ hf
  let K : EuclideanComplex 2 := subComplex K₁' S hSsub
    (fun ⟨σ, hσ, hn, hf⟩ hf' => ⟨σ, hσ, hn, Finset.Subset.trans hf' hf⟩)
  have hKfin : K.IsFinite := faces_meeting_compact_finite K₁' hΩcpt
  have hΩK : Ω ⊆ K.polyhedron := by
    intro x hx
    have hx' : x ∈ K₁'.polyhedron := by rw [h₁.1, hK₁]; trivial
    obtain ⟨σ, hσ, hxσ⟩ := Set.mem_iUnion₂.mp hx'
    exact Set.mem_biUnion (x := σ) ⟨σ, hσ, ⟨x, hxσ, hx⟩, subset_refl _⟩ hxσ
  -- the three functionals cutting out the triangle
  let p0 : Functional 2 :=
    (EuclideanSpace.proj (0 : Fin 2) : Ambient 2 →L[ℝ] ℝ).toLinearMap.toAffineMap
  let p1 : Functional 2 :=
    (EuclideanSpace.proj (1 : Fin 2) : Ambient 2 →L[ℝ] ℝ).toLinearMap.toAffineMap
  let p2 : Functional 2 := AffineMap.const ℝ (Ambient 2) (1 : ℝ) - p0 - p1
  have hp0 : ∀ y, p0 y = y 0 := fun y => rfl
  have hp1 : ∀ y, p1 y = y 1 := fun y => rfl
  have hp2 : ∀ y, p2 y = 1 - y 0 - y 1 := fun y => by
    simp [p2, hp0, hp1]
  let Ψ : Finset (Functional 2) :=
    hKfin.toFinset.biUnion (fun σ => {p0.comp (A σ), p1.comp (A σ), p2.comp (A σ)})
  obtain ⟨M, hMfin, hMsub, hMsign⟩ := exists_subdivision_signConst K hKfin Ψ
  have hkey : ∀ ρ ∈ M.simplices, ∀ x ∈ ρ.carrier, x ∈ W → ρ.carrier ⊆ Ω := by
    intro ρ hρ x hxρ hxW
    obtain ⟨σ, hσK, hρσ⟩ := hMsub.2 ρ hρ
    have hGA : ∀ z ∈ ρ.carrier, G z = A σ z := fun z hz => hA σ (hSsub hσK) z (hρσ hz)
    have step : ∀ q : Functional 2, q.comp (A σ) ∈ Ψ → 0 < q (G x) →
        ∀ y ∈ ρ.carrier, 0 ≤ q (G y) := by
      intro q hq hqx y hy
      rcases hMsign ρ hρ _ hq with h | h
      · have := h y hy
        rwa [AffineMap.comp_apply, ← hGA y hy] at this
      · have := h x hxρ
        rw [AffineMap.comp_apply, ← hGA x hxρ] at this
        linarith
    have hσΨ : ∀ q ∈ ({p0.comp (A σ), p1.comp (A σ), p2.comp (A σ)} : Finset (Functional 2)),
        q ∈ Ψ := fun q hq =>
      Finset.mem_biUnion.mpr ⟨σ, hKfin.mem_toFinset.mpr hσK, hq⟩
    have hT : G x ∈ Tset := hxW
    obtain ⟨t0, t1, t2⟩ := hT
    intro y hy
    have a0 := step p0 (hσΨ _ (by simp)) (by rw [hp0]; exact t0) y hy
    have a1 := step p1 (hσΨ _ (by simp)) (by rw [hp1]; exact t1) y hy
    have a2 := step p2 (hσΨ _ (by simp)) (by rw [hp2]; linarith) y hy
    rw [hp0] at a0; rw [hp1] at a1; rw [hp2] at a2
    show G y ∈ Δs
    rw [mem_Δs]
    exact ⟨a0, a1, by linarith⟩
  -- the subcomplex triangulating `closure inside`
  let Sin : Set (Simplex 2) := {ρ | ρ ∈ M.simplices ∧ ρ.carrier ⊆ Ω}
  let K_in : EuclideanComplex 2 := subComplex M Sin (fun ρ h => h.1)
    (fun ⟨hρ, hsub⟩ hf => ⟨M.face_closed hρ hf, (face_carrier_subset hf).trans hsub⟩)
  have hKin_fin : K_in.IsFinite := hMfin.subset (fun ρ h => h.1)
  have hKin_poly : K_in.polyhedron = Ω := by
    apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset fun ρ h => h.2
    · rw [← hcl]
      refine closure_minimal ?_ (polyhedron_isCompact K_in hKin_fin).isClosed
      intro x hx
      rw [hinW] at hx
      have hxM : x ∈ M.polyhedron := by rw [hMsub.1]; exact hΩK (hWΩ hx)
      obtain ⟨ρ, hρ, hxρ⟩ := Set.mem_iUnion₂.mp hxM
      exact Set.mem_biUnion (x := ρ) ⟨hρ, hkey ρ hρ x hxρ hx⟩ hxρ
  -- the restricted homeomorphism
  have himg : G '' Ω = ΔK.polyhedron := by rw [G.image_preimage, ΔK_poly]
  let F : K_in.polyhedron ≃ₜ ΔK.polyhedron :=
    (Homeomorph.setCongr hKin_poly).trans ((G.image Ω).trans (Homeomorph.setCongr himg))
  have hF : ∀ x, (F x).1 = G x.1 := fun x => rfl
  refine ⟨K_in, ΔK, hKin_poly.trans hcl.symm, ΔK_poly, F, ?_, ?_⟩
  · refine isPLMap_of_affine_on_subdivision_finite K_in ΔK hKin_fin ΔK_finite F F.continuous
      K_in ⟨rfl, fun σ hσ => ⟨σ, hσ, subset_refl _⟩⟩ ?_
    intro ρ hρ
    obtain ⟨σ, hσK, hρσ⟩ := hMsub.2 ρ hρ.1
    exact ⟨A σ, fun x hx => by rw [hF]; exact hA σ (hSsub hσK) x.1 (hρσ hx)⟩
  · change Subtype.val '' (F '' (Subtype.val ⁻¹' P.polyhedron)) = frontier Δs
    rw [← hGP]
    ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.1, hx, (hF x).symm⟩
    · rintro ⟨x, hxP, rfl⟩
      have hx : x ∈ K_in.polyhedron := hKin_poly ▸ hPΩ hxP
      exact ⟨F ⟨x, hx⟩, ⟨⟨x, hx⟩, hxP, rfl⟩, rfl⟩
