-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P18.young_projector_partial_trace
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T05:24:37.719473+00:00
-- url     : https://prove2.me/submissions/c613aa3c-6f14-4ce4-9b3d-3655a4dacd6e

import Definitions.hex_ce.hex_dd.Def_QAlgorithms_Papers_Independent_Extend50_P18
import Theorems.hex_44.hex_89.Thm_MFInterchange_lemma_B_3
import Theorems.hex_60.hex_57.Thm_MFInterchange_schur_dimension_one_box_bounds
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections

noncomputable section

open scoped BigOperators Matrix ComplexOrder

namespace P18Aux

open QAlgorithms.Papers.Independent.Extend50.P18 QAlgorithms.Schur

attribute [local instance] Classical.propDecidable

/-! ### Transfer between the two formalizations -/

theorem Pi_eq {d n : ℕ} (Y : Partition d n) : MFInterchange.Pi Y = isotypicProjector Y := rfl

theorem dimV_eq {d n : ℕ} (Y : Partition d n) :
    MFInterchange.dimV Y = mpbtSchurMultiplicity Y := rfl

/-- The trace of the isotypic projector is a positive real. -/
theorem trace_pos {d n : ℕ} (Y : Partition d n) : 0 < (isotypicProjector Y).trace := by
  obtain ⟨hne, hh, hid, -⟩ := KWSpectrum.Estimator.eq_2_4_projections Y
  have heq : ((isotypicProjector Y)ᴴ * isotypicProjector Y).trace = (isotypicProjector Y).trace := by
    rw [hh, hid]
  have hnn : 0 ≤ ((isotypicProjector Y)ᴴ * isotypicProjector Y).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self (isotypicProjector Y)).trace_nonneg
  have hne0 : ((isotypicProjector Y)ᴴ * isotypicProjector Y).trace ≠ 0 := fun h =>
    hne (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  exact heq ▸ lt_of_le_of_ne hnn (Ne.symm hne0)

/-- Physical Schur multiplicities never vanish. -/
theorem mult_ne_zero {d n : ℕ} (Y : Partition d n) : (mpbtSchurMultiplicity Y : ℂ) ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, htr⟩ := KWSpectrum.Estimator.eq_2_4_projections Y
  have h1 := htr 1
  have hp : tensorPermutation d n 1 = 1 := by ext y x; rfl
  rw [hp, Matrix.one_mul] at h1
  intro h0
  have := trace_pos Y
  rw [h1] at this
  change 0 < (mpbtSchurMultiplicity Y : ℂ) * _ at this
  rw [h0, zero_mul] at this
  exact lt_irrefl _ this

/-! ### Local dimension one -/

theorem mem_one_iff {n : ℕ} (Y : Partition 1 n) (i j : ℕ) :
    (i, j) ∈ Y.val ↔ i = 0 ∧ j < n := by
  have hrow : ∀ i j, (i, j) ∈ Y.val → i = 0 := by
    intro i j h
    have h0 : (i, 0) ∈ Y.val := Y.val.up_left_mem le_rfl (Nat.zero_le _) h
    have := (YoungDiagram.mem_iff_lt_colLen.mp h0).trans_le Y.property.2
    omega
  have hcells : Y.val.cells = (Finset.range (Y.val.rowLen 0)).map
      ⟨fun j => (0, j), fun a b h => (Prod.mk.inj h).2⟩ := by
    ext ⟨i, j⟩
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro h
      have hi := hrow i j h
      subst hi
      exact ⟨j, YoungDiagram.mem_iff_lt_rowLen.mp h, rfl⟩
    · rintro ⟨j', hj', he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact YoungDiagram.mem_iff_lt_rowLen.mpr hj'
  have hcard : Y.val.rowLen 0 = n := by
    have h := Y.property.1
    change Y.val.cells.card = n at h
    rw [hcells, Finset.card_map, Finset.card_range] at h
    exact h
  constructor
  · intro h
    have hi := hrow i j h
    subst hi
    exact ⟨rfl, hcard ▸ YoungDiagram.mem_iff_lt_rowLen.mp h⟩
  · rintro ⟨rfl, hj⟩
    exact YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)

theorem one_le {m n : ℕ} (h : m ≤ n) (A : Partition 1 m) (B : Partition 1 n) : A.val ≤ B.val := by
  intro c hc
  obtain ⟨i, j⟩ := c
  change (i, j) ∈ A.val at hc
  show (i, j) ∈ B.val
  rw [mem_one_iff] at hc ⊢
  omega

instance one_subsingleton (n : ℕ) : Subsingleton (Partition 1 n) :=
  ⟨fun A B => Subtype.ext (le_antisymm (one_le le_rfl A B) (one_le le_rfl B A))⟩

theorem iso_one {n : ℕ} (Y : Partition 1 n) : isotypicProjector Y = 1 := by
  obtain ⟨-, -, -, -, hs, -⟩ := KWSpectrum.Estimator.eq_2_4_projections Y
  rw [← hs, Fintype.sum_subsingleton _ Y]

theorem one_nonempty (m : ℕ) : Nonempty (Partition 1 m) := by
  let D : YoungDiagram :=
    { cells := (Finset.range m).map ⟨Prod.mk 0, Prod.mk_right_injective 0⟩
      isLowerSet := by
        intro a b hba ha
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_range] at ha ⊢
        obtain ⟨j, hj, rfl⟩ := ha
        have h1 : b.1 ≤ 0 := hba.1
        have h2 : b.2 ≤ j := hba.2
        refine ⟨b.2, by omega, ?_⟩
        change (0, b.2) = b
        ext
        · simp; omega
        · rfl }
  refine ⟨⟨D, ?_, ?_⟩⟩
  · change D.cells.card = m
    simp [D]
  · by_contra hc
    push Not at hc
    have h10 : (1, 0) ∈ D := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    change (1, 0) ∈ D.cells at h10
    simp only [D, Finset.mem_map, Finset.mem_range] at h10
    obtain ⟨a, -, h⟩ := h10
    change (0, a) = (1, 0) at h
    exact absurd (Prod.mk.inj h).1 (by decide)

/-! ### One-site step for every `d ≥ 1` -/

theorem step {d m : ℕ} (hd : 0 < d) (hm : 1 ≤ m) (mu : Partition d (m + 1)) :
    MFInterchange.ptrace (Fin.last m) (isotypicProjector mu) =
      ∑ ν : Partition d m, (if ν.val ≤ mu.val then
        (mpbtSchurMultiplicity mu : ℂ) / (mpbtSchurMultiplicity ν : ℂ) else 0) •
          isotypicProjector ν := by
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · obtain rfl : d = 1 := by omega
    obtain ⟨ν⟩ := one_nonempty m
    have hle : ν.val ≤ mu.val := one_le (by omega) ν mu
    obtain ⟨hb1, hb2⟩ := MFInterchange.schur_dimension_one_box_bounds (n := m + 1) (by omega) ν mu hle
    have hdim : mpbtSchurMultiplicity mu = mpbtSchurMultiplicity ν := by
      rw [← dimV_eq, ← dimV_eq]; omega
    rw [Fintype.sum_subsingleton _ ν, if_pos hle, hdim, div_self (mult_ne_zero ν), one_smul,
      iso_one, iso_one]
    ext x y
    obtain rfl : x = y := Subsingleton.elim _ _
    simp [MFInterchange.ptrace]
  · have h := MFInterchange.lemma_B_3 d m h2 hm (Fin.last m) mu
    rw [Pi_eq] at h
    rw [h, MFInterchange.minusSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases hν : ν.val ≤ mu.val
    · simp [hν, MFInterchange.IsRemoval, Pi_eq, dimV_eq]
    · simp [hν, MFInterchange.IsRemoval]

/-! ### Tracing the final registers one at a time -/

theorem addCases_snoc {d r k : ℕ} (a : Fin r → Fin d) (c : Fin k → Fin d) (e : Fin d) :
    (Fin.addCases a (Fin.snoc c e : Fin (k + 1) → Fin d) : Fin (r + (k + 1)) → Fin d) =
      (Fin.snoc (Fin.addCases a c : Fin (r + k) → Fin d) e : Fin (r + k + 1) → Fin d) := by
  funext i
  change Fin (r + k + 1) at i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]
    have hl : (Fin.last (r + k) : Fin (r + (k + 1))) = Fin.natAdd r (Fin.last k) := Fin.ext rfl
    rw [hl, Fin.addCases_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hl : (Fin.castSucc (Fin.castAdd k j) : Fin (r + (k + 1))) = Fin.castAdd (k + 1) j :=
        Fin.ext rfl
      rw [hl, Fin.addCases_left, Fin.addCases_left]
    · have hl : (Fin.castSucc (Fin.natAdd r j) : Fin (r + (k + 1))) = Fin.natAdd r (Fin.castSucc j) :=
        Fin.ext rfl
      rw [hl, Fin.addCases_right, Fin.addCases_right, Fin.snoc_castSucc]

theorem traceFinal_succ {d r k : ℕ} (X : Matrix (Fin (r + (k + 1)) → Fin d) (Fin (r + (k + 1)) → Fin d) ℂ) :
    traceFinalQudits (k := k + 1) X =
      traceFinalQudits (k := k) (MFInterchange.ptrace (Fin.last (r + k)) X) := by
  ext a b
  simp only [traceFinalQudits, QAlgorithms.traceRight, MFInterchange.ptrace, Matrix.of_apply]
  rw [← (Fin.snocEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.insertNth_last']
  rw [addCases_snoc, addCases_snoc]

theorem traceFinal_zero {d r : ℕ} (X : Matrix (Fin (r + 0) → Fin d) (Fin (r + 0) → Fin d) ℂ) :
    traceFinalQudits (k := 0) X = X := by
  ext a b
  simp only [traceFinalQudits, QAlgorithms.traceRight, Matrix.of_apply]
  rw [Fintype.sum_unique]
  congr 1 <;> (funext i; exact Fin.addCases_left (m := r) (n := 0) i)

/-! ### Saturated path counts -/

/-- Paths of length `k + 1` whose penultimate diagram is `ν`. -/
def fiberEquiv {d r k : ℕ} (β : Partition d r) (μ : Partition d (r + (k + 1)))
    (ν : Partition d (r + k)) :
    {p : YoungPaths β μ // p.1 (Fin.last k).castSucc = ν} ≃ {q : YoungPaths β ν // ν.val ≤ μ.val} where
  toFun p := ⟨⟨fun j => p.1.1 j.castSucc, p.1.2.1, congrArg Subtype.val p.2,
      fun j => p.1.2.2.2 j.castSucc⟩, by
        have h := p.1.2.2.2 (Fin.last k)
        rw [p.2] at h
        exact h.trans_eq p.1.2.2.1⟩
  invFun q := ⟨⟨fun j => Fin.lastCases (motive := fun j : Fin (k + 2) => Partition d (r + j.val))
      μ (fun j => q.1.1 j) j, by
        have h0 : (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) := rfl
        dsimp only
        rw [h0, Fin.lastCases_castSucc]
        exact q.1.2.1, by dsimp only; rw [Fin.lastCases_last], by
        intro j
        dsimp only
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last]
          exact (congrArg (· ≤ μ.val) q.1.2.2.1).mpr q.2
        · rw [Fin.lastCases_castSucc, Fin.succ_castSucc, Fin.lastCases_castSucc]
          exact q.1.2.2.2 j⟩, by
        change Fin.lastCases (motive := fun j : Fin (k + 2) => Partition d (r + j.val))
          μ (fun j => q.1.1 j) (Fin.last k).castSucc = ν
        rw [Fin.lastCases_castSucc]
        exact Subtype.ext q.1.2.2.1⟩
  left_inv p := by
    apply Subtype.ext; apply Subtype.ext
    funext j
    dsimp only
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.lastCases_last]
      exact Subtype.ext p.1.2.2.1.symm
    · rw [Fin.lastCases_castSucc]
  right_inv q := by
    apply Subtype.ext; apply Subtype.ext
    funext j
    change Fin.lastCases (motive := fun j : Fin (k + 2) => Partition d (r + j.val))
      μ (fun j => q.1.1 j) j.castSucc = q.1.1 j
    rw [Fin.lastCases_castSucc]

theorem pathCount_succ {d r k : ℕ} (β : Partition d r) (μ : Partition d (r + (k + 1))) :
    pathCount β μ = ∑ ν : Partition d (r + k), if ν.val ≤ μ.val then pathCount β ν else 0 := by
  unfold pathCount
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (fun p : YoungPaths β μ => p.1 (Fin.last k).castSucc)),
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Nat.card_congr (fiberEquiv β μ ν)]
  split_ifs with h
  · exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => h)
  · haveI : IsEmpty {q : YoungPaths β ν // ν.val ≤ μ.val} := ⟨fun q => h q.2⟩
    exact Nat.card_of_isEmpty

theorem pathCount_zero {d r : ℕ} (β : Partition d r) (μ : Partition d (r + 0)) :
    pathCount β μ = if β = μ then 1 else 0 := by
  unfold pathCount
  split_ifs with h
  · haveI : Unique (YoungPaths β μ) :=
      { default := ⟨fun j => ⟨β.val, by
            have : j.val = 0 := by have := j.isLt; omega
            rw [this]; exact β.property⟩, rfl, congrArg Subtype.val h, fun j => j.elim0⟩
        uniq := fun p => by
          apply Subtype.ext; funext j
          obtain rfl : j = 0 := Fin.ext (by have := j.isLt; omega)
          exact Subtype.ext p.2.1 }
    exact Nat.card_unique
  · haveI : IsEmpty (YoungPaths β μ) := ⟨fun p => h (Subtype.ext (p.2.1.symm.trans p.2.2.1))⟩
    exact Nat.card_of_isEmpty

/-! ### Main induction -/

theorem traceFinal_sum_smul {d r k : ℕ} {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (A : ι → Matrix (Fin (r + k) → Fin d) (Fin (r + k) → Fin d) ℂ) :
    traceFinalQudits (k := k) (∑ i, c i • A i) = ∑ i, c i • traceFinalQudits (k := k) (A i) := by
  ext a b
  simp only [traceFinalQudits, QAlgorithms.traceRight, Matrix.of_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem main {d r : ℕ} (hd : 0 < d) (hr : 0 < r) : ∀ (k : ℕ) (mu : Partition d (r + k)),
    traceFinalQudits (k := k) (isotypicProjector mu) =
      ∑ beta : Partition d r, ((pathCount beta mu : ℂ) * (mpbtSchurMultiplicity mu : ℂ) /
        (mpbtSchurMultiplicity beta : ℂ)) • isotypicProjector beta
  | 0, mu => by
    rw [traceFinal_zero]
    simp_rw [pathCount_zero]
    symm
    refine (Finset.sum_eq_single_of_mem mu (Finset.mem_univ _) ?_).trans ?_
    · intro b _ hb
      rw [if_neg hb, Nat.cast_zero, zero_mul, zero_div, zero_smul]
    · rw [if_pos rfl, Nat.cast_one, one_mul, div_self (mult_ne_zero mu), one_smul]
  | k + 1, mu => by
    rw [traceFinal_succ, step (m := r + k) hd (by omega) mu, traceFinal_sum_smul]
    simp_rw [main hd hr k, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun beta _ => ?_
    rw [← Finset.sum_smul, pathCount_succ]
    congr 1
    push_cast
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs
    · have h1 := mult_ne_zero ν
      have h2 := mult_ne_zero beta
      field_simp
    · simp

end P18Aux

open QAlgorithms.Papers.Independent.Extend50.P18

attribute [local instance] Classical.propDecidable

theorem solution (d r k : ℕ) (hd : 0 < d)
    (hr : 0 < r) (hk : 0 < k) (mu : QAlgorithms.Schur.Partition d (r+k)) :
    traceFinalQudits (k := k) (QAlgorithms.Schur.isotypicProjector mu) =
      ∑ beta : QAlgorithms.Schur.Partition d r,
        ((pathCount beta mu : ℂ) * (mpbtSchurMultiplicity mu : ℂ) / (mpbtSchurMultiplicity beta : ℂ)) •
          QAlgorithms.Schur.isotypicProjector beta :=
  P18Aux.main hd hr k mu
