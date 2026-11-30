-- Prove2me | solution 1 for MixedCloning.Optimal.hook_content_formula
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:32:40.508036+00:00
-- url     : https://prove2.me/submissions/90b67157-35b4-49ce-a971-6e4b9a1906b6

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

section HCFDet
open Finset Polynomial

namespace HCF

noncomputable def P (j : ℕ) (x : ℝ) : ℝ := (descPochhammer ℝ j).eval x

lemma P_zero (x : ℝ) : P 0 x = 1 := by simp [P]

lemma P_diff (j : ℕ) (x : ℝ) : P (j+1) (x+1) - P (j+1) x = ((j:ℝ)+1) * P j x := by
  have h1 : (descPochhammer ℝ (j+1)).eval (x+1) = (x+1) * (descPochhammer ℝ j).eval x := by
    rw [descPochhammer_succ_left]; simp [eval_comp]
  have h2 : (descPochhammer ℝ (j+1)).eval x = (descPochhammer ℝ j).eval x * (x - j) := by
    rw [descPochhammer_succ_right]; simp
  unfold P; rw [h1, h2]; ring

lemma sum_P_Ico (j a b : ℕ) (hab : a ≤ b) :
    ∑ x ∈ Ico a b, P j (x:ℝ) = (P (j+1) (b:ℝ) - P (j+1) (a:ℝ)) / ((j:ℝ)+1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega)]
    have := P_diff j ((a+k : ℕ) : ℝ)
    push_cast at this ⊢
    field_simp
    linarith

lemma det_sum_rows {n : ℕ} {β : Type*} [DecidableEq β] (S : Fin n → Finset β) (g : Fin n → β → ℝ) :
    ∑ m ∈ Fintype.piFinset S, det (of fun i j => g j (m i)) =
      det (of fun i j => ∑ x ∈ S i, g j x) := by
  have key : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      det M = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i, M i (σ i) := by
    intro M
    rw [← det_transpose, det_apply']
    rfl
  simp_rw [key]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [of_apply]
  rw [Finset.prod_univ_sum]

/-- Row differencing: subtracting consecutive rows and expanding along the first column. -/
lemma det_rowdiff (d : ℕ) (N : Matrix (Fin (d+1)) (Fin (d+1)) ℝ) (h0 : ∀ i, N i 0 = 1) :
    det N = (-1)^d * det (of fun (i j : Fin d) => N i.castSucc j.succ - N i.succ j.succ) := by
  set T : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    of fun i k => if k = i then 1 else if k.val = i.val + 1 then -1 else 0 with hT
  have hTtri : T.IsUpperTriangular := by
    intro i k hki
    simp only [hT, of_apply]
    have h1 : k ≠ i := ne_of_lt hki
    have h2 : k.val ≠ i.val + 1 := by
      have : k.val < i.val := hki
      omega
    simp [h1, h2]
  have hdetT : det T = 1 := by
    rw [det_of_isUpperTriangular hTtri]
    simp [hT]
  have hrow : ∀ (i : Fin d) j, (T * N) i.castSucc j = N i.castSucc j - N i.succ j := by
    intro i j
    rw [Matrix.mul_apply]
    have : ∀ k : Fin (d+1), T i.castSucc k * N k j =
        (if k = i.castSucc then N k j else 0) + (if k = i.succ then -N k j else 0) := by
      intro k
      simp only [hT, of_apply]
      by_cases h1 : k = i.castSucc
      · subst h1
        have : (i.castSucc : Fin (d+1)) ≠ i.succ := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [this]
      · have e : (k.val = (i.castSucc : Fin (d+1)).val + 1) ↔ k = i.succ := by
          constructor
          · intro h; ext; simp at h ⊢; omega
          · intro h; subst h; simp
        have hne : (i.succ : Fin (d+1)) ≠ i.castSucc := by
          intro h; have := congrArg Fin.val h; simp at this
        by_cases h2 : k = i.succ
        · subst h2; simp [hne]
        · have h3 : ¬ (k.val = i.val + 1) := by
            intro h; apply h2; ext; simp; omega
          simp [h1, h2, h3]
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hlast : ∀ j, (T * N) (Fin.last d) j = N (Fin.last d) j := by
    intro j
    rw [Matrix.mul_apply]
    have : ∀ k : Fin (d+1), T (Fin.last d) k * N k j = if k = Fin.last d then N k j else 0 := by
      intro k
      simp only [hT, of_apply]
      by_cases h1 : k = Fin.last d
      · simp [h1]
      · have h3 : ¬ (k.val = d + 1) := by have := k.isLt; omega
        simp [h1, h3]
    simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hdet : det N = det (T * N) := by rw [det_mul, hdetT, one_mul]
  rw [hdet, det_succ_column_zero, Fin.sum_univ_castSucc]
  have hz : ∀ i : Fin d, (T * N) i.castSucc 0 = 0 := by
    intro i; rw [hrow, h0, h0]; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, hlast, h0, mul_one,
    Fin.val_last, Fin.succAbove_last]
  congr 1
  congr 1
  ext i j
  simp [Matrix.submatrix_apply, hrow]

theorem sum_det_interlace (d : ℕ) (ℓ : Fin (d+1) → ℕ) (hℓ : ∀ i : Fin d, ℓ i.succ ≤ ℓ i.castSucc) :
    ∑ m ∈ Fintype.piFinset (fun i : Fin d => Ico (ℓ i.succ) (ℓ i.castSucc)),
        det (of fun i j : Fin d => P j (m i : ℝ)) =
      (-1)^d / (d.factorial : ℝ) * det (of fun i j : Fin (d+1) => P j (ℓ i : ℝ)) := by
  rw [det_sum_rows (fun i : Fin d => Ico (ℓ i.succ) (ℓ i.castSucc)) (fun j x => P j (x:ℝ))]
  have e1 : (of fun (i j : Fin d) => ∑ x ∈ Ico (ℓ i.succ) (ℓ i.castSucc), P j (x:ℝ)) =
      of fun i j => (fun j : Fin d => 1 / ((j:ℝ)+1)) j *
        (P (j+1) (ℓ i.castSucc : ℝ) - P (j+1) (ℓ i.succ : ℝ)) := by
    ext i j
    simp only [of_apply]
    rw [sum_P_Ico _ _ _ (hℓ i)]
    ring
  have hm := det_mul_row (fun j : Fin d => 1 / ((j:ℝ)+1))
    (of fun (i j : Fin d) => P ((j:ℕ)+1) (ℓ i.castSucc : ℝ) - P ((j:ℕ)+1) (ℓ i.succ : ℝ))
  simp only [of_apply] at hm
  rw [e1, hm]
  have hprod : ∏ j : Fin d, 1 / ((j:ℝ)+1) = 1 / (d.factorial : ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => 1 / ((j:ℝ)+1)) d, Finset.prod_div_distrib]
    simp only [Finset.prod_const_one]
    congr 1
    have := Finset.prod_range_add_one_eq_factorial d
    rw [← this]; push_cast; rfl
  rw [hprod]
  have hN := det_rowdiff d (of fun i j : Fin (d+1) => P j (ℓ i : ℝ)) (fun i => by simp [P_zero])
  have hN' : det (of fun (i j : Fin d) => P ((j:ℕ)+1) (ℓ i.castSucc : ℝ) - P ((j:ℕ)+1) (ℓ i.succ : ℝ)) =
      (-1)^d * det (of fun i j : Fin (d+1) => P j (ℓ i : ℝ)) := by
    rw [hN]
    simp only [of_apply, Fin.val_succ]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hN']
  ring

noncomputable def V {n : ℕ} (v : Fin n → ℝ) : ℝ := det (vandermonde v)

lemma det_P_eq_V {n : ℕ} (v : Fin n → ℝ) : det (of fun i j : Fin n => P j (v i)) = V v := by
  unfold V P
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde v (fun j => descPochhammer ℝ (j:ℕ))
    (fun j => descPochhammer_natDegree _ _) (fun j => monic_descPochhammer _ _)]

theorem sum_V_interlace (d : ℕ) (ℓ : Fin (d+1) → ℕ) (hℓ : ∀ i : Fin d, ℓ i.succ ≤ ℓ i.castSucc) :
    ∑ m ∈ Fintype.piFinset (fun i : Fin d => Ico (ℓ i.succ) (ℓ i.castSucc)),
        V (fun i => (m i : ℝ)) =
      (-1)^d / (d.factorial : ℝ) * V (fun i => (ℓ i : ℝ)) := by
  rw [← det_P_eq_V]
  simp_rw [← det_P_eq_V]
  exact sum_det_interlace d ℓ hℓ

end HCF

end HCFDet

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq
namespace HCF


theorem mem_diagramsInBox (h w : ℕ) (M : YoungDiagram) :
    M ∈ diagramsInBox h w ↔ ∀ c ∈ M.cells, c.1 < h ∧ c.2 < w := by
  unfold diagramsInBox
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hS, hM⟩
    split_ifs at hM with hs
    · rw [Finset.mem_singleton] at hM
      subst hM
      intro c hc
      have := Finset.mem_powerset.mp hS hc
      simpa [Finset.mem_product] using this
    · simp at hM
  · intro hc
    refine ⟨M.cells, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro c hcM
      simpa [Finset.mem_product] using hc c hcM
    · rw [dif_pos M.isLowerSet]
      exact Finset.mem_singleton.mpr rfl

theorem mem_cells_iff {μ : YoungDiagram} (i j : ℕ) : (i, j) ∈ μ.cells ↔ j < μ.rowLen i := by
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]

theorem rowLen_le_of_subset {M L : YoungDiagram} (i : ℕ)
    (h : ∀ j, (i, j) ∈ M.cells → (i, j) ∈ L.cells) : M.rowLen i ≤ L.rowLen i := by
  by_contra hc
  push Not at hc
  have h1 : (i, L.rowLen i) ∈ M.cells := (mem_cells_iff _ _).mpr hc
  have h2 := (mem_cells_iff _ _).mp (h _ h1)
  exact lt_irrefl _ h2

theorem ssyt_mono {L : YoungDiagram} {t : ℕ} {T : Cell L → Fin t} (hT : IsSSYT L t T)
    (a b : Cell L) (h1 : a.1.1 ≤ b.1.1) (h2 : a.1.2 ≤ b.1.2) : T a ≤ T b := by
  have hm : (a.1.1, b.1.2) ∈ L.cells :=
    L.isLowerSet (show (a.1.1, b.1.2) ≤ b.1 from Prod.mk_le_mk.mpr ⟨h1, le_rfl⟩) b.2
  let c : Cell L := ⟨(a.1.1, b.1.2), hm⟩
  have e1 : T a ≤ T c := hT.1 a c rfl h2
  have e2 : T c ≤ T b := by
    rcases h1.lt_or_eq with h | h
    · exact (hT.2 c b rfl h).le
    · have : c = b := Subtype.ext (Prod.ext h rfl)
      rw [this]
  exact e1.trans e2

theorem ssyt_row_bound {L : YoungDiagram} {t : ℕ} {T : Cell L → Fin t} (hT : IsSSYT L t T) :
    ∀ (i : ℕ) (c : Cell L), c.1.1 = i → i ≤ (T c).val := by
  intro i
  induction i with
  | zero => intros; exact Nat.zero_le _
  | succ i ih =>
    intro c hc
    have hle : i ≤ c.1.1 := by omega
    have hm : (i, c.1.2) ∈ L.cells :=
      L.isLowerSet (show (i, c.1.2) ≤ c.1 from Prod.mk_le_mk.mpr ⟨hle, le_rfl⟩) c.2
    have h1 := ih ⟨(i, c.1.2), hm⟩ rfl
    have h2 := hT.2 ⟨(i, c.1.2), hm⟩ c rfl (by simp only; omega)
    have h3 : (T ⟨(i, c.1.2), hm⟩).val < (T c).val := h2
    omega

/-- The cells of an SSYT with entries `< d`. -/
def low (L : YoungDiagram) (d : ℕ) (T : Cell L → Fin (d+1)) (hT : IsSSYT L (d+1) T) :
    YoungDiagram where
  cells := L.cells.filter fun c => ∃ h : c ∈ L.cells, (T ⟨c, h⟩).val < d
  isLowerSet := by
    intro a b hab ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ⊢
    obtain ⟨haL, h, hlt⟩ := ha
    have hbL : b ∈ L.cells := L.isLowerSet hab haL
    refine ⟨hbL, hbL, ?_⟩
    have := ssyt_mono hT ⟨b, hbL⟩ ⟨a, h⟩ (Prod.mk_le_mk.mp hab).1 (Prod.mk_le_mk.mp hab).2
    have h2 : (T ⟨b, hbL⟩).val ≤ (T ⟨a, h⟩).val := this
    omega

theorem mem_low {L : YoungDiagram} {d : ℕ} {T : Cell L → Fin (d+1)} {hT : IsSSYT L (d+1) T}
    (c : ℕ × ℕ) : c ∈ (low L d T hT).cells ↔ ∃ h : c ∈ L.cells, (T ⟨c, h⟩).val < d := by
  show c ∈ L.cells.filter _ ↔ _
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨h, h'⟩
    exact ⟨h, h, h'⟩

theorem low_mem_branches (L : YoungDiagram) (d : ℕ) (T : Cell L → Fin (d+1))
    (hT : IsSSYT L (d+1) T) : low L d T hT ∈ branches d L := by
  unfold branches
  rw [Finset.mem_filter, mem_diagramsInBox]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, j⟩ hc
    obtain ⟨h, hlt⟩ := (mem_low _).mp hc
    have hb := ssyt_row_bound hT i ⟨(i, j), h⟩ rfl
    have hj := (mem_cells_iff i j).mp h
    have := L.rowLen_anti 0 i (Nat.zero_le _)
    constructor
    · simp only; omega
    · simp only; omega
  · intro i
    constructor
    · by_contra hc
      push Not at hc
      have hL : (i+1, (low L d T hT).rowLen i) ∈ L.cells := (mem_cells_iff _ _).mpr hc
      have hL' : (i, (low L d T hT).rowLen i) ∈ L.cells :=
        L.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, le_rfl⟩) hL
      have hlt := hT.2 ⟨_, hL'⟩ ⟨_, hL⟩ rfl (by simp only; omega)
      have hlt' : (T ⟨_, hL'⟩).val < (T ⟨_, hL⟩).val := hlt
      have hle := (T ⟨_, hL⟩).isLt
      have hm : (i, (low L d T hT).rowLen i) ∈ (low L d T hT).cells :=
        (mem_low _).mpr ⟨hL', by omega⟩
      exact lt_irrefl _ ((mem_cells_iff _ _).mp hm)
    · apply rowLen_le_of_subset
      intro j hj
      exact ((mem_low _).mp hj).1

theorem sub_of_branch {d : ℕ} {L M : YoungDiagram} (hM : M ∈ branches d L) {c : ℕ × ℕ}
    (hc : c ∈ M.cells) : c ∈ L.cells := by
  obtain ⟨i, j⟩ := c
  have h := ((Finset.mem_filter.mp hM).2 i).2
  rw [mem_cells_iff] at hc ⊢
  omega

/-- Extend an SSYT of `M` with entries in `Fin d` by `d` on `L \ M`. -/
def ext (d : ℕ) (L M : YoungDiagram) (S : Cell M → Fin d) : Cell L → Fin (d+1) :=
  fun c => if h : c.1 ∈ M.cells then (S ⟨c.1, h⟩).castSucc else Fin.last d

theorem ext_ssyt {d : ℕ} {L M : YoungDiagram} (hM : M ∈ branches d L) {S : Cell M → Fin d}
    (hS : IsSSYT M d S) : IsSSYT L (d+1) (ext d L M S) := by
  have hint := (Finset.mem_filter.mp hM).2
  constructor
  · intro a b hab hab2
    unfold ext
    by_cases hb : b.1 ∈ M.cells
    · have ha : a.1 ∈ M.cells :=
        M.isLowerSet (Prod.mk_le_mk.mpr ⟨hab.le, hab2⟩) hb
      rw [dif_pos ha, dif_pos hb]
      exact Fin.castSucc_le_castSucc_iff.mpr (hS.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab hab2)
    · rw [dif_neg hb]
      exact Fin.le_last _
  · intro a b hab hab2
    unfold ext
    by_cases hb : b.1 ∈ M.cells
    · have ha : a.1 ∈ M.cells :=
        M.isLowerSet (Prod.mk_le_mk.mpr ⟨hab2.le, hab.le⟩) hb
      rw [dif_pos ha, dif_pos hb]
      exact Fin.castSucc_lt_castSucc_iff.mpr (hS.2 ⟨a.1, ha⟩ ⟨b.1, hb⟩ hab hab2)
    · rw [dif_neg hb]
      by_cases ha : a.1 ∈ M.cells
      · rw [dif_pos ha]
        exact Fin.castSucc_lt_last _
      · exfalso
        apply ha
        obtain ⟨⟨i, j⟩, haL⟩ := a
        obtain ⟨⟨i', j'⟩, hbL⟩ := b
        simp only at hab hab2 ha ⊢
        have h1 : (i+1, j) ∈ L.cells :=
          L.isLowerSet (Prod.mk_le_mk.mpr ⟨by omega, by omega⟩) hbL
        rw [mem_cells_iff] at h1 ⊢
        have := (hint i).1
        omega

theorem low_ext {d : ℕ} {L M : YoungDiagram} (hM : M ∈ branches d L) {S : Cell M → Fin d}
    (hS : IsSSYT M d S) : low L d (ext d L M S) (ext_ssyt hM hS) = M := by
  apply YoungDiagram.ext
  ext c
  rw [mem_low]
  constructor
  · rintro ⟨h, hlt⟩
    by_contra hc
    unfold ext at hlt
    rw [dif_neg hc] at hlt
    simp at hlt
  · intro hc
    refine ⟨sub_of_branch hM hc, ?_⟩
    unfold ext
    rw [dif_pos hc]
    simp

def fiberEquiv (d : ℕ) (L M : YoungDiagram) (hM : M ∈ branches d L) :
    {T : {T : Cell L → Fin (d+1) // IsSSYT L (d+1) T} // low L d T.1 T.2 = M} ≃
      {S : Cell M → Fin d // IsSSYT M d S} where
  toFun T := ⟨fun c => ⟨(T.1.1 ⟨c.1, sub_of_branch hM c.2⟩).val, by
      have h : c.1 ∈ (low L d T.1.1 T.1.2).cells := by rw [T.2]; exact c.2
      obtain ⟨_, h'⟩ := (mem_low _).mp h
      exact h'⟩, by
      constructor
      · intro a b h1 h2
        exact T.1.2.1 ⟨a.1, sub_of_branch hM a.2⟩ ⟨b.1, sub_of_branch hM b.2⟩ h1 h2
      · intro a b h1 h2
        exact T.1.2.2 ⟨a.1, sub_of_branch hM a.2⟩ ⟨b.1, sub_of_branch hM b.2⟩ h1 h2⟩
  invFun S := ⟨⟨ext d L M S.1, ext_ssyt hM S.2⟩, low_ext hM S.2⟩
  left_inv T := by
    obtain ⟨⟨T, hT⟩, hTM⟩ := T
    apply Subtype.ext
    apply Subtype.ext
    funext c
    simp only
    unfold ext
    by_cases hc : c.1 ∈ M.cells
    · rw [dif_pos hc]
      apply Fin.ext
      simp
    · rw [dif_neg hc]
      have : ¬ c.1 ∈ (low L d T hT).cells := by rw [hTM]; exact hc
      rw [mem_low] at this
      push Not at this
      have h1 : d ≤ (T c).val := this c.2
      apply Fin.ext
      have h2 := (T c).isLt
      simp only [Fin.val_last]
      omega
  right_inv S := by
    obtain ⟨S, hS⟩ := S
    apply Subtype.ext
    funext c
    apply Fin.ext
    simp [ext]

theorem branching (d : ℕ) (L : YoungDiagram) :
    schurCount L (d+1) = ∑ M ∈ branches d L, schurCount M d := by
  unfold schurCount
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun T : {T : Cell L → Fin (d+1) // IsSSYT L (d+1) T} =>
      low L d T.1 T.2) (t := branches d L) (fun T _ => low_mem_branches L d T.1 T.2)]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr (fiberEquiv d L M hM)

section HCFRest
open Finset
open _root_.HCF


def ellv (k : ℕ) (L : YoungDiagram) : Fin k → ℕ := fun i => L.rowLen i + (k - 1 - i)

theorem rowLen_eq_of {μ : YoungDiagram} {i n : ℕ} (h : ∀ j, (i, j) ∈ μ.cells ↔ j < n) :
    μ.rowLen i = n := by
  apply le_antisymm
  · by_contra hc
    push Not at hc
    have h1 : (i, n) ∈ μ.cells := (mem_cells_iff _ _).mpr hc
    exact lt_irrefl _ ((h n).mp h1)
  · by_contra hc
    push Not at hc
    have h1 : (i, μ.rowLen i) ∈ μ.cells := (h _).mpr hc
    exact lt_irrefl _ ((mem_cells_iff _ _).mp h1)

theorem eq_of_rowLen {M M' : YoungDiagram} (h : ∀ i, M.rowLen i = M'.rowLen i) : M = M' := by
  apply YoungDiagram.ext
  ext ⟨i, j⟩
  rw [mem_cells_iff, mem_cells_iff, h]

theorem rows_zero_of_box {k W i : ℕ} {M : YoungDiagram} (hM : M ∈ diagramsInBox k W)
    (hi : k ≤ i) : M.rowLen i = 0 := by
  apply rowLen_eq_of
  intro j
  constructor
  · intro hc
    have := ((mem_diagramsInBox k W M).mp hM _ hc).1
    simp only at this
    omega
  · intro h; omega

theorem height_le_of_box {k W : ℕ} {M : YoungDiagram} (hM : M ∈ diagramsInBox k W) :
    height M ≤ k := by
  unfold height
  by_contra hc
  push Not at hc
  have h1 : (k, 0) ∈ M.cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]; exact hc
  have := ((mem_diagramsInBox k W M).mp hM _ h1).1
  simp only at this
  omega

theorem rowLen_zero_of_height {k i : ℕ} {L : YoungDiagram} (hL : height L ≤ k) (hi : k ≤ i) :
    L.rowLen i = 0 := by
  apply rowLen_eq_of
  intro j
  constructor
  · intro hc
    have h0 : (i, 0) ∈ L.cells := L.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) hc
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen] at h0
    unfold height at hL
    omega
  · intro h; omega

/-- The Young diagram with prescribed antitone row lengths. -/
def ofFun (k B : ℕ) (w : Fin k → ℕ) (hw : Antitone w) : YoungDiagram where
  cells := (range k ×ˢ range B).filter fun c => ∃ h : c.1 < k, c.2 < w ⟨c.1, h⟩
  isLowerSet := by
    intro a b hab ha
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_range] at ha ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := ha
    obtain ⟨hb1, hb2⟩ := Prod.mk_le_mk.mp hab
    have hbk : b.1 < k := by omega
    have := hw (show (⟨b.1, hbk⟩ : Fin k) ≤ ⟨a.1, h3⟩ from Fin.mk_le_mk.mpr hb1)
    exact ⟨⟨hbk, by omega⟩, hbk, by omega⟩

theorem mem_ofFun {k B : ℕ} {w : Fin k → ℕ} {hw : Antitone w} (hB : ∀ i, w i ≤ B) (i j : ℕ) :
    (i, j) ∈ (ofFun k B w hw).cells ↔ ∃ h : i < k, j < w ⟨i, h⟩ := by
  show (i, j) ∈ (range k ×ˢ range B).filter _ ↔ _
  rw [mem_filter, mem_product, mem_range, mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨h, h'⟩
    exact ⟨⟨h, lt_of_lt_of_le h' (hB _)⟩, h, h'⟩

theorem rowLen_ofFun {k B : ℕ} {w : Fin k → ℕ} {hw : Antitone w} (hB : ∀ i, w i ≤ B)
    (i : Fin k) : (ofFun k B w hw).rowLen i = w i := by
  apply rowLen_eq_of
  intro j
  rw [mem_ofFun hB]
  constructor
  · rintro ⟨h, h'⟩; exact h'
  · intro h; exact ⟨i.isLt, h⟩

theorem rowLen_ofFun_ge {k B : ℕ} {w : Fin k → ℕ} {hw : Antitone w} (hB : ∀ i, w i ≤ B)
    (i : ℕ) (hi : k ≤ i) : (ofFun k B w hw).rowLen i = 0 := by
  apply rowLen_eq_of
  intro j
  rw [mem_ofFun hB]
  constructor
  · rintro ⟨h, h'⟩; omega
  · intro h; omega

theorem sum_branches_V (k : ℕ) (L : YoungDiagram) (hL : height L ≤ k+1) :
    ∑ M ∈ branches k L, V (fun i => (ellv k M i : ℝ)) =
      (-1)^k / (k.factorial : ℝ) * V (fun i => (ellv (k+1) L i : ℝ)) := by
  have hℓ : ∀ i : Fin k, ellv (k+1) L i.succ ≤ ellv (k+1) L i.castSucc := by
    intro i
    simp only [ellv, Fin.val_succ, Fin.val_castSucc]
    have := L.rowLen_anti i (i+1) (by omega)
    have := i.isLt
    omega
  rw [← sum_V_interlace k (ellv (k+1) L) hℓ]
  apply Finset.sum_bij (fun M _ => ellv k M)
  · intro M hM
    rw [Fintype.mem_piFinset]
    intro i
    have h := ((Finset.mem_filter.mp hM).2 i)
    simp only [ellv, Fin.val_succ, Fin.val_castSucc, mem_Ico]
    have := i.isLt
    omega
  · intro M hM M' hM' he
    apply eq_of_rowLen
    intro i
    by_cases hi : i < k
    · have := congrFun he ⟨i, hi⟩
      simp only [ellv] at this
      omega
    · rw [rows_zero_of_box (mem_filter.mp hM).1 (by omega),
        rows_zero_of_box (mem_filter.mp hM').1 (by omega)]
  · intro m hm
    rw [Fintype.mem_piFinset] at hm
    let w : Fin k → ℕ := fun i => m i - (k - 1 - i)
    have hw1 : ∀ i : Fin k, L.rowLen (i+1) ≤ w i ∧ w i ≤ L.rowLen i := by
      intro i
      have := hm i
      simp only [ellv, Fin.val_succ, Fin.val_castSucc, mem_Ico] at this
      have := i.isLt
      simp only [w]
      omega
    have hw : Antitone w := by
      intro i j hij
      rcases hij.lt_or_eq with h | h
      · have h1 := (hw1 j).2
        have h2 := (hw1 i).1
        have h0 : (i : ℕ) < j := h
        have h3 := L.rowLen_anti (i+1) j (by omega)
        omega
      · rw [h]
    have hB : ∀ i, w i ≤ L.rowLen 0 := by
      intro i
      have := (hw1 i).2
      have := L.rowLen_anti 0 i (Nat.zero_le _)
      omega
    refine ⟨ofFun k (L.rowLen 0) w hw, ?_, ?_⟩
    · unfold branches
      rw [mem_filter, mem_diagramsInBox]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, j⟩ hc
        obtain ⟨h, h'⟩ := (mem_ofFun hB i j).mp hc
        have := hB ⟨i, h⟩
        exact ⟨h, by simp only; omega⟩
      · intro i
        by_cases hi : i < k
        · have := rowLen_ofFun (hw := hw) hB ⟨i, hi⟩
          simp only at this
          rw [this]
          exact hw1 ⟨i, hi⟩
        · rw [rowLen_ofFun_ge hB i (by omega), rowLen_zero_of_height hL (by omega)]
          exact ⟨le_rfl, Nat.zero_le _⟩
    · funext i
      simp only [ellv]
      rw [rowLen_ofFun hB]
      have := hm i
      simp only [ellv, Fin.val_succ, Fin.val_castSucc, mem_Ico] at this
      have := i.isLt
      simp only [w]
      omega
  · intro M hM; rfl

theorem bot_cells (c : ℕ × ℕ) : c ∉ (⊥ : YoungDiagram).cells := by
  rw [YoungDiagram.mem_cells]; exact YoungDiagram.notMem_bot c

theorem rowLen_bot (i : ℕ) : (⊥ : YoungDiagram).rowLen i = 0 := by
  apply rowLen_eq_of
  intro j
  constructor
  · intro h; exact absurd h (bot_cells _)
  · intro h; omega

theorem height_bot : height ⊥ = 0 := by
  unfold height
  by_contra hc
  have h1 : (0, 0) ∈ (⊥ : YoungDiagram).cells := by
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]; omega
  exact bot_cells _ h1

theorem schurCount_bot (t : ℕ) : schurCount ⊥ t = 1 := by
  unfold schurCount
  have he : IsEmpty (Cell ⊥) := ⟨fun c => bot_cells _ c.2⟩
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨isEmptyElim, ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩⟩, ?_⟩
  intro y
  apply Subtype.ext
  funext c
  exact isEmptyElim c

theorem eq_bot_of_height {L : YoungDiagram} (hL : height L ≤ 0) : L = ⊥ := by
  apply eq_of_rowLen
  intro i
  rw [rowLen_zero_of_height hL (Nat.zero_le i), rowLen_bot]

theorem weyl (k : ℕ) : ∀ L : YoungDiagram, height L ≤ k →
    (schurCount L k : ℝ) * V (fun i => (ellv k ⊥ i : ℝ)) = V (fun i => (ellv k L i : ℝ)) := by
  induction k with
  | zero =>
    intro L hL
    rw [eq_bot_of_height hL, schurCount_bot]
    simp
  | succ k ih =>
    have key : ∀ L : YoungDiagram, height L ≤ k + 1 →
        (schurCount L (k+1) : ℝ) * V (fun i => (ellv k ⊥ i : ℝ)) =
          (-1)^k / (k.factorial : ℝ) * V (fun i => (ellv (k+1) L i : ℝ)) := by
      intro L hL
      rw [branching, Nat.cast_sum, Finset.sum_mul, ← sum_branches_V k L hL]
      refine Finset.sum_congr rfl fun M hM => ?_
      exact ih M (height_le_of_box (mem_filter.mp hM).1)
    intro L hL
    have hb := key ⊥ (by rw [height_bot]; omega)
    rw [schurCount_bot, Nat.cast_one, one_mul] at hb
    have hL' := key L hL
    rw [hb] at hL'
    have hc : (-1 : ℝ)^k / (k.factorial : ℝ) ≠ 0 := by
      apply div_ne_zero
      · exact pow_ne_zero _ (by norm_num)
      · exact_mod_cast Nat.factorial_ne_zero k
    have := hL'
    rw [mul_left_comm] at this
    exact mul_left_cancel₀ hc this


theorem mem_cells_iff_col {μ : YoungDiagram} (i j : ℕ) : (i, j) ∈ μ.cells ↔ i < μ.colLen j := by
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]

theorem hook_eq (L : YoungDiagram) (i k : ℕ) :
    hook L (i, k) = (L.rowLen i - k) + (L.colLen k - (i + 1)) := by
  have e : hook L (i, k) =
      ((Ico k (L.rowLen i)).image (fun j => (i, j)) ∪
        (Ioo i (L.colLen k)).image (fun r => (r, k))).card := by
    unfold hook
    congr 1
    ext ⟨a, b⟩
    rw [mem_filter, mem_union, mem_image, mem_image]
    simp only [mem_Ico, mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨hm, h⟩
      rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · exact Or.inl ⟨b, ⟨h2, (mem_cells_iff _ _).mp hm⟩, rfl, rfl⟩
      · exact Or.inr ⟨a, ⟨h2, (mem_cells_iff_col _ _).mp hm⟩, rfl, rfl⟩
    · rintro (⟨j, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨r, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact ⟨(mem_cells_iff _ _).mpr h2, Or.inl ⟨rfl, h1⟩⟩
      · exact ⟨(mem_cells_iff_col _ _).mpr h2, Or.inr ⟨rfl, h1⟩⟩
  rw [e, card_union_of_disjoint, card_image_of_injOn, card_image_of_injOn, Nat.card_Ico,
    Nat.card_Ioo]
  · omega
  · intro a _ b _ h; simpa using h
  · intro a _ b _ h; simpa using h
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    obtain ⟨r, hr, hr'⟩ := mem_image.mp hx'
    simp only [Prod.mk.injEq] at hr'
    simp only [mem_Ioo] at hr
    omega

/-- Row sums `ℓ_j = λ_j + d - 1 - j` as a function of `j : ℕ`. -/
def ellN (d : ℕ) (L : YoungDiagram) (j : ℕ) : ℕ := L.rowLen j + (d - 1 - j)

theorem factorial_mul_prod (m n : ℕ) :
    (∏ k ∈ range n, (m + 1 + k)) * m.factorial = (m + n).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_right_comm, ih, show m + (n+1) = (m + n) + 1 by omega,
      Nat.factorial_succ]
    ring

theorem prod_Ioo_sub (i d : ℕ) : ∏ j ∈ Ioo i d, (j - i) = (d - 1 - i).factorial := by
  rw [← Ico_add_one_left_eq_Ioo, prod_Ico_eq_prod_range]
  have : ∀ k ∈ range (d - (i+1)), (i + 1 + k - i) = k + 1 := by intro k _; omega
  rw [prod_congr rfl this, prod_range_add_one_eq_factorial]
  congr 1
  omega

/-- First identity: `∏_{k<λ_i}(d-i+k) · ∏_{i<j<d}(j-i) = ℓ_i!`. -/
theorem E1 (d : ℕ) (L : YoungDiagram) (i : ℕ) (hi : i < d) :
    (∏ k ∈ range (L.rowLen i), (d - i + k)) * ∏ j ∈ Ioo i d, (j - i) =
      (ellN d L i).factorial := by
  rw [prod_Ioo_sub]
  have := factorial_mul_prod (d - 1 - i) (L.rowLen i)
  have e : ∀ k ∈ range (L.rowLen i), d - i + k = d - 1 - i + 1 + k := by intro k _; omega
  rw [prod_congr rfl e, this, ellN]
  congr 1
  omega

/-- Second identity (hook lemma): `∏_{k<λ_i} h(i,k) · ∏_{i<j<d}(ℓ_i-ℓ_j) = ℓ_i!`. -/
theorem E2 (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d) (i : ℕ) (hi : i < d) :
    (∏ k ∈ range (L.rowLen i), hook L (i, k)) * ∏ j ∈ Ioo i d, (ellN d L i - ellN d L j) =
      (ellN d L i).factorial := by
  unfold height at hL
  set lam := L.rowLen i with hlam
  -- basic facts
  have hcol : ∀ k, k < lam → i < L.colLen k ∧ L.colLen k ≤ d := by
    intro k hk
    have h1 : (i, k) ∈ L.cells := (mem_cells_iff _ _).mpr hk
    have h2 := (mem_cells_iff_col _ _).mp h1
    have h3 := L.colLen_anti 0 k (Nat.zero_le _)
    exact ⟨h2, by omega⟩
  have hrow : ∀ j, i < j → L.rowLen j ≤ lam := fun j hj => L.rowLen_anti i j hj.le
  set A := (range lam).image (fun k => hook L (i, k)) with hA
  set B := (Ioo i d).image (fun j => ellN d L i - ellN d L j) with hB
  have injA : Set.InjOn (fun k => hook L (i, k)) (range lam) := by
    intro a ha b hb h
    simp only [coe_range, Set.mem_Iio] at ha hb
    simp only [hook_eq] at h
    have h1 := hcol a ha
    have h2 := hcol b hb
    rcases lt_trichotomy a b with hab | hab | hab
    · have := L.colLen_anti a b hab.le; omega
    · exact hab
    · have := L.colLen_anti b a hab.le; omega
  have injB : Set.InjOn (fun j => ellN d L i - ellN d L j) (Ioo i d) := by
    intro a ha b hb h
    simp only [coe_Ioo, Set.mem_Ioo] at ha hb
    simp only [ellN] at h
    have h1 := hrow a ha.1
    have h2 := hrow b hb.1
    rcases lt_trichotomy a b with hab | hab | hab
    · have := L.rowLen_anti a b hab.le; omega
    · exact hab
    · have := L.rowLen_anti b a hab.le; omega
  have hdisj : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, hj'⟩ := mem_image.mp hx'
    rw [mem_range] at hk
    rw [mem_Ioo] at hj
    rw [hook_eq] at hj'
    simp only [ellN] at hj'
    have h1 := hcol k hk
    have h2 := hrow j hj.1
    by_cases hkj : k < L.rowLen j
    · have : (j, k) ∈ L.cells := (mem_cells_iff _ _).mpr hkj
      have := (mem_cells_iff_col _ _).mp this
      omega
    · have : (j, k) ∉ L.cells := fun h => hkj ((mem_cells_iff _ _).mp h)
      have : ¬ j < L.colLen k := fun h => this ((mem_cells_iff_col _ _).mpr h)
      omega
  have hsub : A ∪ B ⊆ Icc 1 (ellN d L i) := by
    intro x hx
    rw [mem_Icc]
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      rw [mem_range] at hk
      rw [hook_eq, ellN]
      have := hcol k hk
      omega
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      rw [mem_Ioo] at hj
      simp only [ellN]
      have := hrow j hj.1
      omega
  have hcard : (A ∪ B).card = ellN d L i := by
    rw [card_union_of_disjoint hdisj, card_image_of_injOn injA, card_image_of_injOn injB,
      card_range, Nat.card_Ioo, ellN]
    omega
  have heq : A ∪ B = Icc 1 (ellN d L i) := by
    apply eq_of_subset_of_card_le hsub
    rw [hcard, Nat.card_Icc]
    omega
  have hprod : ∏ x ∈ A ∪ B, x = (ellN d L i).factorial := by
    rw [heq, ← prod_Ico_id_eq_factorial, ← Ico_add_one_right_eq_Icc]
  rw [prod_union hdisj, prod_image injA, prod_image injB] at hprod
  exact hprod


theorem V_range (n : ℕ) (f : ℕ → ℝ) :
    V (fun i : Fin n => f i) = ∏ i ∈ range n, ∏ j ∈ Ioo i n, (f j - f i) := by
  unfold V
  rw [det_vandermonde, ← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Ioo i n, (f j - f i))]
  refine prod_congr rfl fun i _ => ?_
  rw [← Fin.map_valEmbedding_Ioi, prod_map]
  rfl

theorem cells_prod (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d) (F : ℕ × ℕ → ℝ) :
    ∏ c ∈ L.cells, F c = ∏ i ∈ range d, ∏ k ∈ range (L.rowLen i), F (i, k) := by
  apply prod_finset_product
  rintro ⟨a, b⟩
  rw [mem_cells_iff, mem_range, mem_range]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_contra ha
    rw [rowLen_zero_of_height hL (by simp only at ha ⊢; omega)] at h
    omega
  · exact fun h => h.2

theorem bot_eq (d j : ℕ) (hj : j < d) : (ellN d ⊥ j : ℝ) + j + 1 = d := by
  have : ellN d ⊥ j + j + 1 = d := by
    simp only [ellN, rowLen_bot]; omega
  exact_mod_cast this

theorem row_identity (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d) (i : ℕ) (hi : i < d) :
    ∏ j ∈ Ioo i d, ((ellN d L j : ℝ) - ellN d L i) =
      (∏ j ∈ Ioo i d, ((ellN d ⊥ j : ℝ) - ellN d ⊥ i)) *
        ∏ k ∈ range (L.rowLen i), ((d : ℝ) + (content (i, k) : ℝ)) / hook L (i, k) := by
  have hle : ∀ j ∈ Ioo i d, ellN d L j ≤ ellN d L i := by
    intro j hj
    rw [mem_Ioo] at hj
    have := L.rowLen_anti i j hj.1.le
    simp only [ellN]
    omega
  have hA : (∏ k ∈ range (L.rowLen i), ((d : ℝ) + (content (i, k) : ℝ))) *
      ∏ j ∈ Ioo i d, ((j : ℝ) - i) = ((ellN d L i).factorial : ℝ) := by
    rw [← E1 d L i hi, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    congr 1
    · refine prod_congr rfl fun k _ => ?_
      simp only [content]
      push_cast [Nat.cast_sub hi.le]
      ring
    · refine prod_congr rfl fun j hj => ?_
      rw [mem_Ioo] at hj
      rw [Nat.cast_sub hj.1.le]
  have hH : (∏ k ∈ range (L.rowLen i), (hook L (i, k) : ℝ)) *
      ∏ j ∈ Ioo i d, ((ellN d L i : ℝ) - ellN d L j) = ((ellN d L i).factorial : ℝ) := by
    rw [← E2 d L hL i hi, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (hle j hj)]
  have hfac : ((ellN d L i).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  have hJ : ∏ j ∈ Ioo i d, ((j : ℝ) - i) ≠ 0 := by
    rw [← hA] at hfac; exact right_ne_zero_of_mul hfac
  have hH0 : ∏ k ∈ range (L.rowLen i), (hook L (i, k) : ℝ) ≠ 0 := by
    rw [← hH] at hfac; exact left_ne_zero_of_mul hfac
  have step : ∀ j ∈ Ioo i d, ((ellN d L j : ℝ) - ellN d L i) =
      ((ellN d ⊥ j : ℝ) - ellN d ⊥ i) * (((ellN d L i : ℝ) - ellN d L j) / ((j : ℝ) - i)) := by
    intro j hj
    rw [mem_Ioo] at hj
    have e1 := bot_eq d j hj.2
    have e2 := bot_eq d i hi
    have hji : (j : ℝ) - i ≠ 0 := by
      have : (i : ℝ) < j := by exact_mod_cast hj.1
      linarith
    have : (ellN d ⊥ j : ℝ) - ellN d ⊥ i = -((j : ℝ) - i) := by linarith
    rw [this]
    field_simp
    ring
  rw [prod_congr rfl step, prod_mul_distrib, prod_div_distrib, prod_div_distrib]
  congr 1
  rw [div_eq_div_iff hJ hH0]
  linarith [hA, hH, mul_comm (∏ k ∈ range (L.rowLen i), (hook L (i, k) : ℝ))
    (∏ j ∈ Ioo i d, ((ellN d L i : ℝ) - ellN d L j))]

theorem hcf (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d) :
    (schurCount L d : ℝ) = ∏ c ∈ L.cells, ((d : ℝ) + (content c : ℝ)) / hook L c := by
  have hw := weyl d L hL
  have h1 : V (fun i => (ellv d L i : ℝ)) = V (fun i : Fin d => ((ellN d L i : ℕ) : ℝ)) := rfl
  have h0 : V (fun i => (ellv d ⊥ i : ℝ)) = V (fun i : Fin d => ((ellN d ⊥ i : ℕ) : ℝ)) := rfl
  rw [h1, h0, V_range d (fun j => (ellN d L j : ℝ)), V_range d (fun j => (ellN d ⊥ j : ℝ))] at hw
  rw [cells_prod d L hL]
  rw [prod_congr rfl (fun i hi => row_identity d L hL i (mem_range.mp hi)), prod_mul_distrib] at hw
  have hne : ∏ i ∈ range d, ∏ j ∈ Ioo i d, ((ellN d ⊥ j : ℝ) - ellN d ⊥ i) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro i hi
    rw [prod_ne_zero_iff]
    intro j hj
    rw [mem_range] at hi
    rw [mem_Ioo] at hj
    have e1 := bot_eq d j hj.2
    have e2 := bot_eq d i hi
    have : (i : ℝ) < j := by exact_mod_cast hj.1
    intro h
    linarith
  rw [mul_comm (schurCount L d : ℝ)] at hw
  exact mul_left_cancel₀ hne hw

end HCFRest

end HCF
end MixedCloning.Optimal

open MixedCloning.Optimal in
theorem solution (d : ℕ) (L : YoungDiagram) (hL : height L ≤ d) :
    (schurCount L d : ℝ) = ∏ c ∈ L.cells, ((d : ℝ) + (content c : ℝ)) / hook L c :=
  MixedCloning.Optimal.HCF.hcf d L hL
