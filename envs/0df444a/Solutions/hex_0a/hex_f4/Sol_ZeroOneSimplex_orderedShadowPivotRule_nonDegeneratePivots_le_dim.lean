-- Prove2me | solution 1 for ZeroOneSimplex.orderedShadowPivotRule_nonDegeneratePivots_le_dim
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:46:10.774882+00:00
-- url     : https://prove2.me/submissions/5927bb91-84b1-4c74-af95-a7e39c84c5b8

import Mathlib
import Definitions.hex_ec.hex_41.Def_ZeroOneSimplex_LPData_IsRun
import Definitions.hex_0a.hex_1e.Def_ZeroOneSimplex_IsEdge
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000
noncomputable section
open Matrix ZeroOneSimplex ZeroOneSimplex.LPData Filter
open scoped Topology
namespace ZS
variable {n m p : ℕ} {L : LPData n m p}
variable {B C : Finset (Fin n ⊕ Fin p)} {j l : Fin n ⊕ Fin p}

def cut (B : Finset (Fin n ⊕ Fin p)) (z : B → ℝ) : (Fin n ⊕ Fin p) → ℝ :=
  fun i => if h : i ∈ B then z ⟨i,h⟩ else 0

def matB (L : LPData n m p) (B : Finset (Fin n ⊕ Fin p)) : (B → ℝ) →ₗ[ℝ] ((Fin m ⊕ Fin p) → ℝ) where
  toFun z := ∑ i : B, z i • fun r => L.stdA r i
  map_add' := by intros; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum, mul_smul]

lemma act (L : LPData n m p) {z : (Fin n ⊕ Fin p) → ℝ} (hz : ∀ i, i ∉ B → z i = 0) :
    L.stdA *ᵥ z = matB L B (fun i => z i) := by
  ext r
  change (∑ i, L.stdA r i * z i) = (∑ i : B, z i • fun r => L.stdA r i) r
  rw [Finset.sum_apply, ← Finset.sum_subset (Finset.subset_univ B)
    (by intro i _ hi; simp [hz i hi]), Finset.sum_subtype B (p := fun i => i ∈ B) (F := inferInstanceAs (Fintype B)) (by simp)]
  simp [mul_comm]

lemma ker (h : L.IsBasis B) {z : (Fin n ⊕ Fin p) → ℝ}
    (hm : L.stdA *ᵥ z = 0) (hz : ∀ i, i ∉ B → z i = 0) : z = 0 := by
  rw [act L hz] at hm
  ext i
  by_cases hi : i ∈ B
  · exact Fintype.linearIndependent_iff.mp h.2 (fun k => z k) hm ⟨i,hi⟩
  exact hz i hi

lemma unique (h : L.IsBasis B) {x y : (Fin n ⊕ Fin p) → ℝ} (he : L.stdA *ᵥ x = L.stdA *ᵥ y)
    (ha : ∀ i, i ∉ B → x i = y i) : x = y := by
  refine sub_eq_zero.mp (ker h (z := x-y) ?_ ?_)
  · rw [mulVec_sub, he, sub_self]
  · intro i hi
    exact sub_eq_zero.mpr (ha i hi)

lemma actCut (L : LPData n m p) (z : B → ℝ) :
    L.stdA *ᵥ cut B z = matB L B z := by
  rw [act L (B := B) (by intro i hi; simp [cut, hi])]
  congr 1
  ext i
  simp [cut]

lemma solves (h : L.IsBasis B) (r : (Fin m ⊕ Fin p) → ℝ) :
    L.stdA *ᵥ L.basicSolFor B r = r ∧ ∀ i, i ∉ B → L.basicSolFor B r i = 0 := by
  have hs : Function.Surjective (matB L B) := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [h.1])).mp
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    ext i
    exact Fintype.linearIndependent_iff.mp h.2 z hz i
  obtain ⟨z,hz⟩ := hs r
  have ex : ∃! x, L.stdA *ᵥ x = r ∧ ∀ i, i ∉ B → x i = 0 := by
    refine ⟨cut B z, ⟨(actCut L z).trans hz, by intro i hi; simp [cut, hi]⟩, ?_⟩
    intro y hy
    exact unique h (hy.1.trans ((actCut L z).trans hz).symm)
      (by intro i hi; simp [hy.2 i hi, cut, hi])
  unfold basicSolFor
  rw [dif_pos ex]
  exact Classical.choose_spec ex.exists

lemma solEq (h : L.IsBasis B) {x : (Fin n ⊕ Fin p) → ℝ} {r : (Fin m ⊕ Fin p) → ℝ}
    (hm : L.stdA *ᵥ x = r) (hz : ∀ i, i ∉ B → x i = 0) : L.basicSolFor B r = x :=
  unique h ((solves h r).1.trans hm.symm) fun i hi => ((solves h r).2 i hi).trans (hz i hi).symm

lemma basis_of_ker (hc : B.card = m + p)
    (hk : ∀ z : (Fin n ⊕ Fin p) → ℝ, L.stdA *ᵥ z = 0 → (∀ i, i ∉ B → z i = 0) → z = 0) :
    L.IsBasis B := by
  refine ⟨hc,Fintype.linearIndependent_iff.mpr ?_⟩
  intro z hz i
  have hh := hk (cut B z) ((actCut L z).trans hz) (by intro i hi; simp [cut,hi])
  simpa [cut] using congrFun hh i.val

lemma piv (h : L.IsBasis B) (hj : j ∉ B) :
    L.stdA *ᵥ L.pivotDir B j = 0 ∧ L.pivotDir B j j = 1 ∧
      ∀ i, i ∉ B → i ≠ j → L.pivotDir B j i = 0 := by
  let y : Fin n ⊕ Fin p → ℝ := Pi.single j 1
  let z := L.basicSolFor B (L.stdA *ᵥ y)
  have a := solves h (L.stdA *ᵥ y)
  have hm : L.stdA *ᵥ (y - z) = 0 := by rw [mulVec_sub, show L.stdA *ᵥ z = _ from a.1, sub_self]
  have hy : (y-z) j = 1 := by simp [z,a.2 j hj]; simp [y]
  have ho : ∀ i, i ∉ B → i ≠ j → (y-z) i = 0 := by
    intro i hi ne; simp [z,a.2 i hi]; simp [y, Pi.single_eq_of_ne ne]
  have ex : ∃! w, L.stdA *ᵥ w = 0 ∧ w j = 1 ∧ ∀ i, i ∉ B → i ≠ j → w i = 0 := by
    refine ⟨y-z, ⟨hm,hy,ho⟩, ?_⟩
    rintro w ⟨hw,wj,wo⟩
    refine unique h (hw.trans hm.symm) ?_
    intro i hi
    by_cases he : i = j
    · subst i; rw [hy,wj]
    rw [wo i hi he, ho i hi he]
  unfold pivotDir
  rw [dif_pos ex]
  exact Classical.choose_spec ex.exists

lemma after (hp : L.IsPivot B C j l) : L.IsBasis C := by
  obtain ⟨h,hj,hl,hn,_,rfl⟩ := hp
  obtain ⟨hm,ha,hb⟩ := piv h.1 hj
  apply basis_of_ker
  · rw [Finset.card_insert_of_notMem (by simp [hj]),Finset.card_erase_add_one hl,h.1.1]
  intro z hz hs
  have he : z = z j • L.pivotDir B j := by
    refine unique h.1 (by rw [mulVec_smul, hm, smul_zero,hz]) ?_
    intro i hi
    by_cases ne : i = j
    · subst i; simp [ha]
    simp [hb i hi ne, hs i (by simp [ne,hi])]
  have hh := congrFun he l
  rw [hs l (by have : l ≠ j := by rintro rfl; contradiction
               simp [this]),Pi.smul_apply,smul_eq_mul] at hh
  have hj0 := (mul_eq_zero.mp hh.symm).resolve_right hn.ne
  exact he.trans (by rw [hj0,zero_smul])

lemma moved (hp : L.IsPivot B C j l) (r : Fin m ⊕ Fin p → ℝ) :
    L.basicSolFor C r = L.basicSolFor B r +
      (L.basicSolFor B r l / (-L.pivotDir B j l)) • L.pivotDir B j := by
  apply solEq (after hp)
  obtain ⟨h,hj,hl,hn,_,rfl⟩ := hp
  · rw [mulVec_add,mulVec_smul,(piv h.1 hj).1,smul_zero,add_zero,(solves h.1 r).1]
  obtain ⟨h,hj,hl,hn,_,rfl⟩ := hp
  intro i hi
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases he : i = l
  · subst i
    field_simp [hn.ne]
    <;> ring
  simp only [Finset.mem_insert,Finset.mem_erase,he,ne_eq,not_false_eq_true,true_and,not_or] at hi
  rw [(solves h.1 r).2 i hi.2, (piv h.1 hj).2.2 i hi.2 hi.1,mul_zero,add_zero]
lemma piv_out (h : L.IsBasis B) (hj : j ∉ B) (i) (hi : i ∉ B) :
    0 ≤ L.pivotDir B j i := by
  by_cases he : i = j
  · subst i; rw [(piv h hj).2.1]; norm_num
  rw [(piv h hj).2.2 i hi he]

lemma after_nn (hp : L.IsPivot B C j l) {r : Fin m ⊕ Fin p → ℝ}
    (hr : 0 ≤ L.basicSolFor B r)
    (ht : ∀ k ∈ B, L.pivotDir B j k < 0 →
      L.basicSolFor B r l / (-L.pivotDir B j l) ≤ L.basicSolFor B r k / (-L.pivotDir B j k)) :
    0 ≤ L.basicSolFor C r := by
  rw [moved hp]
  obtain ⟨h,hj,hl,hn,_⟩ := hp
  intro k
  simp only [Pi.zero_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases ha : L.pivotDir B j k < 0
  · have hk : k ∈ B := by by_contra hh; exact ha.not_ge (piv_out h.1 hj k hh)
    have hh := (le_div_iff₀ (neg_pos.mpr ha)).mp (ht k hk ha)
    linarith
  exact add_nonneg (hr k) (mul_nonneg (div_nonneg (hr l) (neg_nonneg.mpr hn.le)) (not_lt.mp ha))

lemma feasible (hp : L.IsPivot B C j l) : L.IsFeasibleBasis C :=
  ⟨after hp,after_nn hp (r := L.stdb) hp.1.2 hp.2.2.2.2.1⟩

def pr (z : Fin n ⊕ Fin p → ℝ) : Fin n → ℝ := z ∘ Sum.inl

lemma rhs (L : LPData n m p) (z : Fin n ⊕ Fin p → ℝ) :
    L.stdA *ᵥ z = Sum.elim (L.A *ᵥ pr z) (L.D *ᵥ pr z + z ∘ Sum.inr) := by
  simp [stdA,fromBlocks_mulVec,pr]

def liftPt (L : LPData n m p) (x : Fin n → ℝ) : Fin n ⊕ Fin p → ℝ :=
  Sum.elim x (L.d - L.D *ᵥ x)

lemma lp {x : Fin n → ℝ} (hx : x ∈ L.feasibleRegion) :
    L.stdA *ᵥ liftPt L x = L.stdb ∧ 0 ≤ liftPt L x := by
  constructor
  · rw [rhs]
    change Sum.elim (L.A *ᵥ x) (L.D *ᵥ x + (L.d - L.D *ᵥ x)) = _
    rw [hx.1,add_sub_cancel]; rfl
  rintro (i|i)
  · exact hx.2.2 i
  exact sub_nonneg.mpr (hx.2.1 i)

lemma fromPt {z : Fin n ⊕ Fin p → ℝ} (hm : L.stdA *ᵥ z = L.stdb) (hz : 0 ≤ z) :
    pr z ∈ L.feasibleRegion ∧ liftPt L (pr z) = z := by
  rw [rhs] at hm
  have hh (i : Fin p) : (L.D *ᵥ pr z) i + z (.inr i) = L.d i := congrFun hm (.inr i)
  refine ⟨⟨funext (fun i => congrFun hm (.inl i)),?_,fun i => hz (.inl i)⟩,?_⟩
  · intro i
    exact (le_add_of_nonneg_right (show 0 ≤ z (.inr i) from hz _)).trans (hh i).le
  funext i
  cases i with
  | inl => rfl
  | inr i => exact sub_eq_of_eq_add' (hh i).symm

lemma vertex (h : L.IsFeasibleBasis B) :
    L.vertexOf B ∈ Set.extremePoints ℝ L.feasibleRegion := by
  have hs := solves h.1 L.stdb
  have hh := fromPt hs.1 h.2
  refine ⟨hh.1, ?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,he,hsum⟩
  have hl : a • liftPt L x + b • liftPt L y = L.basicSol B := by
    rw [← show liftPt L (L.vertexOf B) = L.basicSol B from hh.2,← hsum]
    funext i
    cases i with
    | inl => rfl
    | inr i =>
      simp [liftPt,mulVec_add,mulVec_smul]
      linear_combination L.d i * he
  have heq : liftPt L x = L.basicSol B := by
    refine unique h.1 ((lp hx).1.trans hs.1.symm) ?_
    intro i hi
    have hz : L.basicSol B i = 0 := hs.2 i hi
    have hw := congrFun hl i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz] at hw
    rw [hz]
    exact (mul_eq_zero.mp ((add_eq_zero_iff_of_nonneg (mul_nonneg ha.le ((lp hx).2 i))
      (mul_nonneg hb.le ((lp hy).2 i))).mp hw).1).resolve_left ha.ne'
  exact funext (fun i => congrFun heq (.inl i))

lemma must_leave (h01 : L.IsZeroOneLP) (h : L.IsFeasibleBasis B) (hj : j ∉ B) :
    ∃ l ∈ B, L.pivotDir B j l < 0 := by
  by_contra! hh
  let w := L.pivotDir B j
  have hw : 0 ≤ w := fun i => by
    by_cases hi : i ∈ B
    · exact hh i hi
    exact piv_out h.1 hj i hi
  have hp := piv h.1 hj
  obtain ⟨R,hR⟩ := h01.2.1.exists_norm_le
  have hR' : 0 ≤ R := (norm_nonneg _).trans (hR _ (vertex h).1)
  have he : pr w = 0 := by
    ext i
    have hi : 0 ≤ pr w i := hw (.inl i)
    by_contra hn
    have hi' := hi.lt_of_ne (Ne.symm hn)
    let t := (R+1) / pr w i
    have ht : 0 ≤ t := by unfold t; positivity
    have hm : L.stdA *ᵥ (L.basicSol B + t • w) = L.stdb := by
      rw [mulVec_add,mulVec_smul, show L.stdA *ᵥ w = 0 from hp.1,
        smul_zero,add_zero]
      exact (solves h.1 _).1
    have ha := (norm_le_pi_norm _ i).trans (hR _ (fromPt hm
      (add_nonneg h.2 (smul_nonneg ht hw))).1)
    rw [Real.norm_eq_abs] at ha
    have hb := (le_abs_self _).trans ha
    change L.basicSol B (.inl i) + t * pr w i ≤ R at hb
    rw [show t * pr w i = R+1 by exact div_mul_cancel₀ _ hi'.ne'] at hb
    linarith [show 0 ≤ L.basicSol B (.inl i) from h.2 _]
  have he' : w = 0 := by
    have hm : L.stdA *ᵥ w = 0 := hp.1
    rw [rhs,he,Matrix.mulVec_zero,Matrix.mulVec_zero,zero_add] at hm
    funext k
    cases k with
    | inl i => exact congrFun he i
    | inr i => exact congrFun hm (.inr i)
  exact zero_ne_one ((congrFun he' j).symm.trans hp.2.1)

variable {v c : Fin n → ℝ}
lemma reprCone (h : L.IsBasis B) (hc : ∀ i, i ∉ B → c ⬝ᵥ L.edgeDir B i ≤ 0)
    {z : Fin n ⊕ Fin p → ℝ} (hm : L.stdA *ᵥ z = 0) (hz : ∀ i, i ∉ B → 0 ≤ z i) :
    c ⬝ᵥ pr z ≤ 0 := by
  let s := Finset.univ \ B
  have he : z = ∑ i ∈ s, z i • L.pivotDir B i := by
    refine unique h ?_ ?_
    · rw [hm,mulVec_sum]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      rw [mulVec_smul,(piv h (Finset.mem_sdiff.mp hi).2).1, smul_zero]
    intro k hk
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem k (by simp [s,hk])]
    · simp [(piv h hk).2.1]
    intro i hi hik
    simp [(piv h (Finset.mem_sdiff.mp hi).2).2.2 k hk (Ne.symm hik)]
  have he' : pr z = ∑ i ∈ s, z i • L.edgeDir B i := by
    ext k
    exact (congrFun he (.inl k)).trans (by simp [Finset.sum_apply,edgeDir])
  rw [he',dotProduct_sum]
  apply Finset.sum_nonpos
  intro i hi
  have ho := (Finset.mem_sdiff.mp hi).2
  rw [dotProduct_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hz i ho) (hc i ho)

lemma objective (h : L.IsFeasibleBasis B) (hc : ∀ i, i ∉ B → c ⬝ᵥ L.edgeDir B i ≤ 0) :
    IsMaximizer L.feasibleRegion c (L.vertexOf B) := by
  refine ⟨(vertex h).1, ?_⟩
  intro y hy
  have he : L.stdA *ᵥ (liftPt L y - L.basicSol B) = 0 := by
    rw [mulVec_sub, (lp hy).1, basicSol, (solves h.1 _).1,sub_self]
  have hs := reprCone h.1 hc he (by
    intro i hi; rw [Pi.sub_apply,basicSol,(solves h.1 _).2 i hi,sub_zero]; exact (lp hy).2 i)
  change c ⬝ᵥ (y - L.vertexOf B) ≤ 0 at hs
  rwa [dotProduct_sub, sub_nonpos] at hs

lemma direct {z : Fin n ⊕ Fin p → ℝ} (hm : L.stdA *ᵥ z = 0)
    (hz : ∀ i, i ∉ B → 0 ≤ z i) : pr z ∈ L.basicCone B := by
  rw [rhs] at hm
  refine ⟨funext (fun i => congrFun hm (.inl i)), fun i hi => hz _ hi, ?_⟩
  intro i hi
  have hh : (L.D *ᵥ pr z) i + z (.inr i) = 0 := congrFun hm (.inr i)
  linarith [hz _ hi]

lemma edge_mem (h : L.IsBasis B) (hj : j ∉ B) : L.edgeDir B j ∈ L.basicCone B :=
  direct (piv h hj).1 (piv_out h hj)

lemma allCone (h : L.IsBasis B) (hc : ∀ i, i ∉ B → c ⬝ᵥ L.edgeDir B i ≤ 0)
    {z : Fin n → ℝ} (hz : z ∈ L.basicCone B) : c ⬝ᵥ z ≤ 0 := by
  let w := Sum.elim z (-(L.D *ᵥ z))
  apply reprCone h hc (z := w)
  · rw [rhs,show pr w = z from rfl,hz.1,
        show w ∘ Sum.inr = -(L.D *ᵥ z) from rfl,add_neg_cancel]
    ext i; cases i <;> rfl
  rintro (i|i) hi
  · exact hz.2.1 i hi
  exact neg_nonneg.mpr (hz.2.2 i hi)

lemma transfer (hp : L.IsPivot B C j l)
    (hc : ∀ i, i ∉ B → c ⬝ᵥ L.edgeDir B i ≤ 0)
    (he : c ⬝ᵥ L.edgeDir B j = 0) : ∀ k, k ∉ C → c ⬝ᵥ L.edgeDir C k ≤ 0 := by
  intro k hk
  have h := hp.1.1
  have hj := hp.2.1
  let w := L.pivotDir C k
  have hw : L.stdA *ᵥ (w - w j • L.pivotDir B j) = 0 := by
    rw [mulVec_sub,mulVec_smul,(piv h hj).1,smul_zero, sub_zero]
    exact (piv (after hp) hk).1
  have hs := reprCone h hc hw (by
    intro i hi
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases ne : i = j
    · subst i; simp [(piv h hj).2.1]
    rw [(piv h hj).2.2 i hi ne,mul_zero,sub_zero]
    exact piv_out (after hp) hk i (by rw [hp.2.2.2.2.2]; simp [ne,hi]))
  change c ⬝ᵥ (L.edgeDir C k - w j • L.edgeDir B j) ≤ 0 at hs
  simpa [dotProduct_sub,dotProduct_smul,he] using hs

lemma support (h : L.IsBasis B) (hr : L.IsReady B v) (hj : L.IsShadowEntering B v j) :
    ∃ a : ℝ, 0 < a ∧ (L.c - a • v) ⬝ᵥ L.edgeDir B j = 0 ∧
      ∀ i, i ∉ B → (L.c - a • v) ⬝ᵥ L.edgeDir B i ≤ 0 := by
  let w := L.edgeDir B j
  have hv : 0 < v ⬝ᵥ w := hr _ (edge_mem h hj.1) hj.2.1
  let a := L.c ⬝ᵥ w / v ⬝ᵥ w
  have ha : 0 < a := div_pos hj.2.1 hv
  have he : a * (v ⬝ᵥ w) = L.c ⬝ᵥ w := div_mul_cancel₀ _ hv.ne'
  refine ⟨a,ha,?_,?_⟩
  · rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,he,sub_self]
  intro i hi
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul,sub_nonpos]
  by_cases hc : 0 < L.c ⬝ᵥ L.edgeDir B i
  · exact (div_le_iff₀ (hr _ (edge_mem h hi) hc)).mp (hj.2.2 i hi hc)
  by_cases hn : 0 ≤ v ⬝ᵥ L.edgeDir B i
  · exact (not_lt.mp hc).trans (mul_nonneg ha.le hn)
  let b := -(v ⬝ᵥ L.edgeDir B i) / (v ⬝ᵥ w)
  have hb : 0 ≤ b := div_nonneg (neg_nonneg.mpr (not_le.mp hn).le) hv.le
  have he' : b * (v ⬝ᵥ w) = -(v ⬝ᵥ L.edgeDir B i) := div_mul_cancel₀ _ hv.ne'
  have hm : L.edgeDir B i + b • w ∈ L.basicCone B := by
    apply direct (z := L.pivotDir B i + b • L.pivotDir B j)
    · rw [mulVec_add,mulVec_smul,(piv h hi).1,(piv h hj.1).1,smul_zero,zero_add]
    exact fun k hk => add_nonneg (piv_out h hi k hk) (mul_nonneg hb (piv_out h hj.1 k hk))
  have hh := not_imp_not.mpr (hr _ hm)
  have hn' : ¬ 0 < v ⬝ᵥ (L.edgeDir B i + b • w) := by
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul,he',add_neg_cancel]
    exact lt_irrefl _
  have hh' := not_lt.mp (hh hn')
  rw [dotProduct_add,dotProduct_smul,smul_eq_mul,← he, mul_left_comm, he',mul_neg] at hh'
  linarith

lemma nextReady (hp : L.IsPivot B C j l) (hr : L.IsReady B v) (hj : L.IsShadowEntering B v j) :
    L.IsReady C v := by
  obtain ⟨a,ha,he,hh⟩ := support hp.1.1 hr hj
  intro z hz hc
  have hw := allCone (after hp) (transfer hp hh he) hz
  rw [sub_dotProduct,smul_dotProduct,smul_eq_mul] at hw
  exact pos_of_mul_pos_right (by linarith : 0 < a * (v ⬝ᵥ z)) ha.le

lemma diff (hp : L.IsPivot B C j l) (c : Fin n → ℝ) :
    c ⬝ᵥ L.vertexOf C - c ⬝ᵥ L.vertexOf B =
      (L.basicSol B l / (-L.pivotDir B j l)) * (c ⬝ᵥ L.edgeDir B j) := by
  have he : L.vertexOf C = L.vertexOf B +
      (L.basicSol B l / (-L.pivotDir B j l)) • L.edgeDir B j :=
    funext fun i => congrFun (moved hp L.stdb) (.inl i)
  rw [he,dotProduct_add,dotProduct_smul,smul_eq_mul,add_sub_cancel_left]

lemma gain (hp : L.IsPivot B C j l) (hh : L.vertexOf C ≠ L.vertexOf B)
    (hc : 0 < c ⬝ᵥ L.edgeDir B j) : c ⬝ᵥ L.vertexOf B < c ⬝ᵥ L.vertexOf C := by
  apply sub_pos.mp
  rw [diff hp]
  apply mul_pos _ hc
  apply div_pos _ (neg_pos.mpr hp.2.2.2.1)
  apply lt_of_le_of_ne (show 0 ≤ L.basicSol B l from hp.1.2 l)
  intro he
  apply hh
  unfold vertexOf basicSol
  rw [moved hp, show L.basicSolFor B L.stdb l = 0 from he.symm,zero_div,zero_smul,add_zero]

-- Scalar polynomial with unperturbed constant term
def poly {s : ℕ} (b : ℝ) (a : Fin s → ℝ) (x : ℝ) : ℝ :=
  b + ∑ i, x ^ (i.val+1) * a i

lemma lim_poly {s : ℕ} (b : ℝ) (a : Fin s → ℝ) :
    Tendsto (poly b a) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
  have h : Continuous (poly b a) := by unfold poly; fun_prop
  simpa [poly] using (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto

lemma poly_sign {s : ℕ} (b : ℝ) (a : Fin s → ℝ) :
    (∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < poly b a x) ∨
    (∀ᶠ x in 𝓝[>] (0 : ℝ), poly b a x < 0) ∨
      b = 0 ∧ ∀ i, a i = 0 := by
  induction s generalizing b with
  | zero =>
    rcases lt_trichotomy 0 b with h|h|h
    · exact Or.inl (by simp [poly,h])
    · exact Or.inr (Or.inr ⟨h.symm, fun i => Fin.elim0 i⟩)
    exact Or.inr (Or.inl (by simp [poly,h]))
  | succ s ih =>
    rcases lt_trichotomy 0 b with h|h|h
    · exact Or.inl ((lim_poly b a).eventually (lt_mem_nhds h))
    case inr.inr => exact Or.inr (Or.inl ((lim_poly b a).eventually (gt_mem_nhds h)))
    subst b
    have he (x : ℝ) : poly 0 a x = x * poly (a 0) (fun i : Fin s => a i.succ) x := by
      simp [poly,Fin.sum_univ_succ,mul_add,Finset.mul_sum,pow_succ,mul_left_comm,mul_assoc,mul_comm]
    rcases ih (a 0) (fun i => a i.succ) with hp|hn|⟨ha,hz⟩
    · left
      filter_upwards [hp,self_mem_nhdsWithin] with x hx hx'
      rw [he]
      exact mul_pos hx' hx
    · right; left
      filter_upwards [hn,self_mem_nhdsWithin] with x hx hx'
      rw [he]
      exact mul_neg_of_pos_of_neg hx' hx
    exact Or.inr (Or.inr ⟨rfl,Fin.cases ha hz⟩)

lemma compare {s : ℕ} (b d u v : ℝ) (a f : Fin s → ℝ) :
    (∀ᶠ x in 𝓝[>] (0 : ℝ), poly b a x / u ≤ poly d f x / v) ∨
    (∀ᶠ x in 𝓝[>] (0 : ℝ), poly d f x / v < poly b a x / u) := by
  have he (x : ℝ) : poly (b/u - d/v) (fun i => a i/u-f i/v) x =
      poly b a x / u - poly d f x / v := by
    simp only [poly,mul_sub,← mul_div_assoc,Finset.sum_sub_distrib,← Finset.sum_div]
    ring
  rcases poly_sign (b/u - d/v) (fun i => a i/u-f i/v) with hp|hn|⟨hb,hz⟩
  · right; filter_upwards [hp] with x hx; exact sub_pos.mp ((he x) ▸ hx)
  · left; filter_upwards [hn] with x hx; exact (sub_neg.mp ((he x) ▸ hx)).le
  left; apply Eventually.of_forall
  intro x
  apply sub_nonpos.mp
  rw [← he]
  simp [poly,hb,hz]

variable {e : Fin (m+p) → Fin n ⊕ Fin p}
def pb (L : LPData n m p) (B : Finset (Fin n ⊕ Fin p)) (e : Fin (m+p) → Fin n ⊕ Fin p) (x : ℝ) :=
  L.basicSolFor B (L.perturbedRhs e x)
def valid (L : LPData n m p) (e : Fin (m+p) → Fin n ⊕ Fin p) (B : Finset (Fin n ⊕ Fin p)) :=
  ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ pb L B e ε

lemma combSol (h : L.IsBasis B) (b : Fin m ⊕ Fin p → ℝ) {s : ℕ}
    (r : Fin s → Fin m ⊕ Fin p → ℝ) (a : Fin s → ℝ) :
    L.basicSolFor B (b + ∑ i, a i • r i) =
      L.basicSolFor B b + ∑ i, a i • L.basicSolFor B (r i) := by
  apply solEq h
  · rw [mulVec_add,mulVec_sum,(solves h _).1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul,(solves h _).1]
  intro i hi
  rw [Pi.add_apply,(solves h _).2 i hi,zero_add, Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by simp [(solves h _).2 i hi]

lemma pb_poly (h : L.IsBasis B) (e : Fin (m+p) → Fin n ⊕ Fin p) (x : ℝ) (k : Fin n ⊕ Fin p) :
    pb L B e x k = poly (L.basicSol B k) (fun i => L.basicSolFor B (L.stdA.col (e i)) k) x := by
  have he : L.perturbedRhs e x = L.stdb + ∑ i, x ^ (i.val+1) • L.stdA.col (e i) := by
    ext t; simp [perturbedRhs,Finset.sum_apply,Matrix.col]
  unfold pb
  rw [he,combSol h L.stdb (fun i => L.stdA.col (e i)) (fun i => x ^ (i.val+1))]
  simp [poly,Finset.sum_apply,basicSol]

lemma init_valid (h : L.IsFeasibleBasis B) (he : ∀ i, e i ∈ B) : valid L e B := by
  unfold valid
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  intro k
  rw [pb_poly h.1]
  apply add_nonneg (h.2 k)
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (by positivity)
  have hh : L.basicSolFor B (L.stdA.col (e i)) = Pi.single (e i) 1 := by
    apply solEq h.1
    · simp
    intro t ht
    exact Pi.single_eq_of_ne (fun hh : t = e i => ht (hh.symm ▸ he i)) _
  dsimp only; rw [hh]
  by_cases hk : k = e i
  · subst k; simp
  simp [Pi.single_eq_of_ne hk]

def nums (L : LPData n m p) (e : Fin (m+p) → Fin n ⊕ Fin p) :=
  ∃ A, L.IsBasis A ∧ Function.Injective e ∧ ∀ i, e i ∈ A

lemma enum (h : L.IsBasis B) : ∃ e : Fin (m+p) → Fin n ⊕ Fin p,
    Function.Injective e ∧ ∀ i, e i ∈ B := by
  let f := (Fintype.equivFinOfCardEq (α := B) (n := m+p) (by simp [h.1])).symm
  exact ⟨fun i => f i, Subtype.val_injective.comp f.injective, fun i => (f i).property⟩

lemma has_coeff (h : L.IsBasis B) (he : nums L e) (hl : l ∈ B) :
    ¬ ∀ i, L.basicSolFor B (L.stdA.col (e i)) l = 0 := by
  intro hz
  obtain ⟨A,hA,hi,ha⟩ := he
  let y := L.basicSolFor A (L.stdA.col l)
  have hy := solves hA (L.stdA.col l)
  have heq : Finset.univ.image e = A := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.image_subset_iff.mpr fun i _ => ha i
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin,hA.1]
  have hm : L.stdA.col l = 0 + ∑ i, y (e i) • L.stdA.col (e i) := by
    rw [zero_add,← Finset.sum_image (f := fun i => y i • L.stdA.col i) hi.injOn, heq,
      Finset.sum_subtype A (p := fun i => i ∈ A) (F := inferInstanceAs (Fintype A)) (by simp)]
    exact (hy.1.symm.trans (act L hy.2))
  have hs : L.basicSolFor B (L.stdA.col l) = Pi.single l 1 := by
    apply solEq h
    · simp
    exact fun t ht => Pi.single_eq_of_ne (fun hh : t = l => ht (hh.symm ▸ hl)) _
  have hh := congrFun hs l
  rw [hm,combSol h 0 (fun i => L.stdA.col (e i)) (fun i => y (e i)),
    show L.basicSolFor B 0 = 0 from solEq h (by simp) (by simp)] at hh
  simp [Finset.sum_apply,hz] at hh

lemma valid_pos (h : L.IsBasis B) (he : nums L e) (hv : valid L e B) (hl : l ∈ B) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < pb L B e x l := by
  simp only [pb_poly h]
  rcases poly_sign (L.basicSol B l) (fun i => L.basicSolFor B (L.stdA.col (e i)) l) with hp|hn|hz
  · exact hp
  · obtain ⟨x,hx,hx'⟩ := (hv.and hn).exists
    exact False.elim (hx'.not_ge (by rw [← pb_poly h]; exact hx l))
  exact False.elim (has_coeff h he hl hz.2)

lemma lex_pivot (h01 : L.IsZeroOneLP) (h : L.IsFeasibleBasis B) (hv : valid L e B) (hj : j ∉ B) :
    ∃ C l, L.IsPivot B C j l ∧ valid L e C := by
  let s := B.filter (fun k => L.pivotDir B j k < 0)
  let f := fun i x => pb L B e x i / (-L.pivotDir B j i)
  have hcmp : ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ i k, f i x ≤ f k x →
      ∀ᶠ y in 𝓝[>] (0 : ℝ), f i y ≤ f k y := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    have ha : (∀ᶠ x in 𝓝[>] (0 : ℝ), f i x ≤ f k x) ∨
        (∀ᶠ x in 𝓝[>] (0 : ℝ), f k x < f i x) := by
      simp only [f,pb_poly h.1]
      exact compare _ _ _ _ _ _
    rcases ha with ha|ha
    · exact Eventually.of_forall fun _ _ => ha
    exact ha.mono fun _ hx hh => (hx.not_ge hh).elim
  obtain ⟨x,hx⟩ := hcmp.exists
  obtain ⟨l,hl,hmin⟩ := Finset.exists_min_image s (fun i => f i x)
    (by obtain ⟨k,hk,hn⟩ := must_leave h01 h hj; exact ⟨k,Finset.mem_filter.mpr ⟨hk,hn⟩⟩)
  have hmin' : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ k ∈ s, f l y ≤ f k y :=
    (eventually_all_finite s.finite_toSet).mpr (fun k hk => hx l k (hmin k hk))
  have lim (i) : Tendsto (f i) (𝓝[>] (0 : ℝ))
      (𝓝 (L.basicSol B i / (-L.pivotDir B j i))) := by
    simp only [f,pb_poly h.1]
    exact (lim_poly _ _).div_const _
  obtain ⟨hb,hn⟩ := Finset.mem_filter.mp hl
  have hp : L.IsPivot B (insert j (B.erase l)) j l := by
    refine ⟨h,hj,hb,hn,?_,rfl⟩
    intro k hk hneg
    exact le_of_tendsto_of_tendsto (lim l) (lim k)
      (hmin'.mono fun y hy => hy k (Finset.mem_filter.mpr ⟨hk,hneg⟩))
  refine ⟨_,_,hp,?_⟩
  unfold valid
  filter_upwards [hv,hmin'] with y hy hy'
  exact after_nn hp (r := L.perturbedRhs e y) hy
    (fun k hk hk' => hy' k (Finset.mem_filter.mpr ⟨hk,hk'⟩))

def value (L : LPData n m p) (e : Fin (m+p) → Fin n ⊕ Fin p) (c : Fin n → ℝ)
    (B : Finset (Fin n ⊕ Fin p)) (x : ℝ) : ℝ := c ⬝ᵥ pr (pb L B e x)

lemma growth (he : nums L e) (hv : valid L e B) (hp : L.IsPivot B C j l)
    (hc : 0 < c ⬝ᵥ L.edgeDir B j) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), value L e c B x < value L e c C x := by
  filter_upwards [valid_pos hp.1.1 he hv hp.2.2.1] with x hx
  let a := pb L B e x l / (-L.pivotDir B j l)
  have ha : 0 < a := div_pos hx (neg_pos.mpr hp.2.2.2.1)
  have hm : pr (pb L C e x) = pr (pb L B e x) + a • L.edgeDir B j :=
    funext (fun i => congrFun (moved hp (L.perturbedRhs e x)) (.inl i))
  unfold value
  rw [hm,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact lt_add_of_pos_right _ (mul_pos ha hc)

-- Choose one sufficiently small positive perturbation for all possible comparisons.
lemma simultaneous (L : LPData n m p) (e : Fin (m+p) → Fin n ⊕ Fin p) (c : Fin n → ℝ) :
    ∃ x : ℝ, ∀ A D : Finset (Fin n ⊕ Fin p),
      (∀ᶠ y in 𝓝[>] (0 : ℝ), value L e c A y < value L e c D y) →
      value L e c A x < value L e c D x := by
  apply Eventually.exists (f := 𝓝[>] (0 : ℝ))
  refine eventually_all.mpr fun A => eventually_all.mpr fun D => ?_
  by_cases h : ∀ᶠ y in 𝓝[>] (0 : ℝ), value L e c A y < value L e c D y
  · exact h.mono fun y hy _ => hy
  exact Eventually.of_forall fun _ hy => (h hy).elim

variable {A : Finset (Fin n ⊕ Fin p)} {T t₀ : ℕ} {P : ℕ → Finset (Fin n ⊕ Fin p)}
lemma pathFeas (h : L.IsRun A T t₀ P) {t : ℕ} (ht : t ≤ T) : L.IsFeasibleBasis (P t) := by
  rcases t with _|t
  · rw [h.2.1]; exact h.2.2.1
  by_cases hi : t < t₀
  · obtain ⟨j,l,hp,_⟩ := h.2.2.2.1 t hi
    exact feasible hp
  obtain ⟨j,l,hp,_⟩ := h.2.2.2.2.2 t (not_lt.mp hi) ht
  exact feasible hp

lemma pathReady (h : L.IsRun A T t₀ P) {t : ℕ} (hi : t₀ ≤ t) (ht : t ≤ T) :
    L.IsReady (P t) (L.orderedShadowVec (L.vertexOf A)) := by
  induction t,hi using Nat.le_induction with
  | base => exact h.2.2.2.2.1
  | succ t hi ih =>
    obtain ⟨j,l,hp,hs⟩ := h.2.2.2.2.2 t hi ht
    exact nextReady hp (ih (by omega)) hs

lemma lexCount (h : L.IsLexRun A T t₀ P e) : T ≤ t₀ + Fintype.card (Finset (Fin n ⊕ Fin p)) := by
  obtain ⟨x,hx⟩ := simultaneous L e L.c
  let Q := fun i : Fin (T-t₀+1) => P (t₀ + i.val)
  have hen : nums L e := ⟨P t₀,(pathFeas h.1 h.1.1).1,h.2.1,h.2.2.1⟩
  have hs : StrictMono fun i => value L e L.c (Q i) x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have ht : t₀ + i.val < T := by omega
    obtain ⟨j,l,hp,hj⟩ := h.1.2.2.2.2.2 _ (Nat.le_add_right _ _) ht
    have hg := growth hen (h.2.2.2 _ (Nat.le_add_right _ _) ht.le) hp hj.2.1
    exact hx _ _ hg
  have hin : Function.Injective Q := fun i k he => hs.injective (congrArg (fun A => value L e L.c A x) he)
  have hc := Fintype.card_le_of_injective Q hin
  rw [Fintype.card_fin] at hc
  omega

lemma lexExtend (h01 : L.IsZeroOneLP) (h : L.IsLexRun A T t₀ P e) :
    L.IsOptimalBasis (P T) ∨ ∃ D, L.IsLexRun A (T+1) t₀ (fun t => if t ≤ T then P t else D) e := by
  classical
  have hb := pathFeas h.1 (le_refl T)
  by_cases ho : ∀ i, i ∉ P T → L.c ⬝ᵥ L.edgeDir (P T) i ≤ 0
  · exact Or.inl ⟨hb,ho⟩
  right
  let v := L.orderedShadowVec (L.vertexOf A)
  let s := (Finset.univ \ P T).filter fun i => 0 < L.c ⬝ᵥ L.edgeDir (P T) i
  have hs (i) : i ∈ s ↔ i ∉ P T ∧ 0 < L.c ⬝ᵥ L.edgeDir (P T) i := by simp [s]
  push Not at ho
  obtain ⟨k,hk⟩ := ho
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image s
    (fun i => L.c ⬝ᵥ L.edgeDir (P T) i / v ⬝ᵥ L.edgeDir (P T) i) ⟨k,(hs k).mpr hk⟩
  have he : L.IsShadowEntering (P T) v j := by
    obtain ⟨h1,h2⟩ := (hs j).mp hj
    exact ⟨h1,h2,fun i hi hc => hm _ ((hs i).mpr ⟨hi,hc⟩)⟩
  have h0 := h.1.1
  obtain ⟨D,l,hp,hv⟩ := lex_pivot h01 hb (h.2.2.2 T h0 le_rfl) he.1
  refine ⟨D,⟨by omega,by simpa using h.1.2.1,h.1.2.2.1,?_,?_,?_⟩,h.2.1,?_,?_⟩
  · intro t ht
    simpa [show t ≤ T by omega,show t+1 ≤ T by omega] using h.1.2.2.2.1 t ht
  · simpa [h0] using h.1.2.2.2.2.1
  · intro t hi ht
    by_cases hh : t = T
    · subst t; simpa using (show ∃ j l, L.IsPivot (P T) D j l ∧ L.IsShadowEntering (P T) v j
          from ⟨j,l,hp,he⟩)
    simpa [show t ≤ T by omega,show t+1 ≤ T by omega] using h.1.2.2.2.2.2 t hi (by omega)
  · simpa [h0] using h.2.2.1
  intro t hi ht
  by_cases ht' : t ≤ T
  · simpa [ht'] using h.2.2.2 t hi ht'
  simpa only [if_neg ht'] using (show ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    0 ≤ L.basicSolFor D (L.perturbedRhs e ε) from hv)

lemma phaseOne (h01 : L.IsZeroOneLP) (hA : L.IsFeasibleBasis A)
    (a : ℝ) (ha : 0 < a)
    (hmax : ∀ D, L.IsFeasibleBasis D →
      (L.c - a • v) ⬝ᵥ L.vertexOf D ≤ (L.c - a • v) ⬝ᵥ L.vertexOf A) :
    ∃ (T : ℕ) (P : ℕ → Finset (Fin n ⊕ Fin p)), P 0 = A ∧ L.IsFeasibleBasis (P T) ∧
      (∀ t < T, L.IsDegeneratePivot (P t) (P (t+1))) ∧ L.IsReady (P T) v := by
  classical
  obtain ⟨e,hi,he⟩ := enum hA.1
  have hen : nums L e := ⟨A,hA.1,hi,he⟩
  let c := L.c - a • v
  obtain ⟨x,hx⟩ := simultaneous L e c
  let s := Finset.univ.filter fun D => L.IsFeasibleBasis D ∧ valid L e D ∧
      L.vertexOf D = L.vertexOf A ∧ ∃ (T : ℕ) (P : ℕ → Finset (Fin n ⊕ Fin p)), P 0 = A ∧ P T = D ∧
        ∀ t < T, L.IsDegeneratePivot (P t) (P (t+1))
  have h₀ : A ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA,init_valid hA he,rfl,
      0,fun _ => A,rfl,rfl,by simp⟩
  obtain ⟨D,hD,hd⟩ := Finset.exists_max_image s (fun B => value L e c B x) ⟨_,h₀⟩
  obtain ⟨_,hb,hv,hm,T,P,hP,rfl,hf⟩ := Finset.mem_filter.mp hD
  refine ⟨T,P,hP,hb,hf,?_⟩
  have hc : ∀ j, j ∉ P T → c ⬝ᵥ L.edgeDir (P T) j ≤ 0 := by
    intro j hj
    by_contra! hg
    obtain ⟨C,l,hp,hw⟩ := lex_pivot h01 hb hv hj
    have heq : L.vertexOf C = L.vertexOf (P T) := by
      by_contra hn
      have hw' := gain hp hn hg
      rw [hm] at hw'
      exact hw'.not_ge (hmax C (feasible hp))
    have hs : C ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,feasible hp,hw,heq.trans hm,
        T+1,fun t => if t ≤ T then P t else C,by simpa using hP,by simp,?_⟩
      intro t ht
      by_cases hh : t = T
      · subst t; simpa using (show L.IsDegeneratePivot (P T) C from ⟨j,l,hp,heq⟩)
      simpa [show t ≤ T by omega,show t+1 ≤ T by omega] using hf t (by omega)
    exact (hx _ _ (growth hen hv hp hg)).not_ge (hd C hs)
  intro z hz ht
  have hh := allCone hb.1 hc hz
  rw [show c = L.c - a • v from rfl,sub_dotProduct,smul_dotProduct,smul_eq_mul] at hh
  exact pos_of_mul_pos_right (by linarith : 0 < a * (v ⬝ᵥ z)) ha.le

-- Coordinates with successively higher weight
def bits (x : Fin n → ℝ) := ∀ i, x i = 0 ∨ x i = 1
variable {x y z u : Fin n → ℝ}
lemma bit (h01 : L.IsZeroOneLP) (h : L.IsFeasibleBasis B) : bits (L.vertexOf B) :=
  h01.2.2.1 _ (vertex h)

lemma cs (L : LPData n m p) : 2 ≤ L.cStar := by
  unfold cStar
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => abs_nonneg _)

lemma obj_bd (L : LPData n m p) (hx : bits x) (hy : bits y) :
    L.c ⬝ᵥ y - L.c ⬝ᵥ x ≤ L.cStar - 2 := by
  rw [cStar,add_sub_cancel_right,← dotProduct_sub]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  rcases hx i with h|h <;> rcases hy i with g|g <;> rw [h,g] <;>
    linarith [le_abs_self (L.c i),neg_le_abs (L.c i),abs_nonneg (L.c i)]

lemma gap (h01 : L.IsZeroOneLP) (hx : bits x) (hy : bits y)
    (hg : L.c ⬝ᵥ x < L.c ⬝ᵥ y) : 1 ≤ L.c ⬝ᵥ y - L.c ⬝ᵥ x := by
  have hc (w : Fin n → ℝ) (hw : bits w) : ∃ t : ℤ, L.c ⬝ᵥ w = t := by
    choose f hf using h01.2.2.2
    refine ⟨∑ i, if w i = 0 then 0 else f i,?_⟩
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases hw i with h|h <;> simp [h,hf]
  obtain ⟨a,ha⟩ := hc x hx
  obtain ⟨b,hb⟩ := hc y hy
  rw [ha,hb] at hg ⊢
  have hab : a < b := by exact_mod_cast hg
  exact_mod_cast (show (1 : ℤ) ≤ b - a by omega)

def ssum (K : ℝ) (q : ℕ) : ℝ := ∑ i ∈ Finset.range q, K ^ (i+1)
lemma ss_nonneg (L : LPData n m p) (q : ℕ) : 0 ≤ ssum L.cStar q :=
  Finset.sum_nonneg fun i _ => pow_nonneg (by linarith [cs L]) _
lemma ss_succ (K : ℝ) (q : ℕ) : ssum K (q+1) = ssum K q + K ^ (q+1) :=
  Finset.sum_range_succ _ _
lemma ss_eq (K : ℝ) (q : ℕ) : K ^ (q+1) = (K-2) * ssum K q + ssum K q + K := by
  have he : ssum K q = (∑ i ∈ Finset.range q, K ^ i) * K := by
    simp [ssum,pow_succ, Finset.sum_mul]
  rw [he,pow_succ]
  linear_combination -K * geom_sum_mul K q

lemma fi_le (h : y ≠ x) : ∃ i : Fin n, y i ≠ x i ∧ fIndex x y = i.val + 1 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  let s := Finset.univ.filter fun i => y i ≠ x i
  have ha : k ∈ s := by simp [s,hk]
  obtain ⟨i,hi,he⟩ := s.exists_mem_eq_sup ⟨k,ha⟩ (fun i => i.val+1)
  exact ⟨i,(Finset.mem_filter.mp hi).2,he⟩
lemma idx (i : Fin n) (h : y i ≠ x i) : i.val + 1 ≤ fIndex x y :=
  Finset.le_sup (f := fun i : Fin n => i.val + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
lemma idx0 (x : Fin n → ℝ) : fIndex x x = 0 := by simp [fIndex]

def disp (L : LPData n m p) (x y : Fin n → ℝ) :=
  L.orderedShadowVec x ⬝ᵥ y - L.orderedShadowVec x ⬝ᵥ x

lemma disp_sum (L : LPData n m p) (hx : bits x) (hy : bits y) :
    disp L x y = ∑ i ∈ Finset.univ.filter (fun i => y i ≠ x i), L.cStar ^ (i.val+1) := by
  rw [disp,← dotProduct_sub,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases hx i with h|h <;> rcases hy i with g|g <;> simp [orderedShadowVec,h,g]

lemma disp_high (L : LPData n m p) (hx : bits x) (hy : bits y) {q : ℕ} (hi : fIndex x y ≤ q) :
    disp L x y ≤ ssum L.cStar q := by
  rw [disp_sum L hx hy]
  let s := Finset.univ.filter fun i => y i ≠ x i
  have hs : s.image Fin.val ⊆ Finset.range q := by
    intro j hj
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_range.mpr ((idx i (Finset.mem_filter.mp hi').2).trans hi)
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => L.cStar ^ (i+1)) hs
    (fun _ _ _ => pow_nonneg (by linarith [cs L]) _)
  rw [Finset.sum_image Fin.val_injective.injOn] at hh
  exact hh

lemma disp_low (L : LPData n m p) (hx : bits x) (hy : bits y) (hne : y ≠ x) :
    L.cStar ^ fIndex x y ≤ disp L x y := by
  obtain ⟨i,hi,he⟩ := fi_le hne
  rw [disp_sum L hx hy,he]
  exact Finset.single_le_sum (f := fun i : Fin n => L.cStar ^ (i.val+1))
    (fun _ _ => pow_nonneg (by linarith [cs L]) _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

lemma startRun (h01 : L.IsZeroOneLP) (hA : L.IsFeasibleBasis A) :
    ∃ T t₀ P e, L.IsLexRun A T t₀ P e := by
  let v := L.orderedShadowVec (L.vertexOf A)
  have hmax (D) (hd : L.IsFeasibleBasis D) :
      (L.c - L.cStar • v) ⬝ᵥ L.vertexOf D ≤ (L.c - L.cStar • v) ⬝ᵥ L.vertexOf A := by
    by_cases he : L.vertexOf D = L.vertexOf A
    · rw [he]
    have hh := disp_low L (bit h01 hA) (bit h01 hd) he
    have hs : 1 ≤ disp L (L.vertexOf A) (L.vertexOf D) :=
      le_trans (one_le_pow₀ (by linarith [cs L])) hh
    have ha := mul_le_mul_of_nonneg_left hs (show 0 ≤ L.cStar by linarith [cs L])
    change L.cStar * 1 ≤ L.cStar * (v ⬝ᵥ L.vertexOf D - v ⬝ᵥ L.vertexOf A) at ha
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul]
    linarith [obj_bd L (bit h01 hA) (bit h01 hd)]
  obtain ⟨T,P,hp,hb,hf,hr⟩ := phaseOne h01 hA L.cStar (by linarith [cs L]) hmax
  obtain ⟨e,hi,he⟩ := enum hb.1
  refine ⟨T,T,P,e,⟨le_rfl,hp,hA,hf,hr,by intros; omega⟩,hi,he,?_⟩
  intro t ht ht'
  rw [le_antisymm ht' ht]
  exact init_valid hb he

-- The endpoint of a supporting shadow step is optimal on its index prefix.
def peak (L : LPData n m p) (x y : Fin n → ℝ) :=
  ∀ z, z ∈ Set.extremePoints ℝ L.feasibleRegion → fIndex x z ≤ fIndex x y → L.c ⬝ᵥ z ≤ L.c ⬝ᵥ y

lemma peakStart (L : LPData n m p) (x : Fin n → ℝ) : peak L x x := by
  intro z _ hz
  rw [idx0] at hz
  by_cases he : z = x
  · rw [he]
  obtain ⟨i,_,hi⟩ := fi_le he
  omega

lemma peakStep (h01 : L.IsZeroOneLP) (hx : bits x) (hy : bits y) (hu : bits u)
    (hi : fIndex x y < fIndex x u) {a : ℝ} (ha : 0 < a)
    (he : (L.c - a • L.orderedShadowVec x) ⬝ᵥ u = (L.c - a • L.orderedShadowVec x) ⬝ᵥ y)
    (hm : IsMaximizer L.feasibleRegion (L.c - a • L.orderedShadowVec x) y) :
    peak L x u := by
  have hun : u ≠ x := by intro h; rw [h,idx0] at hi; omega
  obtain ⟨i,_,hiu⟩ := fi_le hun
  let q := i.val
  have hiu' : fIndex x u = q+1 := hiu
  rw [hiu'] at hi
  have hys := disp_high L hx hy (q := q) (by omega)
  have hus := disp_low L hx hu hun
  rw [hiu',ss_eq] at hus
  have hsum := ss_nonneg L q
  have hgap : a * ssum L.cStar q < 1 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (cs L))
    have hg : a * ((L.cStar - 2) * ssum L.cStar q + L.cStar) ≤
        a * (disp L x u - disp L x y) :=
      mul_le_mul_of_nonneg_left (by linarith) ha.le
    simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul] at he
    unfold disp at hg
    linarith [obj_bd L hy hu,mul_pos ha (show 0 < L.cStar by linarith [cs L])]
  intro z hz hzi
  have hz' := h01.2.2.1 z hz
  rw [hiu'] at hzi
  have hzs := disp_high L hx hz' hzi
  rw [ss_succ,ss_eq] at hzs
  have hb : a * (disp L x z - disp L x u) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) ha.le) hgap
  have hm' := hm.2 z hz.1
  rw [← he,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at hm'
  unfold disp at hb
  by_contra! hg
  linarith [gap h01 hu hz' hg]

lemma peakAfter (h01 : L.IsZeroOneLP) (hx : bits x) (hp : L.IsPivot B C j l)
    (hr : L.IsReady B (L.orderedShadowVec x)) (hj : L.IsShadowEntering B (L.orderedShadowVec x) j)
    (hy : peak L x (L.vertexOf B)) (hne : L.vertexOf C ≠ L.vertexOf B) :
    fIndex x (L.vertexOf B) < fIndex x (L.vertexOf C) ∧ peak L x (L.vertexOf C) := by
  have hi : fIndex x (L.vertexOf B) < fIndex x (L.vertexOf C) := by
    by_contra! h
    exact (gain hp hne hj.2.1).not_ge (hy _ (vertex (feasible hp)) h)
  obtain ⟨a,ha,he,hh⟩ := support hp.1.1 hr hj
  refine ⟨hi,peakStep h01 hx (bit h01 hp.1) (bit h01 (feasible hp)) hi ha ?_ (objective hp.1 hh)⟩
  apply sub_eq_zero.mp
  rw [diff hp,he,mul_zero]


lemma runStep (h01 : L.IsZeroOneLP) (h : L.IsRun A T t₀ P) {t : ℕ} (ht : t < T)
    (hne : L.vertexOf (P (t+1)) ≠ L.vertexOf (P t)) (hp : peak L (L.vertexOf A) (L.vertexOf (P t))) :
    fIndex (L.vertexOf A) (L.vertexOf (P t)) < fIndex (L.vertexOf A) (L.vertexOf (P (t+1))) ∧
      peak L (L.vertexOf A) (L.vertexOf (P (t+1))) := by
  by_cases hlt : t < t₀
  · obtain ⟨j,l,_,he⟩ := h.2.2.2.1 t hlt
    exact (hne he).elim
  obtain ⟨j,l,hp',hj⟩ := h.2.2.2.2.2 t (not_lt.mp hlt) ht
  exact peakAfter h01 (bit h01 h.2.2.1) hp' (pathReady h (not_lt.mp hlt) ht.le) hj hp hne

lemma runPeak (h01 : L.IsZeroOneLP) (h : L.IsRun A T t₀ P) {t : ℕ} (ht : t ≤ T) :
    peak L (L.vertexOf A) (L.vertexOf (P t)) := by
  induction t with
  | zero => rw [h.2.1]; exact peakStart L _
  | succ t ih =>
    by_cases he : L.vertexOf (P (t+1)) = L.vertexOf (P t)
    · rw [he]; exact ih (by omega)
    exact (runStep h01 h ht he (ih (by omega))).2

lemma runMono (h01 : L.IsZeroOneLP) (h : L.IsRun A T t₀ P) {r t : ℕ} (hr : r ≤ t) (ht : t ≤ T) :
    fIndex (L.vertexOf A) (L.vertexOf (P r)) ≤ fIndex (L.vertexOf A) (L.vertexOf (P t)) := by
  induction t,hr using Nat.le_induction with
  | base => exact le_rfl
  | succ t hr ih =>
    apply (ih (by omega)).trans
    by_cases he : L.vertexOf (P (t+1)) = L.vertexOf (P t)
    · rw [he]
    exact (runStep h01 h ht he (runPeak h01 h (by omega))).1.le

lemma triangular {s : Finset ℕ} {Q : Set (Fin n → ℝ)} (hx : x ∈ Q)
    (u : s → Fin n → ℝ) (hu : ∀ i, u i ∈ Q) (hn : ∀ i, u i ≠ x)
    (hi : ∀ i k : s, i.val < k.val → fIndex x (u i) < fIndex x (u k)) :
    s.card ≤ Module.finrank ℝ (vectorSpan ℝ Q) := by
  classical
  let b : s → vectorSpan ℝ Q := fun i => ⟨u i - x,vsub_mem_vectorSpan ℝ (hu i) hx⟩
  have hl : LinearIndependent ℝ b := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg k
    by_contra h
    let M := Finset.univ.filter fun i : s => g i ≠ 0
    obtain ⟨i,him,hmax⟩ := Finset.exists_max_image M Subtype.val ⟨k,by simp [M,h]⟩
    obtain ⟨j,hj,he⟩ := fi_le (hn i)
    have hh := congrArg (vectorSpan ℝ Q).subtype hg
    rw [map_sum,map_zero] at hh
    have hf := congrFun hh j
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hf
    · change g i * (u i j - x j) = 0 at hf
      exact (Finset.mem_filter.mp him).2 ((mul_eq_zero.mp hf).resolve_right (sub_ne_zero.mpr hj))
    intro t _ ht
    change g t * (u t j - x j) = 0
    by_cases hz : g t = 0
    · rw [hz,zero_mul]
    have hle := hmax t (by simp [M,hz])
    have hlt := hi t i (lt_of_le_of_ne hle (fun e => ht (Subtype.ext e)))
    by_cases hh' : u t j = x j
    · rw [hh',sub_self,mul_zero]
    have := idx j hh'
    omega
  simpa using hl.fintype_card_le_finrank

lemma dimBound (h01 : L.IsZeroOneLP) (h : L.IsRun A T t₀ P) :
    L.nonDegCount P T ≤ Module.finrank ℝ (vectorSpan ℝ L.feasibleRegion) := by
  classical
  let s := (Finset.range T).filter fun t => L.vertexOf (P (t+1)) ≠ L.vertexOf (P t)
  have ht (i : s) : i.val < T := Finset.mem_range.mp (Finset.mem_filter.mp i.property).1
  have hi (i : s) := (runStep h01 h (ht i) (Finset.mem_filter.mp i.property).2
    (runPeak h01 h (ht i).le)).1
  apply triangular (s := s) (vertex h.2.2.1).1 (fun i => L.vertexOf (P (i.val+1)))
    (fun i => (vertex (pathFeas h (ht i))).1)
  · intro i he
    have hh := hi i
    rw [he,idx0] at hh
    omega
  intro i k hik
  exact lt_of_le_of_lt (runMono h01 h (r := i.val+1) hik (ht k).le) (hi k)

end ZS

theorem solution {n m p : ℕ} (L : LPData n m p)
    (hA : L.A.rank = m) (h01 : L.IsZeroOneLP) (B0 : Finset (Fin n ⊕ Fin p))
    (hB0 : L.IsFeasibleBasis B0) :
    ((∃ (T t0 : ℕ) (B : ℕ → Finset (Fin n ⊕ Fin p)) (e : Fin (m + p) → Fin n ⊕ Fin p),
          L.IsLexRun B0 T t0 B e) ∧
        (∀ (T t0 : ℕ) (B : ℕ → Finset (Fin n ⊕ Fin p)) (e : Fin (m + p) → Fin n ⊕ Fin p),
          L.IsLexRun B0 T t0 B e →
            L.IsOptimalBasis (B T) ∨
              ∃ B' : Finset (Fin n ⊕ Fin p),
                L.IsLexRun B0 (T + 1) t0 (fun t => if t ≤ T then B t else B') e) ∧
        ∃ N : ℕ, ∀ (T t0 : ℕ) (B : ℕ → Finset (Fin n ⊕ Fin p))
          (e : Fin (m + p) → Fin n ⊕ Fin p), L.IsLexRun B0 T t0 B e → T ≤ t0 + N) ∧
      (∀ (T t0 : ℕ) (B : ℕ → Finset (Fin n ⊕ Fin p)), L.IsRun B0 T t0 B →
        L.IsOptimalBasis (B T) → IsMaximizer L.feasibleRegion L.c (L.vertexOf (B T))) ∧
      ∀ (T t0 : ℕ) (B : ℕ → Finset (Fin n ⊕ Fin p)), L.IsRun B0 T t0 B →
        L.nonDegCount B T ≤ Module.finrank ℝ (vectorSpan ℝ L.feasibleRegion) := by
  refine ⟨⟨ZS.startRun h01 hB0, fun _ _ _ _ h => ZS.lexExtend h01 h,
    Fintype.card (Finset (Fin n ⊕ Fin p)),fun _ _ _ _ h => ZS.lexCount h⟩,
    fun _ _ _ _ ho => ZS.objective ho.1 ho.2, fun _ _ _ h => ZS.dimBound h01 h⟩
