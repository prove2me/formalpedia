-- Prove2me | solution 1 for CompetitiveChores.IndivisibleRounding.cycle_elimination
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T16:31:56.13668+00:00
-- url     : https://prove2.me/submissions/a250b016-6017-43b2-8ca3-bc600881a83e

import Definitions.hex_54.hex_44.Def_CompetitiveChores_IndivisibleRounding_Graphs

open Finset CompetitiveChores.RichFamily
open CompetitiveChores.IndivisibleRounding (IsAcyclic)
namespace Unshare
variable {n m : ℕ}
private theorem edgePos (z : Fin n → Fin m → ℝ) (i j) :
    (i,j) ∈ consumptionGraph z ↔ 0 < z i j := by simp [consumptionGraph]

/-- The agent giving up a share differs from the one receiving it, even at the wraparound. -/
private theorem distinct (C : CompetitiveChores.IndivisibleRounding.BPath n m) (hL : 2 ≤ C.L)
    (hc : C.IsSimpleCycle) (k : Fin C.L) : C.agent k.castSucc ≠ C.agent k.succ := by
  intro h
  by_cases hk : k.val + 1 < C.L
  · let k' : Fin C.L := ⟨k.val+1,hk⟩
    have he : k'.castSucc = k.succ := Fin.ext rfl
    have eq := hc.2.1 (a₁ := k) (a₂ := k') (h.trans (congrArg C.agent he.symm))
    have := congrArg Fin.val eq; dsimp [k'] at this; omega
  · let k' : Fin C.L := ⟨0,by omega⟩
    have hl : k.succ = Fin.last C.L := Fin.ext (by simp; omega)
    have hz : k'.castSucc = 0 := Fin.ext rfl
    have eq := hc.2.1 (a₁ := k) (a₂ := k') (h.trans ((congrArg C.agent hl).trans (hc.1.trans (congrArg C.agent hz.symm))))
    have := congrArg Fin.val eq; dsimp [k'] at this; omega

private theorem step (w : Fin n → Fin m → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (bad : ¬ IsAcyclic (consumptionGraph w)) :
    ∃ y : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ y i j) ∧ consumptionGraph y ⊂ consumptionGraph w ∧
      (∀ i, ∑ j, y i j = ∑ j, w i j) ∧ (∀ j, ∑ i, y i j = ∑ i, w i j) := by
  classical
  obtain ⟨C,hL,hc,hedge⟩ := not_not.mp bad
  let A (k : Fin C.L) := C.agent k.castSucc
  let B (k : Fin C.L) := C.agent k.succ
  let J := C.chore
  have adjA (k) : 0 < w (A k) (J k) := (edgePos ..).1 (hedge k).1
  have adjB (k) : 0 < w (B k) (J k) := (edgePos ..).1 (hedge k).2
  obtain ⟨r,_,hr⟩ := exists_min_image (univ : Finset (Fin C.L)) (fun k => w (A k) (J k)) ⟨⟨0,by omega⟩,mem_univ _⟩
  let t := w (A r) (J r)
  have ht : 0 < t := adjA r
  have htmin (k) : t ≤ w (A k) (J k) := hr k (mem_univ _)
  let d (k : Fin C.L) (i : Fin n) := (if B k = i then t else 0) - (if A k = i then t else 0)
  let change (i : Fin n) (j : Fin m) := ∑ k, if J k = j then d k i else 0
  let y i j := w i j + change i j
  have on (i k) : change i (J k) = d k i := by simp [change,J,hc.2.2.eq_iff]
  have off (i j) (h : ∀ k, J k ≠ j) : change i j = 0 := by simp [change,h]
  have yn (i j) : 0 ≤ y i j := by
    by_cases ha : ∃ k, J k = j
    · obtain ⟨k,rfl⟩ := ha; simp only [y,on,d]; have hm := htmin k; have hn := hw i (J k); split_ifs <;> grind
    · push Not at ha; simp [y,off i j ha,hw]
  have sub : consumptionGraph y ⊆ consumptionGraph w := by
    rintro ⟨i,j⟩ h; rw [edgePos] at h ⊢
    by_cases ha : ∃ k, J k = j
    · obtain ⟨k,rfl⟩ := ha
      by_cases hB : B k = i
      · simpa [← hB] using adjB k
      by_cases hA : A k = i
      · simpa [← hA] using adjA k
      simpa [y,on,d,hB,hA] using h
    · push Not at ha; simpa [y,off i j ha] using h
  have kill : y (A r) (J r) = 0 := by simp [y,on,d,(distinct C hL hc r).symm,t,A,B]
  refine ⟨y,yn,Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩,?_,?_⟩
  · intro he
    have hy : (A r,J r) ∈ consumptionGraph y := by rw [he]; exact (edgePos ..).2 ht
    simp [edgePos,kill] at hy
  · intro i; simp only [y,sum_add_distrib,change]; rw [sum_comm (f := fun j k => if J k = j then d k i else 0)]
    simp only [sum_ite_eq, mem_univ, if_true, d, sum_sub_distrib]
    let g (a : Fin (C.L+1)) := if C.agent a = i then t else 0
    have h := Fin.sum_univ_succ g; have h' := Fin.sum_univ_castSucc g
    have he : g (Fin.last C.L) = g 0 := by dsimp only [g]; rw [show C.agent (Fin.last C.L) = C.agent 0 from hc.1]
    change (∑ j, w i j) + ((∑ k : Fin C.L, g k.succ) - ∑ k : Fin C.L, g k.castSucc) = _
    linarith
  · intro j; simp only [y,sum_add_distrib,change]; rw [sum_comm (f := fun i k => if J k = j then d k i else 0)]
    have hd (k : Fin C.L) : ∑ i, (if J k = j then d k i else 0) = 0 := by
      by_cases h : J k = j <;> simp [h,d,sum_sub_distrib]
    simp [hd]

private theorem forest (w : Fin n → Fin m → ℝ) (hw : ∀ i j, 0 ≤ w i j) :
    ∃ y : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ y i j) ∧ consumptionGraph y ⊆ consumptionGraph w ∧
    (∀ i, ∑ j, y i j = ∑ j, w i j) ∧ (∀ j, ∑ i, y i j = ∑ i, w i j) ∧ IsAcyclic (consumptionGraph y) := by
  classical
  by_cases h : IsAcyclic (consumptionGraph w)
  · exact ⟨w,hw,Subset.rfl,fun _ => rfl,fun _ => rfl,h⟩
  obtain ⟨x,hx,hs,hr,hc⟩ := step w hw h
  obtain ⟨y,hy,sub,rr,cc,f⟩ := forest x hx
  exact ⟨y,hy,sub.trans hs.1,fun i => (rr i).trans (hr i),fun j => (cc j).trans (hc j),f⟩
termination_by (consumptionGraph w).card
decreasing_by exact card_lt_card hs
end Unshare

namespace Unshare
variable {n m : ℕ}
private theorem posEntry {v : Fin n → Fin m → ℝ} {b : Fin n → ℝ} {z : Fin n → Fin m → ℝ}
    {p : Fin m → ℝ} (hc : IsCompetitiveWith v b z p) (hb : ∀ i, b i < 0) (i : Fin n) : ∃ j, 0 < z i j := by
  by_contra! h
  have eq (j) := le_antisymm (h j) (hc.1.1 i j)
  have := (hc.2.2 i).1; simp [bundlePrice,eq] at this; linarith [hb i]

private theorem supportPrices (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0) (b : Fin n → ℝ)
    (hb : ∀ i, b i < 0) (z : Fin n → Fin m → ℝ) (p : Fin m → ℝ) (hc : IsCompetitiveWith v b z p) :
    ∃ τ : Fin n → ℝ, (∀ i, 0 < τ i) ∧ ∀ i j, 0 < z i j → τ i * v i j = p j := by
  classical
  let u := utilityProfile v z
  have hu (i) : u i < 0 := by
    obtain ⟨j,hj⟩ := posEntry hc hb i
    exact sum_neg' (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hv i k).le (hc.1.1 i k)) ⟨j,mem_univ _,mul_neg_of_neg_of_pos (hv i j) hj⟩
  let τ i := b i / u i
  have upper (i j) : τ i * v i j ≤ p j := by
    let x (k : Fin m) := if j = k then b i / p j else 0
    have hn (k) : 0 ≤ x k := by dsimp [x]; split_ifs; exact (div_pos_of_neg_of_neg (hb i) (hc.2.1 j)).le; rfl
    have price : bundlePrice p x = b i := by simp [bundlePrice,x,mul_ite]; field_simp [(hc.2.1 j).ne]
    have opt := (hc.2.2 i).2 x hn price.le
    change bundleUtility v i x ≤ u i at opt
    simp [bundleUtility,x,mul_ite] at opt
    have h : v i j * b i / p j ≤ u i := by simpa [mul_div_assoc] using opt
    have hh := (div_le_iff_of_neg (hc.2.1 j)).mp h
    have hh' : b i * v i j / u i ≤ p j := (div_le_iff_of_neg (hu i)).mpr (by linarith)
    simpa [τ,div_mul_eq_mul_div] using hh'
  refine ⟨τ,fun i => div_pos_of_neg_of_neg (hb i) (hu i),?_⟩; intro i j he
  have gap (k) : 0 ≤ (p k - τ i * v i k) * z i k := mul_nonneg (sub_nonneg.mpr (upper i k)) (hc.1.1 i k)
  have ident : ∑ k, (p k - τ i * v i k) * z i k = bundlePrice p (z i) - b i := by
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,bundlePrice]
    change _ - τ i * u i = _; rw [show τ i * u i = b i from div_mul_cancel₀ _ (hu i).ne]
  have zero := le_antisymm (((single_le_sum (fun k _ => gap k) (mem_univ j)).trans_eq ident).trans (sub_nonpos.mpr (hc.2.2 i).1)) (gap j)
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right he.ne')
  exact eq.symm

end Unshare

open Unshare in
theorem solution {n m : ℕ} (v : Fin n → Fin m → ℝ) (hv : ∀ i j, v i j < 0)
    (b : Fin n → ℝ) (hb : ∀ i, b i < 0) (z : Fin n → Fin m → ℝ) (p : Fin m → ℝ)
    (hz : IsCompetitiveWith v b z p) :
    ∃ z' : Fin n → Fin m → ℝ, IsFeasible z' ∧ utilityProfile v z' = utilityProfile v z ∧
      IsAcyclic (consumptionGraph z') ∧ IsCompetitiveWith v b z' p := by
  classical
  obtain ⟨τ,hτ,htight⟩ := supportPrices v hv b hb z p hz
  let q (j) := -p j
  have pos (j) : 0 < q j := neg_pos.mpr (hz.2.1 j)
  let w i j := q j * z i j
  obtain ⟨y,hn,sub,rows,cols,acyc⟩ := forest w (fun i j => mul_nonneg (pos j).le (hz.1.1 i j))
  let z' i j := y i j / q j
  have nz (i j) : 0 ≤ z' i j := div_nonneg (hn i j) (pos j).le
  have feasible : IsFeasible z' := by
    refine ⟨nz,fun j => ?_⟩; simp only [z',← sum_div,cols,w,← mul_sum,hz.1.2 j,mul_one,div_self (pos j).ne']
  have graph : consumptionGraph z' = consumptionGraph y := by
    ext ⟨i,j⟩; simp only [edgePos,z',div_pos_iff_of_pos_right (pos j)]
  have incl : consumptionGraph z' ⊆ consumptionGraph z := by
    rw [graph]; intro ⟨i,j⟩ h; have h' := (edgePos ..).1 (sub h)
    exact (edgePos ..).2 ((mul_pos_iff_of_pos_left (pos j)).1 h')
  have price (i) : bundlePrice p (z' i) = bundlePrice p (z i) := by
    have t₁ (j) : p j * z' i j = -y i j := by dsimp [z',q]; field_simp [(hz.2.1 j).ne]
    have t₂ (j) : p j * z i j = -w i j := by simp [w,q]
    simp only [bundlePrice,t₁,t₂,sum_neg_distrib,rows]
  have equalPrice (x : Fin n → Fin m → ℝ) (nn : ∀ i j, 0 ≤ x i j) (h : consumptionGraph x ⊆ consumptionGraph z) (i) :
      τ i * bundleUtility v i (x i) = bundlePrice p (x i) := by
    simp only [bundleUtility,bundlePrice,mul_sum,← mul_assoc]; apply sum_congr rfl; intro j _
    by_cases hp : 0 < x i j
    · rw [htight i j ((edgePos ..).1 (h ((edgePos ..).2 hp)))]
    · simp [le_antisymm (le_of_not_gt hp) (nn i j)]
  have util (i) : bundleUtility v i (z' i) = bundleUtility v i (z i) := by
    apply mul_left_cancel₀ (hτ i).ne'
    rw [equalPrice z' nz incl, equalPrice z hz.1.1 Subset.rfl, price]
  refine ⟨z',feasible,funext util,graph.symm ▸ acyc,feasible,hz.2.1,fun i => ⟨?_,?_⟩⟩
  · rw [price]; exact (hz.2.2 i).1
  · rw [util]; exact (hz.2.2 i).2
