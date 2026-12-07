-- Prove2me | solution 1 for StreamSubmod.Supplement.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:00:01.962435+00:00
-- url     : https://prove2.me/submissions/b389eb03-5729-456d-8f12-365a52cb33f5

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_d3.hex_1e.Def_StreamSubmod_Supplement_Basic

open StreamSubmod
open StreamSubmod.Supplement

open NonmonotoneSubmod.Shared in
/-- Lemma 23 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, pp.23–24): let
`f : 2^V → ℝ≥0` be a non-negative submodular function, let `p` be a number in the range `[0, 1]` and
let `x, y` be two vectors in `[0, 1]^V` such that `supp(x) ∩ supp(y) = ∅` and `y_e ≤ p` for every
`e ∈ V`. Then, the multilinear extension `F` of `f` obeys `F(x + y) ≥ (1 − p) · F(x)`. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf0 : ∀ S, 0 ≤ f S) (hf : Submodular f) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : E → ℝ) (hx0 : ∀ e, 0 ≤ x e) (hx1 : ∀ e, x e ≤ 1) (hy0 : ∀ e, 0 ≤ y e)
    (hy1 : ∀ e, y e ≤ 1) (hxy : Disjoint (supp x) (supp y)) (hyp : ∀ e, y e ≤ p) :
    (1 - p) * F f x ≤ F f (fun e => x e + y e) := by
      obtain ⟨M, hM⟩ : ∃ M : Finset E → (Finset E → ℝ) → (E → ℝ) → ℝ, ∀ T g v,
          M T g v = ∑ S ∈ T.powerset, g S * ∏ i ∈ T, (if i ∈ S then v i else 1 - v i) :=
        ⟨_, fun _ _ _ => rfl⟩
      have L0 : ∀ (a : E) (T : Finset E), a ∉ T → ∀ (g : Finset E → ℝ) (v : E → ℝ),
          M (insert a T) g v = (1 - v a) * M T g v + v a * M T (fun S => g (insert a S)) v := by
        intro a T ha g v
        rw [hM, hM, hM, Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro S hS
          have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
          rw [Finset.prod_insert ha, if_neg haS]; ring
        · apply Finset.sum_congr rfl
          intro S _
          rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self a S)]
          have : ∏ i ∈ T, (if i ∈ insert a S then v i else 1 - v i)
              = ∏ i ∈ T, (if i ∈ S then v i else 1 - v i) := by
            apply Finset.prod_congr rfl
            intro i hi
            have hia : i ≠ a := fun h => ha (h ▸ hi)
            simp [Finset.mem_insert, hia]
          rw [this]; ring
      have L1 : ∀ (g : Finset E → ℝ) (v : E → ℝ), M ∅ g v = g ∅ := by
        intro g v; rw [hM]; simp
      have L2 : ∀ (T : Finset E) (g1 g2 : Finset E → ℝ) (v : E → ℝ),
          M T (fun S => g1 S - g2 S) v = M T g1 v - M T g2 v := by
        intro T g1 g2 v
        rw [hM, hM, hM, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intros; ring
      have hW : ∀ (T S : Finset E) (v : E → ℝ), (∀ i, 0 ≤ v i) → (∀ i, v i ≤ 1) →
          0 ≤ ∏ i ∈ T, (if i ∈ S then v i else 1 - v i) := by
        intro T S v h0 h1
        apply Finset.prod_nonneg
        intro i _
        split_ifs <;> linarith [h0 i, h1 i]
      have L3 : ∀ (T : Finset E) (g1 g2 : Finset E → ℝ) (v : E → ℝ), (∀ i, 0 ≤ v i) →
          (∀ i, v i ≤ 1) → (∀ S, S ⊆ T → g1 S ≤ g2 S) → M T g1 v ≤ M T g2 v := by
        intro T g1 g2 v h0 h1 h
        rw [hM, hM]
        apply Finset.sum_le_sum
        intro S hS
        exact mul_le_mul_of_nonneg_right (h S (Finset.mem_powerset.1 hS)) (hW T S v h0 h1)
      have LA : ∀ (T : Finset E) (h : Finset E → ℝ),
          (∀ S S', S ⊆ S' → S' ⊆ T → h S' ≤ h S) → ∀ u w : E → ℝ, (∀ i, 0 ≤ u i) →
          (∀ i, u i ≤ w i) → (∀ i, w i ≤ 1) → M T h w ≤ M T h u := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro h _ u w _ _ _; rw [L1, L1]
        | insert a T ha ih =>
          intro h hh u w hu huw hw
          rw [L0 a T ha, L0 a T ha]
          have h1 := ih h (fun S S' hSS' hS'T => hh S S' hSS' (hS'T.trans (Finset.subset_insert a T)))
            u w hu huw hw
          have h2 := ih (fun S => h (insert a S)) (fun S S' hSS' hS'T =>
            hh _ _ (Finset.insert_subset_insert a hSS') (Finset.insert_subset_insert a hS'T))
            u w hu huw hw
          have h3 : M T (fun S => h (insert a S)) u ≤ M T h u :=
            L3 T _ _ u hu (fun i => (huw i).trans (hw i))
              (fun S hS => hh S (insert a S) (Finset.subset_insert a S)
                (Finset.insert_subset_insert a hS))
          have e1 : 0 ≤ 1 - w a := by linarith [hw a]
          have e2 : 0 ≤ w a := le_trans (hu a) (huw a)
          have e3 : 0 ≤ w a - u a := by linarith [huw a]
          nlinarith [mul_le_mul_of_nonneg_left h1 e1, mul_le_mul_of_nonneg_left h2 e2,
            mul_le_mul_of_nonneg_left h3 e3]
      have LB : ∀ (T : Finset E) (g : Finset E → ℝ), Submodular g → ∀ u w m : E → ℝ,
          (∀ i, m i = (1 - p) * u i + p * w i) → (∀ i, 0 ≤ u i) →
          (∀ i, u i ≤ w i) → (∀ i, w i ≤ 1) →
          (1 - p) * M T g u + p * M T g w ≤ M T g m := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro g _ u w m _ _ _ _; rw [L1, L1, L1]; ring_nf; rfl
        | insert a T ha ih =>
          intro g hg u w m hm hu huw hw
          rw [L0 a T ha, L0 a T ha, L0 a T ha]
          have hg' : Submodular (fun S => g (insert a S)) := by
            intro S T'
            have := hg (insert a S) (insert a T')
            rw [← Finset.insert_union_distrib, ← Finset.insert_inter_distrib] at this
            exact this
          have IH0 := ih g hg u w m hm hu huw hw
          have IH1 := ih _ hg' u w m hm hu huw hw
          have mono := LA T (fun S => g (insert a S) - g S) (by
            intro S S' hSS' hS'T
            have hh := hg (insert a S) S'
            have q1 : insert a S ∪ S' = insert a S' := by
              ext z; have := @hSS' z; simp only [Finset.mem_union, Finset.mem_insert]; tauto
            have q2 : insert a S ∩ S' = S := by
              ext z
              have h1 := @hSS' z
              have h2 : z ∈ S' → z ≠ a := fun hz hza => ha (hza ▸ hS'T hz)
              simp only [Finset.mem_inter, Finset.mem_insert]; tauto
            rw [q1, q2] at hh
            show g (insert a S') - g S' ≤ g (insert a S) - g S
            linarith) u w hu huw hw
          rw [L2, L2] at mono
          rw [hm a]
          have e0 : 0 ≤ u a := hu a
          have e1 : 0 ≤ 1 - ((1 - p) * u a + p * w a) := by nlinarith [hw a, huw a]
          have e2 : 0 ≤ (1 - p) * u a + p * w a := by nlinarith [hu a, huw a]
          have e3 : 0 ≤ p * (1 - p) * (w a - u a) :=
            mul_nonneg (mul_nonneg hp0 (by linarith)) (by linarith [huw a])
          nlinarith [mul_le_mul_of_nonneg_left IH0 e1, mul_le_mul_of_nonneg_left IH1 e2,
            mul_le_mul_of_nonneg_left mono e3]
      have hFM : ∀ v, F f v = M Finset.univ f v := by
        intro v; rw [hM, Finset.powerset_univ]; rfl
      by_cases hp : p = 0
      · subst hp
        have : (fun e => x e + y e) = x := by
          funext e; have := hyp e; have := hy0 e; have : y e = 0 := by linarith
          simp [this]
        rw [this]; simp
      · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
        set w : E → ℝ := fun e => x e + y e / p with hwdef
        have hw0 : ∀ e, 0 ≤ w e := fun e => add_nonneg (hx0 e) (div_nonneg (hy0 e) hp0)
        have hxw : ∀ e, x e ≤ w e := fun e => by
          simp only [hwdef]; linarith [div_nonneg (hy0 e) hp0]
        have hw1 : ∀ e, w e ≤ 1 := by
          intro e
          by_cases hye : y e = 0
          · simp only [hwdef, hye, zero_div, add_zero]; exact hx1 e
          · have hyp' : 0 < y e := lt_of_le_of_ne (hy0 e) (Ne.symm hye)
            have hmem : e ∈ supp y := by simp [supp, hyp']
            have hnx : e ∉ supp x := Finset.disjoint_right.mp hxy hmem
            have hx' : x e = 0 := by
              have : ¬ 0 < x e := by simpa [supp] using hnx
              linarith [hx0 e]
            simp only [hwdef, hx', zero_add]
            rw [div_le_one hpos]; exact hyp e
        have hconv : ∀ i, x i + y i = (1 - p) * x i + p * w i := by
          intro i; simp only [hwdef]; field_simp; ring
        have key := LB Finset.univ f hf x w (fun e => x e + y e) hconv hx0 hxw hw1
        have nonneg : 0 ≤ M Finset.univ f w := by
          rw [hM]; apply Finset.sum_nonneg; intro S _
          exact mul_nonneg (hf0 S) (hW _ S w hw0 hw1)
        rw [hFM, hFM]
        nlinarith [mul_nonneg hp0 nonneg]
