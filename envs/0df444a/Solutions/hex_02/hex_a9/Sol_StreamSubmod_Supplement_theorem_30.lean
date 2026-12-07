-- Prove2me | solution 1 for StreamSubmod.Supplement.theorem_30
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:02:01.789469+00:00
-- url     : https://prove2.me/submissions/398d1b6d-dbd3-45b2-bbb6-2c8a06a223f9

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_e5.hex_f2.Def_StreamSubmod_optVal
import Definitions.hex_4c.hex_5e.Def_StreamSubmod_IsStream
import Definitions.hex_c9.hex_fd.Def_StreamSubmod_IsApproxOffline
import Definitions.hex_d3.hex_1e.Def_StreamSubmod_Supplement_Basic
import Definitions.hex_8d.hex_bf.Def_StreamSubmod_Supplement_IsRounding
import Definitions.hex_17.hex_19.Def_StreamSubmod_Supplement_Algorithm3

open StreamSubmod
open StreamSubmod.Supplement

open NonmonotoneSubmod.Shared StreamSubmod in
/-- Theorem 30 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.27): for every constant
`ε ∈ (0, 1]`, there exists a semi-streaming algorithm that assumes access to an estimate `τ` of
`f(OPT)` obeying `(1 − ε/8) · f(OPT) ≤ τ ≤ f(OPT)` and provides `(α/(1+α) − ε)`-approximation for
the problem of maximizing a non-negative submodular function subject to cardinality constraint. This
algorithm stores at most `O(kε⁻¹)` elements. Stated for the algorithm of the proof (p.27):
Algorithm 3 with `p = ε/2` and `c = α(1 − p)/(α + 1)`.

**Formalization Note.** OfflineAlg is an `α`-approximation with seeds `ω` of probability `μ ω`
(`IsApproxOffline`), and line 4's rounding is any procedure `R` with seeds `ω'` of probability
`ν ω'` satisfying `IsRounding`. The output is the better of `S₁ = R ω' x̂` and
`S₂ = Off ω (supp x̂)`, with independent seeds; the expectation is
`Σ_ω Σ_ω' μ(ω) ν(ω') f(output)`. The stored elements after a prefix `L` of the stream are those of
`supp(x)` for `x = alg3Run f k p c τ L` (proof of Observation 21, p.23), the empty prefix
included. The constant `C` of `O(·)` is universal: it is chosen before the ground set, `f`, `k`,
`α`, `ε` and `τ`. -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : Type) [Fintype E] [DecidableEq E] (f : Finset E → ℝ), (∀ S, 0 ≤ f S) →
      Submodular f →
      ∀ k : ℕ, 1 ≤ k → ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∀ (Ω : Type) [Fintype Ω] (μ : Ω → ℝ) (Off : Ω → Finset E → Finset E),
      IsApproxOffline f k α μ Off →
      ∀ (Ω' : Type) [Fintype Ω'] (ν : Ω' → ℝ) (R : Ω' → (E → ℝ) → Finset E),
      IsRounding f k ν R →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ τ : ℝ, (1 - ε / 8) * optVal f k ≤ τ → τ ≤ optVal f k →
      ∀ σ : List E, IsStream σ →
      let p := ε / 2
      let c := α * (1 - p) / (α + 1)
      (∀ ω ω', (alg3Out f k p c τ Off R σ ω ω').card ≤ k) ∧
      (α / (1 + α) - ε) * optVal f k ≤
        ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω') ∧
      (∀ L, L <+: σ → ((supp (alg3Run f k p c τ L)).card : ℝ) ≤ C * (k : ℝ) * ε⁻¹) := by
        refine ⟨4, by norm_num, ?_⟩
        intro E _ _ f hf0 hf
        have LBF : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ u w : E → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ w i) →
            (∀ i, w i ≤ 1) →
            (1 - p) * F f u + p * F f w ≤ F f (fun i => (1 - p) * u i + p * w i) := by
          intro p hp0 hp1 u w hu huw hw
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
              linarith [mul_le_mul_of_nonneg_left h1 e1, mul_le_mul_of_nonneg_left h2 e2,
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
              have e1 : 0 ≤ 1 - ((1 - p) * u a + p * w a) := by have := mul_le_mul_of_nonneg_left (huw a) (sub_nonneg.2 hp1); linarith [hw a]
              have e2 : 0 ≤ (1 - p) * u a + p * w a :=
                add_nonneg (mul_nonneg (sub_nonneg.2 hp1) (hu a)) (mul_nonneg hp0 ((hu a).trans (huw a)))
              have e3 : 0 ≤ p * (1 - p) * (w a - u a) :=
                mul_nonneg (mul_nonneg hp0 (by linarith)) (by linarith [huw a])
              linarith [mul_le_mul_of_nonneg_left IH0 e1, mul_le_mul_of_nonneg_left IH1 e2,
                mul_le_mul_of_nonneg_left mono e3]
          have hFM : ∀ v, F f v = M Finset.univ f v := by
            intro v; rw [hM, Finset.powerset_univ]; rfl
          rw [hFM, hFM, hFM]
          exact LB Finset.univ f hf u w _ (fun i => rfl) hu huw hw
        have Fnn : ∀ v : E → ℝ, (∀ i, 0 ≤ v i) → (∀ i, v i ≤ 1) → 0 ≤ F f v := by
          intro v h0 h1
          unfold F
          refine Finset.sum_nonneg fun S _ => mul_nonneg (hf0 S) (Finset.prod_nonneg fun i _ => ?_)
          split_ifs
          · exact h0 i
          · linarith [h1 i]
        have hFind : ∀ A : Finset E, F f (ind A) = f A := by
          intro A; unfold F
          rw [Finset.sum_eq_single A]
          · have : ∏ i, (if i ∈ A then ind A i else 1 - ind A i) = 1 :=
              Finset.prod_eq_one (fun i _ => by
                by_cases h : i ∈ A
                · rw [if_pos h]; simp only [ind, if_pos h]
                · rw [if_neg h]; simp only [ind, if_neg h, sub_zero])
            rw [this, mul_one]
          · intro S _ hSA
            apply mul_eq_zero_of_right
            obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ A) := by
              by_contra h; push_neg at h; exact hSA (Finset.ext h)
            apply Finset.prod_eq_zero (Finset.mem_univ i)
            by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ A
            · exact absurd ⟨fun _ => h2, fun _ => h1⟩ hi
            · rw [if_pos h1]; simp only [ind, if_neg h2]
            · rw [if_neg h1]; simp only [ind, if_pos h2, sub_self]
            · exact absurd ⟨fun h => absurd h h1, fun h => absurd h h2⟩ hi
          · intro h; exact absurd (Finset.mem_univ A) h
        have L23 : ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (x y : E → ℝ), (∀ e, 0 ≤ x e) → (∀ e, x e ≤ 1) →
            (∀ e, 0 ≤ y e) → (∀ e, y e ≤ 1) → Disjoint (supp x) (supp y) → (∀ e, y e ≤ p) →
            (1 - p) * F f x ≤ F f (fun e => x e + y e) := by
          intro p hp0 hp1 x y hx0 hx1 hy0 hy1 hxy hyp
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
            have key := LBF p hp0 hp1 x w hx0 hxw hw1
            have hfun : (fun i => (1 - p) * x i + p * w i) = (fun e => x e + y e) :=
              funext fun i => (hconv i).symm
            rw [hfun] at key
            have nonneg : 0 ≤ F f w := Fnn w hw0 hw1
            linarith [mul_nonneg hp0 nonneg]
        intro k hk α hα0 hα1 Ω _ μ Off hOff Ω' _ ν R hR ε hε0 hε1 τ hτl hτ1 σ hσ p c
        have hpdef : p = ε / 2 := rfl
        have hcdef : c = α * (1 - p) / (α + 1) := rfl
        clear_value p c
        have hp0 : 0 < p := by rw [hpdef]; linarith
        have hp1 : p < 1 := by rw [hpdef]; linarith
        have hc : 0 < c := by
          rw [hcdef]; apply div_pos _ (by linarith); exact mul_pos hα0 (by linarith)
        have hc' : c * (α + 1) = α * (1 - p) := by
          rw [hcdef]; field_simp
        obtain ⟨O, hOmem, hOopt'⟩ := Finset.exists_mem_eq_sup'
          (⟨∅, by simp⟩ : (Finset.univ.filter fun S : Finset E => S.card ≤ k).Nonempty) f
        have hOopt : f O = optVal f k := by rw [optVal, hOopt']
        have hOk : O.card ≤ k := by simpa using hOmem
        have hτ0 : 0 ≤ τ := by
          have := hf0 O
          have : 0 ≤ (1 - ε / 8) * optVal f k := mul_nonneg (by linarith) (by rw [← hOopt]; exact hf0 O)
          linarith
        have L20 : let xh := alg3Run f k p c τ σ
            (l1 xh < (k : ℝ) → ∀ e ∈ supp xh, xh e = p) ∧
            (¬ l1 xh < (k : ℝ) → l1 xh = (k : ℝ) ∧ ∃ e₀ : E, ∀ e ∈ supp xh, e ≠ e₀ → xh e = p) := by
          clear L23 LBF hFind Fnn hα0 hα1 hOff hR hε0 hε1 hτl hpdef hcdef hc' hOmem hOopt'
          intro xh
          let Inv : (E → ℝ) → Prop := fun x => l1 x ≤ (k : ℝ) ∧
            ∃ e₀ : Option E, ∀ i, (some i ≠ e₀ ∨ l1 x < (k : ℝ)) → x i = 0 ∨ x i = p
          have hl1 : ∀ (x : E → ℝ) (a : E) (m : ℝ),
              l1 (fun i => x i + m * ind {a} i) = l1 x + m := by
            intro x a m
            simp [l1, ind, Finset.sum_add_distrib]
          have step : ∀ (x : E → ℝ) (a : E), Inv x → x a = 0 → Inv (alg3Step f k p c τ x a) := by
            intro x a hI hxa
            obtain ⟨hle, e₀, he₀⟩ := hI
            unfold alg3Step
            split_ifs with hcond
            · rcases lt_or_eq_of_le hle with hlt | heq
              · refine ⟨?_, some a, ?_⟩
                · rw [hl1]; have := min_le_right p ((k:ℝ) - l1 x); linarith
                · intro i hi
                  by_cases hia : i = a
                  · subst hia
                    rcases hi with hi | hi
                    · exact absurd rfl hi
                    · rw [hl1] at hi
                      right
                      simp only [ind, Finset.mem_singleton, if_true, hxa, mul_one, zero_add]
                      rcases min_choice p ((k:ℝ) - l1 x) with h | h
                      · exact h
                      · rw [h] at hi; linarith
                  · simp only [ind, Finset.mem_singleton, hia, if_false, mul_zero, add_zero]
                    exact he₀ i (Or.inr hlt)
              · have hm : min p ((k:ℝ) - l1 x) = 0 := by rw [heq, sub_self]; exact min_eq_right hp0.le
                have hx : (fun i => x i + min p ((k:ℝ) - l1 x) * ind {a} i) = x := by
                  funext i; rw [hm]; ring
                rw [hx]; exact ⟨hle, e₀, he₀⟩
            · exact ⟨hle, e₀, he₀⟩
          have main : ∀ (L : List E) (x : E → ℝ), L.Nodup → (∀ i ∈ L, x i = 0) → Inv x →
              Inv (L.foldl (alg3Step f k p c τ) x) := by
            intro L
            induction L with
            | nil => intro x _ _ h; exact h
            | cons a L ih =>
              intro x hnd hz hI
              rw [List.foldl_cons]
              rw [List.nodup_cons] at hnd
              apply ih _ hnd.2
              · intro i hi
                have hia : i ≠ a := fun h => hnd.1 (h ▸ hi)
                unfold alg3Step
                split_ifs
                · simp only [ind, Finset.mem_singleton, hia, if_false, mul_zero, add_zero]
                  exact hz i (List.mem_cons_of_mem a hi)
                · exact hz i (List.mem_cons_of_mem a hi)
              · exact step x a hI (hz a List.mem_cons_self)
          have h0 : Inv (fun _ => (0:ℝ)) := by
            refine ⟨?_, none, fun i _ => Or.inl rfl⟩
            simp [l1]
          have hfin := main σ _ hσ.1 (fun _ _ => rfl) h0
          change Inv xh at hfin
          obtain ⟨hle, e₀, he₀⟩ := hfin
          refine ⟨?_, ?_⟩
          · intro hlt e he
            have hpos : 0 < xh e := (Finset.mem_filter.mp he).2
            rcases he₀ e (Or.inr hlt) with h | h
            · rw [h] at hpos; exact absurd hpos (lt_irrefl 0)
            · exact h
          · intro hnlt
            have heq : l1 xh = (k:ℝ) := le_antisymm hle (not_lt.mp hnlt)
            refine ⟨heq, ?_⟩
            have hne : Nonempty E := by
              by_contra hE
              rw [not_nonempty_iff] at hE
              have : l1 xh = 0 := by simp [l1]
              have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
              linarith
            obtain ⟨d⟩ := hne
            refine ⟨e₀.getD d, ?_⟩
            intro e he hne'
            have hpos : 0 < xh e := (Finset.mem_filter.mp he).2
            have hsome : some e ≠ e₀ := by
              intro h; apply hne'; rw [← h]; rfl
            rcases he₀ e (Or.inl hsome) with h | h
            · rw [h] at hpos; exact absurd hpos (lt_irrefl 0)
            · exact h
        have L21 : ∀ L : List E, ((supp (alg3Run f k p c τ L)).card : ℝ) ≤ 2 * (k : ℝ) / p := by
          clear L23 LBF hFind Fnn hα0 hα1 hOff hR hε0 hε1 hτl hpdef hcdef hc' hOmem hOopt'
          intro L
          have hp : 0 < p := hp0
          have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
          let P : (E → ℝ) → Prop := fun x => l1 x ≤ k ∧ ((supp x).card : ℝ) * p ≤ l1 x + p ∧
            (l1 x < k → ((supp x).card : ℝ) * p ≤ l1 x)
          have step : ∀ x e, P x → P (alg3Step f k p c τ x e) := by
            intro x e ⟨h1, h2, h3⟩
            unfold alg3Step
            split_ifs with hc
            swap
            · exact ⟨h1, h2, h3⟩
            · set δ := min p ((k:ℝ) - l1 x) with hδ
              have hδp : δ ≤ p := min_le_left _ _
              have hδk : δ ≤ (k:ℝ) - l1 x := min_le_right _ _
              have hδ0 : 0 ≤ δ := le_min hp.le (by linarith)
              have hl1 : l1 (fun i => x i + δ * ind {e} i) = l1 x + δ := by
                unfold l1
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                simp [ind]
              rcases hδ0.eq_or_lt with h0 | h0
              · have : (fun i => x i + δ * ind {e} i) = x := by
                  funext i; rw [← h0]; ring
                rw [this]; exact ⟨h1, h2, h3⟩
              · have hsub : supp (fun i => x i + δ * ind {e} i) ⊆ insert e (supp x) := by
                  intro i hi
                  simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hi ⊢
                  by_cases hie : i = e
                  · exact Or.inl hie
                  · right; simpa [ind, hie] using hi
                have hcard : ((supp (fun i => x i + δ * ind {e} i)).card : ℝ) ≤ (supp x).card + 1 := by
                  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
                  exact_mod_cast this
                have hlt : l1 x < k := by linarith
                have h3' := h3 hlt
                show _ ∧ _ ∧ _
                rw [hl1]
                refine ⟨by linarith, by linarith [mul_le_mul_of_nonneg_right hcard hp.le, h3', hδ0], ?_⟩
                intro hlt2
                have : δ = p := by
                  rcases min_cases p ((k:ℝ) - l1 x) with h | h
                  · rw [hδ]; exact h.1
                  · exfalso; rw [hδ, h.1] at hlt2; linarith
                linarith [mul_le_mul_of_nonneg_right hcard hp.le, h3', this]
          have hall : ∀ (L : List E) x, P x → P (L.foldl (alg3Step f k p c τ) x) := by
            intro L
            induction L with
            | nil => intro x hx; exact hx
            | cons a t ih => intro x hx; exact ih _ (step x a hx)
          have h0 : P (fun _ => 0) := by
            have hs : supp (E := E) (fun _ => 0) = ∅ := by simp [supp]
            have hl : l1 (E := E) (fun _ => 0) = 0 := by simp [l1]
            refine ⟨?_, ?_, ?_⟩ <;> simp only [hs, hl] <;> intros <;> simp <;> linarith
          obtain ⟨h1, h2, _⟩ := hall L _ h0
          show ((supp (L.foldl (alg3Step f k p c τ) (fun _ => 0))).card : ℝ) ≤ 2 * (k:ℝ) / p
          rw [le_div_iff₀ hp]
          linarith [h1, h2, hp1, hk']
        have L22 : let xh := alg3Run f k p c τ σ
            l1 xh = (k : ℝ) → c * τ ≤ F f xh := by
          clear L23 LBF hFind Fnn hα0 hα1 hOff hR hε0 hε1 hτl hpdef hcdef hc' hOmem hOopt'
          intro xh hl1
          have key : ∀ (x : E → ℝ) (e : E) (t : ℝ), F f (Function.update x e t)
              = t * F f (Function.update x e 1) + (1 - t) * F f (Function.update x e 0) := by
            intro x e t
            unfold F
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Fintype.prod_eq_mul_prod_compl e, Fintype.prod_eq_mul_prod_compl e,
              Fintype.prod_eq_mul_prod_compl e]
            have hc : ∀ s : ℝ, ∏ i ∈ ({e}ᶜ : Finset E), (if i ∈ S then Function.update x e s i
                else 1 - Function.update x e s i)
                = ∏ i ∈ ({e}ᶜ : Finset E), (if i ∈ S then x i else 1 - x i) := by
              intro s
              refine Finset.prod_congr rfl fun i hi => ?_
              have : i ≠ e := by simpa using hi
              simp [Function.update_of_ne this]
            rw [hc, hc, hc]
            simp only [Function.update_self]
            split_ifs <;> ring
          have hpd : ∀ (x : E → ℝ) (e : E), (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
              partialDeriv f x e = F f (Function.update x e 1) - F f (Function.update x e 0) := by
            intro x e hx
            unfold partialDeriv
            congr 2
            · funext i
              by_cases h : i = e
              · subst h; simp [ind, (hx i).2]
              · simp [ind, h, Function.update_of_ne h, (hx i).1]
            · funext i
              by_cases h : i = e
              · subst h; simp [ind, (hx i).1]
              · simp [ind, h, Function.update_of_ne h, (hx i).2]
          have hstep : ∀ (x : E → ℝ) (e : E) (δ : ℝ), F f (fun i => x i + δ * ind {e} i)
              = F f x + δ * (F f (Function.update x e 1) - F f (Function.update x e 0)) := by
            intro x e δ
            have h1 : (fun i => x i + δ * ind {e} i) = Function.update x e (x e + δ) := by
              funext i
              by_cases h : i = e
              · subst h; simp [ind]
              · simp [ind, h, Function.update_of_ne h]
            have h2 : x = Function.update x e (x e) := by simp
            rw [h1, key]
            conv_rhs => rw [h2, key, ← h2]

            ring
          have hl1step : ∀ (x : E → ℝ) (e : E) (δ : ℝ), l1 (fun i => x i + δ * ind {e} i) = l1 x + δ := by
            intro x e δ
            unfold l1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [ind]
          have inv : ∀ L : List E, L.Nodup → ∀ x : E → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
              (∀ i ∈ L, x i = 0) → l1 x ≤ k →
              F f x - c * τ / k * l1 x ≤ F f (L.foldl (alg3Step f k p c τ) x)
                - c * τ / k * l1 (L.foldl (alg3Step f k p c τ) x) := by
            intro L
            induction L with
            | nil => intro _ x _ _ _; simp
            | cons a L ih =>
              intro hnd x hx h0 hl
              rw [List.nodup_cons] at hnd
              rw [List.foldl_cons]
              unfold alg3Step
              split_ifs with h
              · set δ := min p ((k : ℝ) - l1 x) with hδ
                have hδ0 : 0 ≤ δ := le_min hp0.le (sub_nonneg.2 hl)
                have hδp : δ ≤ p := min_le_left _ _
                have hδk : δ ≤ (k : ℝ) - l1 x := min_le_right _ _
                have hxa : x a = 0 := h0 a (by simp)
                refine le_trans ?_ (ih hnd.2 _ ?_ ?_ ?_)
                · rw [hstep, hl1step]
                  rw [hpd x a hx] at h
                  have := mul_le_mul_of_nonneg_left h hδ0
                  linarith
                · intro i
                  by_cases hi : i = a
                  · subst hi; simp [ind, hxa]; constructor <;> linarith
                  · simp [ind, hi, hx i]
                · intro i hi
                  have : i ≠ a := fun h' => hnd.1 (h' ▸ hi)
                  simp [ind, this, h0 i (by simp [hi])]
                · rw [hl1step]; linarith
              · exact ih hnd.2 x hx (fun i hi => h0 i (by simp [hi])) hl
          have hmain := inv σ hσ.1 (fun _ => 0) (fun i => by simp) (fun i _ => rfl) (by simp [l1])
          have hF0 : 0 ≤ F f (fun _ => 0) := by
            unfold F
            refine Finset.sum_nonneg fun S _ => mul_nonneg (hf0 S) (Finset.prod_nonneg fun i _ => ?_)
            split_ifs <;> norm_num
          have hl0 : l1 (fun _ : E => (0:ℝ)) = 0 := by simp [l1]
          change F f (fun _ => 0) - c * τ / k * l1 (fun _ : E => (0:ℝ)) ≤ F f xh - c * τ / k * l1 xh at hmain
          rw [hl0, hl1] at hmain
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          rw [div_mul_cancel₀ _ hk0] at hmain
          linarith

        have L25 : let xh := alg3Run f k p c τ σ
            let b : ℝ := ((O \ supp xh).card : ℝ) / (k : ℝ)
            (∀ i, 0 ≤ xh i ∧ xh i ≤ 1) ∧ l1 xh ≤ k ∧
            (l1 xh < (k : ℝ) → ∀ w : E → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) → (∀ i, xh i ≤ w i) →
            (∀ e ∈ O \ supp xh, w e = 0) →
            F f (fun i => w i + ind (O \ supp xh) i) ≤ F f w + b * c * τ) := by
          clear L23 LBF hFind Fnn hα0 hα1 hOff hR hε0 hε1 hτl hpdef hcdef hc' hOmem hOopt' L20 L21 L22
          intro xh b
          have decomp : ∀ (g : Finset E → ℝ) (z : E → ℝ) (j : E),
              F g z = ∑ T ∈ (Finset.univ.erase j).powerset,
                ((1 - z j) * g T + z j * g (insert j T)) *
                  ∏ i ∈ Finset.univ.erase j, (if i ∈ T then z i else 1 - z i) := by
            intro g z j
            unfold F
            have hU : (Finset.univ : Finset (Finset E)) = (insert j (Finset.univ.erase j)).powerset := by
              rw [Finset.insert_erase (Finset.mem_univ j), Finset.powerset_univ]
            rw [hU, Finset.sum_powerset_insert (Finset.notMem_erase j _), ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro T hT
            rw [Finset.mem_powerset] at hT
            have hjT : j ∉ T := fun h => by simpa using hT h
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase Finset.univ (fun i => if i ∈ insert j T then z i else 1 - z i)
                (Finset.mem_univ j)]
            have hP : ∏ i ∈ Finset.univ.erase j, (if i ∈ insert j T then z i else 1 - z i)
                = ∏ i ∈ Finset.univ.erase j, (if i ∈ T then z i else 1 - z i) := by
              apply Finset.prod_congr rfl
              intro i hi
              have : i ≠ j := Finset.ne_of_mem_erase hi
              simp [Finset.mem_insert, this]
            rw [hP]
            simp only [hjT, if_false, Finset.mem_insert_self, if_true]
            ring
          have Pnn : ∀ (z : E → ℝ) (j : E) (T : Finset E), (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
              0 ≤ ∏ i ∈ Finset.univ.erase j, (if i ∈ T then z i else 1 - z i) := by
            intro z j T hz
            apply Finset.prod_nonneg
            intro i _
            split_ifs
            · exact (hz i).1
            · linarith [(hz i).2]
          have mono : ∀ (g : Finset E → ℝ), (∀ S T : Finset E, S ⊆ T → g T ≤ g S) →
              ∀ x y : E → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, x i ≤ y i) →
              F g y ≤ F g x := by
            intro g hg x y hx hy hxy
            have key : ∀ s : Finset E, F g (fun i => if i ∈ s then y i else x i) ≤ F g x := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp
              | insert j s hj ih =>
                refine le_trans ?_ ih
                rw [decomp g _ j, decomp g (fun i => if i ∈ s then y i else x i) j]
                apply Finset.sum_le_sum
                intro T hT
                have hP : ∏ i ∈ Finset.univ.erase j,
                    (if i ∈ T then (fun i => if i ∈ insert j s then y i else x i) i
                      else 1 - (fun i => if i ∈ insert j s then y i else x i) i)
                    = ∏ i ∈ Finset.univ.erase j,
                    (if i ∈ T then (fun i => if i ∈ s then y i else x i) i
                      else 1 - (fun i => if i ∈ s then y i else x i) i) := by
                  apply Finset.prod_congr rfl
                  intro i hi
                  have : i ≠ j := Finset.ne_of_mem_erase hi
                  simp [Finset.mem_insert, this]
                rw [hP]
                have hzb : ∀ i, 0 ≤ (fun i => if i ∈ s then y i else x i) i ∧
                    (fun i => if i ∈ s then y i else x i) i ≤ 1 := by
                  intro i; simp only; split_ifs
                  · exact hy i
                  · exact hx i
                have := Pnn _ j T hzb
                apply mul_le_mul_of_nonneg_right _ this
                simp only [Finset.mem_insert_self, if_true, hj, if_false]
                have h1 := hg T (insert j T) (Finset.subset_insert j T)
                linarith [mul_nonneg (sub_nonneg.2 (hxy j)) (sub_nonneg.2 h1)]
            simpa using key Finset.univ
          have hD : ∀ (z : E → ℝ) (e : E), F f (Function.update z e 1) - F f (Function.update z e 0)
              = F (fun S => f (insert e S) - f (S.erase e)) z := by
            intro z e
            rw [decomp f (Function.update z e 1) e, decomp f (Function.update z e 0) e,
              decomp _ z e, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro T hT
            rw [Finset.mem_powerset] at hT
            have hjT : e ∉ T := fun h => by simpa using hT h
            have hP : ∀ a : ℝ, ∏ i ∈ Finset.univ.erase e,
                (if i ∈ T then Function.update z e a i else 1 - Function.update z e a i)
                = ∏ i ∈ Finset.univ.erase e, (if i ∈ T then z i else 1 - z i) := by
              intro a
              apply Finset.prod_congr rfl
              intro i hi
              have : i ≠ e := Finset.ne_of_mem_erase hi
              simp [Function.update_of_ne this]
            rw [hP, hP]
            simp only [Function.update_self, Finset.erase_insert hjT, Finset.erase_eq_of_notMem hjT,
              Finset.insert_eq_of_mem (Finset.mem_insert_self e T)]
            ring
          have hanti : ∀ e : E, ∀ S T : Finset E, S ⊆ T →
              (fun S => f (insert e S) - f (S.erase e)) T ≤ (fun S => f (insert e S) - f (S.erase e)) S := by
            intro e S T hST
            have h := hf (insert e S) (T.erase e)
            have h1 : insert e S ∪ T.erase e = insert e T := by
              ext a
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ((h | h) | ⟨_, h⟩)
                · exact Or.inl h
                · exact Or.inr (hST h)
                · exact Or.inr h
              · rintro (h | h)
                · exact Or.inl (Or.inl h)
                · by_cases hae : a = e
                  · exact Or.inl (Or.inl hae)
                  · exact Or.inr ⟨hae, h⟩
            have h2 : insert e S ∩ T.erase e = S.erase e := by
              ext a
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨h | h, hne, _⟩
                · exact absurd h hne
                · exact ⟨hne, h⟩
              · rintro ⟨hne, h⟩
                exact ⟨Or.inr h, hne, hST h⟩
            rw [h1, h2] at h
            simp only
            linarith
          have hpd : ∀ (z : E → ℝ) (e : E), (∀ i, 0 ≤ z i ∧ z i ≤ 1) →
              partialDeriv f z e = F f (Function.update z e 1) - F f (Function.update z e 0) := by
            intro z e hz
            unfold partialDeriv
            congr 2
            · funext i
              by_cases h : i = e
              · subst h; simp [ind, (hz i).2]
              · simp [ind, h, Function.update_of_ne h, (hz i).1]
            · funext i
              by_cases h : i = e
              · subst h; simp [ind, (hz i).1]
              · simp [ind, h, Function.update_of_ne h, (hz i).2]
          have hl1upd : ∀ (x : E → ℝ) (m : ℝ) (a : E), l1 (fun i => x i + m * ind {a} i) = l1 x + m := by
            intro x m a
            unfold l1
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp [ind]
          have inv : ∀ (L : List E) (x0 : E → ℝ), L.Nodup → (∀ i, 0 ≤ x0 i ∧ x0 i ≤ 1) →
              (∀ i ∈ L, x0 i = 0) → l1 x0 ≤ k →
              (∀ i, 0 ≤ L.foldl (alg3Step f k p c τ) x0 i ∧ L.foldl (alg3Step f k p c τ) x0 i ≤ 1) ∧
              (∀ i, x0 i ≤ L.foldl (alg3Step f k p c τ) x0 i) ∧
              l1 x0 ≤ l1 (L.foldl (alg3Step f k p c τ) x0) ∧ l1 (L.foldl (alg3Step f k p c τ) x0) ≤ k ∧
              (∀ e ∈ L, L.foldl (alg3Step f k p c τ) x0 e ≤ 0 → l1 (L.foldl (alg3Step f k p c τ) x0) < k →
                ∃ z : E → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ (∀ i, z i ≤ L.foldl (alg3Step f k p c τ) x0 i) ∧
                  partialDeriv f z e < c * τ / k) := by
            intro L
            induction L with
            | nil =>
              intro x0 _ h0 _ hl
              simp only [List.foldl_nil]
              refine ⟨h0, fun i => le_refl _, le_refl _, hl, ?_⟩
              intro e he; simp at he
            | cons a L ih =>
              intro x0 hnd h0 hz hl
              simp only [List.foldl_cons]
              obtain ⟨haL, hndL⟩ := List.nodup_cons.1 hnd
              have hza : x0 a = 0 := hz a List.mem_cons_self
              set m := min p ((k : ℝ) - l1 x0) with hm
              have hm0 : 0 ≤ m := le_min hp0.le (by linarith)
              have hmp : m ≤ p := min_le_left _ _
              have hstep : (alg3Step f k p c τ x0 a = x0 ∧ partialDeriv f x0 a < c * τ / k) ∨
                  (alg3Step f k p c τ x0 a = fun i => x0 i + m * ind {a} i) := by
                unfold alg3Step
                split_ifs with h
                · right; rfl
                · left; exact ⟨rfl, lt_of_not_ge h⟩
              set x1 := alg3Step f k p c τ x0 a with hx1
              have hx1b : (∀ i, 0 ≤ x1 i ∧ x1 i ≤ 1) ∧ (∀ i, x0 i ≤ x1 i) ∧ l1 x0 ≤ l1 x1 ∧
                  l1 x1 ≤ k ∧ (∀ i ∈ L, x1 i = 0) := by
                rcases hstep with ⟨h1, _⟩ | h1
                · rw [h1]
                  exact ⟨h0, fun i => le_refl _, le_refl _, hl, fun i hi => hz i (List.mem_cons_of_mem a hi)⟩
                · rw [h1, hl1upd]
                  refine ⟨?_, ?_, by linarith, by linarith [min_le_right p ((k : ℝ) - l1 x0)], ?_⟩
                  · intro i
                    by_cases hia : i = a
                    · subst hia; simp [ind, hza]; constructor <;> linarith
                    · simp [ind, hia]; exact h0 i
                  · intro i
                    have : 0 ≤ ind {a} i := by unfold ind; split_ifs <;> norm_num
                    have := mul_nonneg hm0 this
                    linarith
                  · intro i hi
                    have hia : i ≠ a := fun h => haL (h ▸ hi)
                    simp [ind, hia]; exact hz i (List.mem_cons_of_mem a hi)
              obtain ⟨hb1, hle1, hl1a, hl1b, hz1⟩ := hx1b
              obtain ⟨hb', hle', hl1a', hl1b', hd'⟩ := ih x1 hndL hb1 hz1 hl1b
              refine ⟨hb', fun i => le_trans (hle1 i) (hle' i), le_trans hl1a hl1a', hl1b', ?_⟩
              intro e he hxe hlt
              rcases List.mem_cons.1 he with rfl | heL
              · rcases hstep with ⟨h1, hlt'⟩ | h1
                · exact ⟨x0, h0, fun i => le_trans (hle1 i) (hle' i), hlt'⟩
                · exfalso
                  have : x1 e ≤ 0 := le_trans (hle' e) hxe
                  rw [h1] at this
                  simp [ind, hza] at this
                  have hmz : m = 0 := le_antisymm this hm0
                  have : (k : ℝ) - l1 x0 ≤ 0 := by
                    rcases min_choice p ((k : ℝ) - l1 x0) with h | h
                    · rw [hm, h] at hmz; linarith
                    · rw [hm, h] at hmz; linarith
                  linarith
              · exact hd' e heL hxe hlt
          have hxh : xh = σ.foldl (alg3Step f k p c τ) (fun _ => 0) := rfl
          have hl10 : l1 (fun _ : E => (0 : ℝ)) = 0 := by simp [l1]
          obtain ⟨hxb, -, -, hxk, hdx⟩ := inv σ (fun _ => 0) hσ.1 (fun i => by norm_num)
            (fun i _ => rfl) (by rw [hl10]; exact Nat.cast_nonneg k)
          rw [← hxh] at hxb hdx hxk
          refine ⟨hxb, hxk, ?_⟩
          intro hl1 w hwb hxw hw0
          set Z := O \ supp xh with hZ
          have hZ0 : ∀ e ∈ Z, xh e = 0 := by
            intro e he
            rw [hZ, Finset.mem_sdiff] at he
            have : ¬ 0 < xh e := by simpa [supp] using he.2
            linarith [(hxb e).1]
          have hbound : ∀ e ∈ Z, F f (Function.update xh e 1) - F f (Function.update xh e 0)
              < c * τ / k := by
            intro e he
            obtain ⟨z, hzb, hzle, hzlt⟩ := hdx e (hσ.2 e) (le_of_eq (hZ0 e he)) hl1
            rw [hpd z e hzb, hD] at hzlt
            rw [hD]
            exact lt_of_le_of_lt (mono _ (hanti e) z xh hzb hxb hzle) hzlt
          have tele : ∀ A : Finset E, A ⊆ Z → F f (fun i => w i + ind A i) - F f w ≤
              ∑ e ∈ A, (F f (Function.update xh e 1) - F f (Function.update xh e 0)) := by
            intro A
            induction A using Finset.induction_on with
            | empty => intro _; simp [ind]
            | insert e A heA ih =>
              intro hsub
              have hA : A ⊆ Z := fun i hi => hsub (Finset.mem_insert_of_mem hi)
              have heZ : e ∈ Z := hsub (Finset.mem_insert_self e A)
              have hxe : w e = 0 := hw0 e heZ
              rw [Finset.sum_insert heA]
              have hyb : ∀ i, 0 ≤ w i + ind A i ∧ w i + ind A i ≤ 1 := by
                intro i
                by_cases hi : i ∈ A
                · simp [ind, hi, hw0 i (hA hi)]
                · simp [ind, hi]; exact hwb i
              have h1 : (fun i => w i + ind (insert e A) i) =
                  Function.update (fun i => w i + ind A i) e 1 := by
                funext i
                by_cases hi : i = e
                · subst hi; simp [ind, heA, hxe]
                · simp [ind, hi, Function.update_of_ne hi]
              have h2 : (fun i => w i + ind A i) =
                  Function.update (fun i => w i + ind A i) e 0 := by
                funext i
                by_cases hi : i = e
                · subst hi; simp [ind, heA, hxe]
                · simp [Function.update_of_ne hi]
              have h3 : F f (fun i => w i + ind (insert e A) i) - F f (fun i => w i + ind A i)
                  ≤ F f (Function.update xh e 1) - F f (Function.update xh e 0) := by
                rw [h1]
                conv_lhs => rw [h2]
                rw [Function.update_idem, hD, hD]
                apply mono _ (hanti e) xh _ hxb hyb
                intro i
                have : 0 ≤ ind A i := by unfold ind; split_ifs <;> norm_num
                linarith [hxw i]
              linarith [ih hA]
          have hsum : ∑ e ∈ Z, (F f (Function.update xh e 1) - F f (Function.update xh e 0))
              ≤ ∑ e ∈ Z, c * τ / k := Finset.sum_le_sum fun e he => (hbound e he).le
          have := tele Z (le_refl _)
          rw [Finset.sum_const, nsmul_eq_mul] at hsum
          have hb : b * c * τ = (Z.card : ℝ) * (c * τ / k) := by
            simp only [b, hZ]; ring
          rw [hb]
          linarith
        have L20' : (l1 (alg3Run f k p c τ σ) < (k : ℝ) →
            ∀ e ∈ supp (alg3Run f k p c τ σ), alg3Run f k p c τ σ e = p) := L20.1
        have L22' : l1 (alg3Run f k p c τ σ) = (k : ℝ) →
            c * τ ≤ F f (alg3Run f k p c τ σ) := L22
        obtain ⟨hxb, hxk, L25'⟩ := L25
        clear L20 L22
        set xh := alg3Run f k p c τ σ with hxh
        set S := supp xh with hS
        have hxS0 : ∀ i, i ∉ S → xh i = 0 := by
          intro i hi
          have : ¬ 0 < xh i := by simpa [hS, supp] using hi
          linarith [(hxb i).1]
        have hμ0 := hOff.prob_nonneg
        have hμ1 := hOff.prob_sum
        have hν0 := hR.prob_nonneg
        have hν1 := hR.prob_sum
        have hbet : ∀ ω ω', f (R ω' xh) ≤ f (alg3Out f k p c τ Off R σ ω ω') ∧
            f (Off ω S) ≤ f (alg3Out f k p c τ Off R σ ω ω') := by
          intro ω ω'
          show f (R ω' xh) ≤ f (better f (R ω' xh) (Off ω S)) ∧
            f (Off ω S) ≤ f (better f (R ω' xh) (Off ω S))
          unfold better
          split_ifs with h
          · exact ⟨h.le, le_refl _⟩
          · exact ⟨le_refl _, not_lt.mp h⟩
        have hV1 : ∑ ω', ν ω' * f (R ω' xh) ≤
            ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω') := by
          have e : ∑ ω, ∑ ω', μ ω * ν ω' * f (R ω' xh) = ∑ ω', ν ω' * f (R ω' xh) := by
            simp only [mul_assoc, ← Finset.mul_sum]
            rw [← Finset.sum_mul, hμ1, one_mul]
          rw [← e]
          exact Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ =>
            mul_le_mul_of_nonneg_left (hbet ω ω').1 (mul_nonneg (hμ0 ω) (hν0 ω'))
        have hV2 : ∑ ω, μ ω * f (Off ω S) ≤
            ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω') := by
          have e : ∑ ω, ∑ ω', μ ω * ν ω' * f (Off ω S) = ∑ ω, μ ω * f (Off ω S) := by
            apply Finset.sum_congr rfl
            intro ω _
            rw [← Finset.sum_mul, ← Finset.mul_sum, hν1, mul_one]
          rw [← e]
          exact Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun ω' _ =>
            mul_le_mul_of_nonneg_left (hbet ω ω').2 (mul_nonneg (hμ0 ω) (hν0 ω'))
        have hX1 : F f xh ≤ ∑ ω', ν ω' * f (R ω' xh) :=
          hR.approx xh (fun e => (hxb e).1) (fun e => (hxb e).2) hxk
        have hP0 : 0 ≤ optVal f k := hOopt ▸ hf0 O
        have hfin : (α / (1 + α) - ε) * optVal f k ≤ c * τ := by
          have hcτ : c * τ = α / (1 + α) * (1 - p) * τ := by
            rw [hcdef, add_comm α 1]; ring
          rw [hcτ]
          have ha0 : 0 ≤ α / (1 + α) := by positivity
          have ha1 : α / (1 + α) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          have h1 : α / (1 + α) * (1 - p) * ((1 - ε / 8) * optVal f k) ≤ α / (1 + α) * (1 - p) * τ :=
            mul_le_mul_of_nonneg_left hτl (mul_nonneg ha0 (by linarith))
          have h2 : 0 ≤ optVal f k * ε * (1 - 5 / 8 * (α / (1 + α))) :=
            mul_nonneg (mul_nonneg hP0 hε0.le) (by linarith only [ha1])
          have h3 : 0 ≤ optVal f k * (α / (1 + α)) * ε ^ 2 :=
            mul_nonneg (mul_nonneg hP0 ha0) (sq_nonneg ε)
          rw [hpdef] at h1 ⊢
          linarith only [h1, h2, h3]
        have hmain : c * τ ≤ ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω') := by
          by_cases hl : l1 xh < k
          · have hxp : ∀ e ∈ S, xh e = p := L20' hl
            have hxle : ∀ e, xh e ≤ p := by
              intro e
              by_cases he : e ∈ S
              · exact (hxp e he).le
              · rw [hxS0 e he]; exact hp0.le
            have hkpos : (0:ℝ) < k := by
              have : (1:ℝ) ≤ k := by exact_mod_cast hk
              linarith only [this]
            have L25'' := L25' hl
            set Z := O \ S with hZ
            set b : ℝ := (Z.card : ℝ) / (k : ℝ) with hb
            have hZS : ∀ e ∈ Z, e ∉ S := fun e he => (Finset.mem_sdiff.1 he).2
            have hZO : ∀ e ∈ Z, e ∈ O := fun e he => (Finset.mem_sdiff.1 he).1
            have hb0 : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hkpos.le
            have hbk : b * k = Z.card := div_mul_cancel₀ _ hkpos.ne'
            have hcs : (O ∩ S).card + Z.card = O.card := Finset.card_inter_add_card_sdiff O S
            have hOkR : (O.card : ℝ) ≤ k := by exact_mod_cast hOk
            have hcsR : ((O ∩ S).card : ℝ) + Z.card = O.card := by exact_mod_cast hcs
            have hOS0 : (0:ℝ) ≤ (O ∩ S).card := Nat.cast_nonneg _
            have hb1 : b ≤ 1 := by
              rw [hb, div_le_one hkpos]; linarith only [hcsR, hOkR, hOS0]
            have hind0 : ∀ (A : Finset E) i, 0 ≤ ind A i := fun A i => by
              unfold ind; split_ifs
              · exact zero_le_one
              · exact le_refl _
            have hind1 : ∀ (A : Finset E) i, ind A i ≤ 1 := fun A i => by
              unfold ind; split_ifs
              · exact le_refl _
              · exact zero_le_one
            obtain ⟨y, hy⟩ : ∃ y : E → ℝ, y = fun i => if i ∈ O then 0 else xh i := ⟨_, rfl⟩
            have hyv : ∀ i, y i = if i ∈ O then 0 else xh i := fun i => by rw [hy]
            have hy0 : ∀ i, 0 ≤ y i := fun i => by
              rw [hyv]; split_ifs
              · exact le_refl _
              · exact (hxb i).1
            have hy1 : ∀ i, y i ≤ 1 := fun i => by
              rw [hyv]; split_ifs
              · exact zero_le_one
              · exact (hxb i).2
            have hyp : ∀ i, y i ≤ p := fun i => by
              rw [hyv]; split_ifs
              · exact hp0.le
              · exact hxle i
            have hmem : ∀ (v : E → ℝ) i, i ∈ supp v ↔ 0 < v i := fun v i => by simp [supp]
            have hsuppy : ∀ i, i ∈ supp y → i ∉ O := by
              intro i hi h
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rw [hyv, if_pos h] at hi
              exact lt_irrefl _ hi
            have hq0 : (0:ℝ) ≤ 1 - p := by linarith only [hp1]
            -- first bound: F(xh)
            have hv1 : (1 - p) * f Z + p * f O ≤ F f (fun i => (1 - p) * ind Z i + p * ind O i) := by
              have h := LBF p hp0.le hp1.le (ind Z) (ind O) (hind0 Z) (fun i => by
                by_cases h1 : i ∈ Z
                · unfold ind; rw [if_pos h1, if_pos (hZO i h1)]
                · unfold ind; rw [if_neg h1]; exact hind0 O i) (hind1 O)
              rw [hFind, hFind] at h; exact h
            have hdisj1 : Disjoint (supp (fun i => (1 - p) * ind Z i + p * ind O i)) (supp y) := by
              rw [Finset.disjoint_left]
              intro i hi hi2
              have hiO := hsuppy i hi2
              have hiZ : i ∉ Z := fun h => hiO (hZO i h)
              rw [hmem] at hi
              simp only [ind, if_neg hiO, if_neg hiZ, mul_zero, add_zero, lt_self_iff_false] at hi
            have L23a := L23 p hp0.le hp1.le (fun i => (1 - p) * ind Z i + p * ind O i) y
              (fun i => add_nonneg (mul_nonneg hq0 (hind0 Z i)) (mul_nonneg hp0.le (hind0 O i)))
              (fun i => by
                have m1 := mul_le_mul_of_nonneg_left (hind1 Z i) hq0
                have m2 := mul_le_mul_of_nonneg_left (hind1 O i) hp0.le
                linarith only [m1, m2])
              hy0 hy1 hdisj1 hyp
            have hsplit : (fun i => xh i + ind Z i) =
                fun e => (fun i => (1 - p) * ind Z i + p * ind O i) e + y e := by
              funext e
              rw [hyv e]
              by_cases h1 : e ∈ O
              · by_cases h2 : e ∈ S
                · have h3 : e ∉ Z := fun h => hZS e h h2
                  simp only [ind, if_pos h1, if_neg h3, hxp e h2]; try ring
                · have h3 : e ∈ Z := Finset.mem_sdiff.2 ⟨h1, h2⟩
                  simp only [ind, if_pos h1, if_pos h3, hxS0 e h2]; try ring
              · have h3 : e ∉ Z := fun h => h1 (hZO e h)
                simp only [ind, if_neg h1, if_neg h3]; try ring
            have hX1lb : (1 - p) * ((1 - p) * f Z + p * f O) - b * c * τ ≤ F f xh := by
              have h1 := L25'' xh hxb (fun i => le_refl _) (fun e he => hxS0 e (hZS e he))
              have h2 : (1 - p) * F f (fun i => (1 - p) * ind Z i + p * ind O i) ≤
                  F f (fun i => xh i + ind Z i) := le_of_le_of_eq L23a (congrArg (F f) hsplit).symm
              have h3 := mul_le_mul_of_nonneg_left hv1 hq0
              linarith only [h1, h2, h3]
            -- second bound: offline algorithm
            obtain ⟨w, hw⟩ : ∃ w : E → ℝ, w = fun i => if i ∈ O ∩ S then 1 else xh i := ⟨_, rfl⟩
            have hwv : ∀ i, w i = if i ∈ O ∩ S then 1 else xh i := fun i => by rw [hw]
            have hwb : ∀ i, 0 ≤ w i ∧ w i ≤ 1 := fun i => by
              rw [hwv]; split_ifs
              · exact ⟨zero_le_one, le_refl _⟩
              · exact hxb i
            have hxw : ∀ i, xh i ≤ w i := fun i => by
              rw [hwv]; split_ifs
              · exact (hxb i).2
              · exact le_refl _
            have hw0 : ∀ e ∈ Z, w e = 0 := fun e he => by
              rw [hwv, if_neg (fun h => hZS e he (Finset.mem_inter.1 h).2)]; exact hxS0 e (hZS e he)
            have h1w := L25'' w hwb hxw hw0
            have hdisj2 : Disjoint (supp (ind O)) (supp y) := by
              rw [Finset.disjoint_left]; intro i hi hi2
              have hiO := hsuppy i hi2
              rw [hmem] at hi
              simp only [ind, if_neg hiO, lt_self_iff_false] at hi
            have L23b := L23 p hp0.le hp1.le (ind O) y (hind0 O) (hind1 O) hy0 hy1 hdisj2 hyp
            have hsplit2 : (fun i => w i + ind Z i) = fun e => ind O e + y e := by
              funext e; rw [hwv e, hyv e]
              by_cases h1 : e ∈ O
              · by_cases h2 : e ∈ S
                · have h3 : e ∉ Z := fun h => hZS e h h2
                  simp only [ind, if_pos h1, if_neg h3, if_pos (Finset.mem_inter.2 ⟨h1, h2⟩)]; try ring
                · have h3 : e ∈ Z := Finset.mem_sdiff.2 ⟨h1, h2⟩
                  have h4 : e ∉ O ∩ S := fun h => h2 (Finset.mem_inter.1 h).2
                  simp only [ind, if_pos h1, if_pos h3, if_neg h4, hxS0 e h2]; try ring
              · have h3 : e ∉ Z := fun h => h1 (hZO e h)
                have h4 : e ∉ O ∩ S := fun h => h1 (Finset.mem_inter.1 h).1
                simp only [ind, if_neg h1, if_neg h3, if_neg h4]; try ring
            have hFw : (1 - p) * f O - b * c * τ ≤ F f w := by
              have h2 := le_of_le_of_eq L23b (congrArg (F f) hsplit2).symm
              rw [hFind] at h2
              linarith only [h1w, h2]
            have hu1 : ∀ i, ind (O ∩ S) i ≤ w i := fun i => by
              rw [hwv]; unfold ind; split_ifs
              · exact le_refl _
              · exact (hxb i).1
            have hLB := LBF b hb0 hb1 (ind (O ∩ S)) w (hind0 _) hu1 (fun i => (hwb i).2)
            rw [hFind] at hLB
            obtain ⟨y2, hy2⟩ : ∃ y2 : E → ℝ, y2 = fun i => (1 - b) * ind (O ∩ S) i + b * w i :=
              ⟨_, rfl⟩
            rw [← hy2] at hLB
            have hy2v : ∀ i, y2 i = (1 - b) * ind (O ∩ S) i + b * w i := fun i => by rw [hy2]
            have hd0 : (0:ℝ) ≤ 1 - b := by linarith only [hb1]
            have hy20 : ∀ i, 0 ≤ y2 i := fun i => by
              rw [hy2v]; exact add_nonneg (mul_nonneg hd0 (hind0 _ i)) (mul_nonneg hb0 (hwb i).1)
            have hy21 : ∀ i, y2 i ≤ 1 := fun i => by
              rw [hy2v]
              have m1 := mul_le_mul_of_nonneg_left (hind1 (O ∩ S) i) hd0
              have m2 := mul_le_mul_of_nonneg_left (hwb i).2 hb0
              linarith only [m1, m2]
            have hl1ind : ∀ A : Finset E, l1 (ind A) = A.card := by
              intro A; unfold l1 ind; rw [Finset.sum_boole]; simp
            have hl1w : l1 w ≤ (O ∩ S).card + l1 xh := by
              rw [← hl1ind]; unfold l1; rw [← Finset.sum_add_distrib]
              apply Finset.sum_le_sum; intro i _
              rw [hwv]; unfold ind; split_ifs
              · linarith only [(hxb i).1]
              · linarith only
            have hl1y2 : l1 y2 = (1 - b) * (O ∩ S).card + b * l1 w := by
              rw [← hl1ind]; unfold l1
              simp only [hy2v, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hy2k : l1 y2 ≤ k := by
              rw [hl1y2]
              have m1 := mul_le_mul_of_nonneg_left hl1w hb0
              have m2 := mul_le_mul_of_nonneg_left hl.le hb0
              linarith only [m1, m2, hbk, hcsR, hOkR]
            have hsuppy2 : supp y2 ⊆ S := by
              intro i hi
              by_contra hiS
              have hiOS : i ∉ O ∩ S := fun h => hiS (Finset.mem_inter.1 h).2
              have h0 : y2 i = 0 := by
                rw [hy2v, hwv]; unfold ind; rw [if_neg hiOS, if_neg hiOS, hxS0 i hiS]; try ring
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rw [h0] at hi
              exact lt_irrefl _ hi
            have hRy := hR.approx y2 hy20 hy21 hy2k
            have hOffb : ∀ ω', α * f (R ω' y2) ≤ ∑ ω, μ ω * f (Off ω S) := fun ω' =>
              hOff.approx S (R ω' y2) ((hR.subset_supp y2 hy20 hy21 hy2k ω').trans hsuppy2)
                (hR.card_le y2 hy20 hy21 hy2k ω')
            have hX2a : α * ∑ ω', ν ω' * f (R ω' y2) ≤ ∑ ω, μ ω * f (Off ω S) := by
              rw [Finset.mul_sum]
              calc ∑ ω', α * (ν ω' * f (R ω' y2)) ≤ ∑ ω', ν ω' * (∑ ω, μ ω * f (Off ω S)) :=
                    Finset.sum_le_sum fun ω' _ => by
                      have m := mul_le_mul_of_nonneg_left (hOffb ω') (hν0 ω')
                      linarith only [m]
                _ = ∑ ω, μ ω * f (Off ω S) := by rw [← Finset.sum_mul, hν1, one_mul]
            have hX2lb : α * ((1 - b) * f (O ∩ S) + b * ((1 - p) * f O - b * c * τ)) ≤
                ∑ ω, μ ω * f (Off ω S) := by
              have m1 := mul_le_mul_of_nonneg_left hFw hb0
              have m2 : α * ((1 - b) * f (O ∩ S) + b * ((1 - p) * f O - b * c * τ)) ≤ α * F f y2 :=
                mul_le_mul_of_nonneg_left (by linarith only [m1, hLB]) hα0.le
              have m3 := mul_le_mul_of_nonneg_left hRy hα0.le
              linarith only [m2, m3, hX2a]
            -- submodularity
            have hsubm : f O ≤ f Z + f (O ∩ S) := by
              have h := hf Z (O ∩ S)
              have e1 : Z ∪ O ∩ S = O := Finset.sdiff_union_inter O S
              have e2 : Z ∩ (O ∩ S) = ∅ :=
                Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_sdiff_inter O S)
              rw [e1, e2] at h
              linarith only [h, hf0 ∅]
            have hPτ : τ ≤ f O := hOopt ▸ hτ1
            have hqp : 0 < 1 - p := by linarith only [hp1]
            have e1 : 0 ≤ α * (1 - b) * (1 - p) ^ 2 * (f Z + f (O ∩ S) - f O) :=
              mul_nonneg (mul_nonneg (mul_nonneg hα0.le hd0) (sq_nonneg _)) (by linarith only [hsubm])
            have e2 : 0 ≤ (α * (1 - b) * (1 - p) + α * (1 - p) ^ 3 * b) * (f O - τ) :=
              mul_nonneg (add_nonneg (mul_nonneg (mul_nonneg hα0.le hd0) hq0)
                (mul_nonneg (mul_nonneg hα0.le (pow_nonneg hq0 3)) hb0)) (by linarith only [hPτ])
            have f1 : 0 ≤ 1 - (1 - p) ^ 2 := by
              have : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
              rw [this]; exact mul_nonneg hp0.le (by linarith only [hp1])
            have f2 : 0 ≤ 1 - α + α * (1 - b) := by
              have := mul_nonneg hα0.le hd0
              linarith only [this, hα1]
            have e3 : 0 ≤ α * τ * (1 - p) * (1 - b) * (1 - (1 - p) ^ 2) * (1 - α + α * (1 - b)) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα0.le hτ0) hq0) hd0) f1) f2
            have e4 : (α + 1) * (α * τ * ((1 - b) * (1 - p) + (1 - p) ^ 3 * b -
                b * c * ((1 - b) + (1 - p) ^ 2 * b)) - (α * (1 - b) + (1 - p) ^ 2) * (c * τ)) =
                α * τ * (1 - p) * (1 - b) * (1 - (1 - p) ^ 2) * (1 - α + α * (1 - b)) := by
              linear_combination (-α * τ * b * ((1 - b) + (1 - p) ^ 2 * b) -
                (α * (1 - b) + (1 - p) ^ 2) * τ) * hc'
            have e5 : 0 ≤ α * τ * ((1 - b) * (1 - p) + (1 - p) ^ 3 * b -
                b * c * ((1 - b) + (1 - p) ^ 2 * b)) - (α * (1 - b) + (1 - p) ^ 2) * (c * τ) :=
              (mul_nonneg_iff_of_pos_left (show (0:ℝ) < α + 1 by linarith only [hα0])).mp (by rw [e4]; exact e3)
            have hX1' : (1 - p) * ((1 - p) * f Z + p * f O) - b * c * τ ≤
                ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω') :=
              le_trans hX1lb (le_trans hX1 hV1)
            have hX2' := le_trans hX2lb hV2
            have m1 := mul_le_mul_of_nonneg_left hX1' (mul_nonneg hα0.le hd0)
            have m2 := mul_le_mul_of_nonneg_left hX2' (sq_nonneg (1 - p))
            have hpos : 0 < α * (1 - b) + (1 - p) ^ 2 := by
              have := mul_nonneg hα0.le hd0
              have := pow_pos hqp 2
              linarith only [this, ‹0 ≤ α * (1 - b)›]
            have hfinal : (α * (1 - b) + (1 - p) ^ 2) * (c * τ) ≤ (α * (1 - b) + (1 - p) ^ 2) *
                ∑ ω, ∑ ω', μ ω * ν ω' * f (alg3Out f k p c τ Off R σ ω ω') := by
              linarith only [m1, m2, e1, e2, e5]
            exact le_of_mul_le_mul_left hfinal hpos
          · have hl' : l1 xh = k := le_antisymm hxk (not_lt.mp hl)
            linarith only [L22' hl', hX1, hV1]
        refine ⟨?_, le_trans hfin hmain, ?_⟩
        · intro ω ω'
          show (better f (R ω' xh) (Off ω S)).card ≤ k
          unfold better
          split_ifs
          · exact hOff.card_le ω S
          · exact hR.card_le xh (fun e => (hxb e).1) (fun e => (hxb e).2) hxk ω'
        · intro L _
          have h := L21 L
          have : 2 * (k : ℝ) / p = 4 * (k : ℝ) * ε⁻¹ := by
            rw [hpdef]; field_simp; ring
          linarith
