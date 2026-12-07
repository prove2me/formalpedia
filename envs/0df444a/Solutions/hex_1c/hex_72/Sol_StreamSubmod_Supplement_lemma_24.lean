-- Prove2me | solution 1 for StreamSubmod.Supplement.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:00:21.086592+00:00
-- url     : https://prove2.me/submissions/f4a13d7b-03c1-401e-ab07-533ee84e4abf

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_e5.hex_f2.Def_StreamSubmod_optVal
import Definitions.hex_4c.hex_5e.Def_StreamSubmod_IsStream
import Definitions.hex_d3.hex_1e.Def_StreamSubmod_Supplement_Basic
import Definitions.hex_17.hex_19.Def_StreamSubmod_Supplement_Algorithm3

open StreamSubmod
open StreamSubmod.Supplement

open NonmonotoneSubmod.Shared StreamSubmod in
/-- Lemma 24 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.24): if `‖x̂‖₁ < k`, then
`F(x̂ + 𝟏_{OPT∖supp(x̂)}) ≥ (1 − p) · [p · f(OPT) + (1 − p) · f(OPT ∖ supp(x̂))]`.

**Formalization Note.** `x̂ = alg3Run f k p c τ σ` is the final fractional solution of Algorithm 3
on the stream `σ`. Appendix C assumes `(1 − ε/8) · f(OPT) ≤ τ ≤ f(OPT)` (p.21); this result does
not involve `ε` and is stated under `0 ≤ τ ≤ f(OPT)`, which that assumption implies. `OPT` is any set `O` with `|O| ≤ k` and `f(O) = f(OPT)`. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf0 : ∀ S, 0 ≤ f S) (hf : Submodular f) (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (c : ℝ) (hc : 0 < c)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ optVal f k) (σ : List E) (hσ : IsStream σ)
    (O : Finset E) (hOk : O.card ≤ k) (hOopt : f O = optVal f k) :
    let xh := alg3Run f k p c τ σ
    l1 xh < (k : ℝ) →
      (1 - p) * (p * f O + (1 - p) * f (O \ supp xh)) ≤
        F f (fun e => xh e + ind (O \ supp xh) e) := by
          intro xh hl
          let G : Finset E → (Finset E → ℝ) → ℝ := fun S g =>
            ∑ B ∈ S.powerset, g B * (p ^ B.card * (1 - p) ^ (S \ B).card)
          have hGins : ∀ (S : Finset E) (a : E), a ∉ S → ∀ g : Finset E → ℝ,
              G (insert a S) g = (1 - p) * G S g + p * G S (fun X => g (insert a X)) := by
            intro S a ha g
            simp only [G]
            rw [Finset.sum_powerset_insert ha, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · apply Finset.sum_congr rfl
              intro B hB
              rw [Finset.mem_powerset] at hB
              have haB : a ∉ B := fun h => ha (hB h)
              rw [Finset.insert_sdiff_of_notMem _ haB, Finset.card_insert_of_notMem
                (fun h => ha (Finset.mem_sdiff.1 h).1)]
              ring
            · apply Finset.sum_congr rfl
              intro B hB
              rw [Finset.mem_powerset] at hB
              have haB : a ∉ B := fun h => ha (hB h)
              rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha,
                Finset.card_insert_of_notMem haB]
              ring
          have hTwo : ∀ S : Finset E, ∀ g : Finset E → ℝ, (∀ X Y, g (X ∪ Y) + g (X ∩ Y) ≤ g X + g Y) →
              ∀ T U : Finset E, Disjoint T U → T ∪ U = S →
              (1 - p) ^ 2 * g ∅ + p * (1 - p) * g T + p * (1 - p) * g U + p ^ 2 * g S ≤ G S g := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              intro g hg T U hTU hS
              have hT : T = ∅ := by
                rw [← Finset.subset_empty, ← hS]; exact Finset.subset_union_left
              have hU : U = ∅ := by
                rw [← Finset.subset_empty, ← hS]; exact Finset.subset_union_right
              subst hT hU
              simp [G]
              nlinarith
            | insert a S0 ha IH =>
              intro g hg
              have key : ∀ T U : Finset E, Disjoint T U → T ∪ U = insert a S0 → a ∈ T →
                  (1 - p) ^ 2 * g ∅ + p * (1 - p) * g T + p * (1 - p) * g U + p ^ 2 * g (insert a S0)
                    ≤ G (insert a S0) g := by
                intro T U hTU hS haT
                have haU : a ∉ U := fun h => Finset.disjoint_left.1 hTU haT h
                set T0 := T.erase a with hT0
                have hTT0 : T = insert a T0 := (Finset.insert_erase haT).symm
                have hT0U : Disjoint T0 U := Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hTU
                have hS0 : T0 ∪ U = S0 := by
                  ext x
                  have := congrArg (x ∈ ·) hS
                  simp only [Finset.mem_union, Finset.mem_insert, eq_iff_iff] at this
                  simp only [Finset.mem_union, hT0, Finset.mem_erase]
                  constructor
                  · rintro (⟨h1, h2⟩ | h)
                    · rcases this.1 (Or.inl h2) with h | h
                      · exact absurd h h1
                      · exact h
                    · rcases this.1 (Or.inr h) with h' | h'
                      · exact absurd (h' ▸ h) haU
                      · exact h'
                  · intro hx
                    have hxa : x ≠ a := fun h => ha (h ▸ hx)
                    rcases this.2 (Or.inr hx) with h | h
                    · exact Or.inl ⟨hxa, h⟩
                    · exact Or.inr h
                have hga : ∀ X Y, (fun X => g (insert a X)) (X ∪ Y) + (fun X => g (insert a X)) (X ∩ Y)
                    ≤ (fun X => g (insert a X)) X + (fun X => g (insert a X)) Y := by
                  intro X Y
                  have h1 : insert a X ∪ insert a Y = insert a (X ∪ Y) := by
                    ext; simp only [Finset.mem_union, Finset.mem_insert]; tauto
                  have h2 : insert a X ∩ insert a Y = insert a (X ∩ Y) := by
                    ext; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
                  have := hg (insert a X) (insert a Y)
                  rw [h1, h2] at this
                  exact this
                have IH1 := IH (fun X => g (insert a X)) hga T0 U hT0U hS0
                have IH2 := IH g hg T0 U hT0U hS0
                try simp only at IH1
                have hc1 : g T + g ∅ ≤ g {a} + g T0 := by
                  have := hg {a} T0
                  have e1 : ({a} : Finset E) ∪ T0 = T := by rw [hTT0]; rfl
                  have e2 : ({a} : Finset E) ∩ T0 = ∅ := by
                    rw [Finset.singleton_inter_of_notMem]; simp [hT0]
                  rw [e1, e2] at this; exact this
                have hUS0 : U ⊆ S0 := hS0 ▸ Finset.subset_union_right
                have hc2 : g (insert a S0) + g U ≤ g (insert a U) + g S0 := by
                  have := hg (insert a U) S0
                  have e1 : insert a U ∪ S0 = insert a S0 := by
                    ext x; have hx := @hUS0 x
                    simp only [Finset.mem_union, Finset.mem_insert]; tauto
                  have e2 : insert a U ∩ S0 = U := by
                    ext x; have hx := @hUS0 x
                    simp only [Finset.mem_inter, Finset.mem_insert]
                    constructor
                    · rintro ⟨h | h, h'⟩
                      · exact absurd (h ▸ h') ha
                      · exact h
                    · intro h; exact ⟨Or.inr h, hUS0 h⟩
                  rw [e1, e2] at this; exact this
                rw [hGins S0 a ha g]
                have hp' : 0 ≤ 1 - p := by linarith
                have m1 := mul_le_mul_of_nonneg_left IH1 hp0.le
                have m2 := mul_le_mul_of_nonneg_left IH2 hp'
                have m3 := mul_le_mul_of_nonneg_left hc1 (mul_nonneg hp0.le (pow_nonneg hp' 2))
                have m4 := mul_le_mul_of_nonneg_left hc2 (mul_nonneg (pow_nonneg hp0.le 2) hp')
                rw [← hTT0] at m1
                simp only [Finset.insert_empty] at m1
                nlinarith [m1, m2, m3, m4]
              intro T U hTU hS
              have : a ∈ T ∪ U := hS ▸ Finset.mem_insert_self a S0
              rcases Finset.mem_union.1 this with h | h
              · exact key T U hTU hS h
              · have := key U T hTU.symm (by rw [Finset.union_comm]; exact hS) h
                linarith
          -- algorithm part
          have hl1add : ∀ (x : E → ℝ) (e : E) (m : ℝ), l1 (fun i => x i + m * ind {e} i) = l1 x + m := by
            intro x e m
            simp [l1, ind, Finset.sum_add_distrib]
          have hstep : ∀ (x : E → ℝ) (e : E), l1 x ≤ k →
              l1 x ≤ l1 (alg3Step f k p c τ x e) ∧ l1 (alg3Step f k p c τ x e) ≤ k := by
            intro x e hx
            unfold alg3Step
            split_ifs
            · rw [hl1add]
              constructor
              · have : 0 ≤ min p ((k : ℝ) - l1 x) := le_min hp0.le (by linarith)
                linarith
              · have : min p ((k : ℝ) - l1 x) ≤ (k : ℝ) - l1 x := min_le_right _ _
                linarith
            · exact ⟨le_refl _, hx⟩
          have hmono : ∀ (L : List E) (x : E → ℝ), l1 x ≤ k →
              l1 x ≤ l1 (L.foldl (alg3Step f k p c τ) x) ∧ l1 (L.foldl (alg3Step f k p c τ) x) ≤ k := by
            intro L
            induction L with
            | nil => intro x hx; exact ⟨le_refl _, hx⟩
            | cons a L IH =>
              intro x hx
              rw [List.foldl_cons]
              obtain ⟨h1, h2⟩ := hstep x a hx
              obtain ⟨h3, h4⟩ := IH _ h2
              exact ⟨le_trans h1 h3, h4⟩
          have hpat : ∀ (L : List E), L.Nodup → ∀ x : E → ℝ, l1 x ≤ k → (∀ e, x e = 0 ∨ x e = p) →
              (∀ e ∈ L, x e = 0) → l1 (L.foldl (alg3Step f k p c τ) x) < k →
              ∀ e, L.foldl (alg3Step f k p c τ) x e = 0 ∨ L.foldl (alg3Step f k p c τ) x e = p := by
            intro L
            induction L with
            | nil => intro _ x _ hx _ _; exact hx
            | cons a L IH =>
              intro hnd x hxk hx hxL hlt
              rw [List.foldl_cons] at hlt ⊢
              have haL : a ∉ L := (List.nodup_cons.1 hnd).1
              have hndL : L.Nodup := (List.nodup_cons.1 hnd).2
              by_cases hcond : c * τ / (k : ℝ) ≤ partialDeriv f x a
              · have hs : alg3Step f k p c τ x a = fun i => x i + min p ((k : ℝ) - l1 x) * ind {a} i := by
                  unfold alg3Step; rw [if_pos hcond]
                rw [hs] at hlt ⊢
                by_cases hm : p ≤ (k : ℝ) - l1 x
                · rw [min_eq_left hm] at hlt ⊢
                  apply IH hndL
                  · rw [hl1add]; linarith
                  · intro e
                    by_cases hea : e = a
                    · subst hea; right; simp [ind, hxL e (List.mem_cons_self)]
                    · simp [ind, hea]; exact hx e
                  · intro e he
                    have hea : e ≠ a := fun h => haL (h ▸ he)
                    simp [ind, hea]; exact hxL e (List.mem_cons_of_mem _ he)
                  · exact hlt
                · exfalso
                  have hmin : min p ((k : ℝ) - l1 x) = (k : ℝ) - l1 x := min_eq_right (by linarith)
                  rw [hmin] at hlt
                  have := (hmono L (fun i => x i + ((k : ℝ) - l1 x) * ind {a} i) (by rw [hl1add]; linarith)).1
                  rw [hl1add] at this
                  linarith
              · have hs : alg3Step f k p c τ x a = x := by
                  unfold alg3Step; rw [if_neg hcond]
                rw [hs] at hlt ⊢
                exact IH hndL x hxk hx (fun e he => hxL e (List.mem_cons_of_mem _ he)) hlt
          have hxpat : ∀ e, xh e = 0 ∨ xh e = p := by
            have := hpat σ hσ.1 (fun _ => 0) (by simp [l1]) (fun _ => Or.inl rfl) (fun _ _ => rfl) hl
            exact this
          set S := supp xh with hSdef
          have hxS : ∀ i, xh i = if i ∈ S then p else 0 := by
            intro i
            rcases hxpat i with h | h
            · have : i ∉ S := by simp [hSdef, supp, h]
              rw [if_neg this, h]
            · have : i ∈ S := by simp [hSdef, supp, h, hp0]
              rw [if_pos this, h]
          set O' := O \ S with hO'
          have hO'S : ∀ i, i ∈ O' → i ∉ S := fun i hi => (Finset.mem_sdiff.1 hi).2
          clear_value O' S xh
          have hy : (fun e => xh e + ind O' e) = fun e => (if e ∈ S then p else 0) + (if e ∈ O' then 1 else 0) := by
            funext e; rw [hxS e]; rfl
          have hconv : F f (fun e => xh e + ind O' e) = G S (fun X => f (X ∪ O')) := by
            rw [hy]
            unfold F
            have hsub : S.powerset.image (· ∪ O') ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_image]
              · simp only [G]
                apply Finset.sum_congr rfl
                intro B hB
                rw [Finset.mem_powerset] at hB
                congr 1
                have hfac : ∀ i, (if i ∈ B ∪ O' then (if i ∈ S then p else 0) + (if i ∈ O' then (1:ℝ) else 0)
                    else 1 - ((if i ∈ S then p else 0) + (if i ∈ O' then 1 else 0))) =
                    (if i ∈ B then p else 1) * (if i ∈ S \ B then 1 - p else 1) := by
                  intro i
                  have h1 := hO'S i
                  have h2 := @hB i
                  by_cases hiB : i ∈ B <;> by_cases hiS : i ∈ S <;> by_cases hiO : i ∈ O' <;>
                    simp_all
                rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_mul_distrib,
                  Finset.prod_ite_mem, Finset.prod_ite_mem, Finset.univ_inter, Finset.univ_inter,
                  Finset.prod_const, Finset.prod_const]
              · intro B1 hB1 B2 hB2 heq
                simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
                  Finset.coe_subset] at hB1 hB2
                simp only at heq
                ext x
                have := congrArg (x ∈ ·) heq
                simp only [Finset.mem_union, eq_iff_iff] at this
                have h1 := @hB1 x
                have h2 := @hB2 x
                have h3 := hO'S x
                tauto
            · intro A _ hA
              apply mul_eq_zero_of_right
              by_cases hc1 : O' ⊆ A
              · by_cases hc2 : A ⊆ S ∪ O'
                · exfalso
                  apply hA
                  rw [Finset.mem_image]
                  refine ⟨A ∩ S, Finset.mem_powerset.2 Finset.inter_subset_right, ?_⟩
                  ext x
                  have h1 := @hc1 x
                  have h2 := @hc2 x
                  simp only [Finset.mem_union, Finset.mem_inter] at h2 ⊢
                  tauto
                · rw [Finset.not_subset] at hc2
                  obtain ⟨i, hiA, hi⟩ := hc2
                  rw [Finset.mem_union, not_or] at hi
                  refine Finset.prod_eq_zero (i := i) (Finset.mem_univ i) ?_
                  beta_reduce; rw [if_pos hiA, if_neg hi.1, if_neg hi.2]; ring
              · rw [Finset.not_subset] at hc1
                obtain ⟨i, hiO, hiA⟩ := hc1
                refine Finset.prod_eq_zero (i := i) (Finset.mem_univ i) ?_
                beta_reduce; rw [if_neg hiA, if_neg (hO'S i hiO), if_pos hiO]; ring
          have hgsub : ∀ X Y : Finset E, (fun X => f (X ∪ O')) (X ∪ Y) + (fun X => f (X ∪ O')) (X ∩ Y)
              ≤ (fun X => f (X ∪ O')) X + (fun X => f (X ∪ O')) Y := by
            intro X Y
            have e1 : (X ∪ O') ∪ (Y ∪ O') = X ∪ Y ∪ O' := by
              ext; simp only [Finset.mem_union]; tauto
            have e2 : (X ∪ O') ∩ (Y ∪ O') = X ∩ Y ∪ O' := by
              ext; simp only [Finset.mem_union, Finset.mem_inter]; tauto
            have := hf (X ∪ O') (Y ∪ O')
            rw [e1, e2] at this
            exact this
          have hdisj : Disjoint (O ∩ S) (S \ O) := by
            rw [Finset.disjoint_left]; intro x hx hx'
            exact (Finset.mem_sdiff.1 hx').2 (Finset.mem_inter.1 hx).1
          have hun : O ∩ S ∪ S \ O = S := by
            ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          have hmain := hTwo S (fun X => f (X ∪ O')) hgsub (O ∩ S) (S \ O) hdisj hun
          try simp only at hmain
          have e3 : O ∩ S ∪ O' = O := by
            ext x; simp only [hO', Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [e3, Finset.empty_union] at hmain
          rw [hconv]
          have n1 := hf0 (S \ O ∪ O')
          have n2 := hf0 (S ∪ O')
          have hp' : 0 ≤ 1 - p := by linarith
          have m1 := mul_nonneg (mul_nonneg hp0.le hp') n1
          have m2 := mul_nonneg (pow_nonneg hp0.le 2) n2
          nlinarith [m1, m2, hmain]
