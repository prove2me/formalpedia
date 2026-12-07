-- Prove2me | solution 1 for StreamSubmod.Supplement.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:01:06.760281+00:00
-- url     : https://prove2.me/submissions/a3a4ef3a-0d89-4075-8acf-9d42839261ac

import Mathlib
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_e5.hex_f2.Def_StreamSubmod_optVal
import Definitions.hex_4c.hex_5e.Def_StreamSubmod_IsStream
import Definitions.hex_c9.hex_fd.Def_StreamSubmod_IsApproxOffline
import Definitions.hex_d3.hex_1e.Def_StreamSubmod_Supplement_Basic
import Definitions.hex_17.hex_19.Def_StreamSubmod_Supplement_Algorithm3

open StreamSubmod
open StreamSubmod.Supplement

open NonmonotoneSubmod.Shared StreamSubmod in
/-- Lemma 27 (Alaluf, Ene, Feldman, Nguyen & Suh, arXiv:1911.12959v3, p.25): if `‖x̂‖₁ < k`, then
`E[f(S₂)] ≥ αb(1 − p − cb)τ + α(1 − b) · f(OPT ∩ supp(x̂))`, where `S₂` is the output of
OfflineAlg with `supp(x̂)` as the ground set (Algorithm 3, line 5) and `b = k⁻¹ · |OPT ∖ supp(x̂)|`.

**Formalization Note.** `x̂ = alg3Run f k p c τ σ` is the final fractional solution of Algorithm 3
on the stream `σ`. Appendix C assumes `(1 − ε/8) · f(OPT) ≤ τ ≤ f(OPT)` (p.21); this result does
not involve `ε` and is stated under `0 ≤ τ ≤ f(OPT)`, which that assumption implies. `OPT` is any set `O` with `|O| ≤ k` and `f(O) = f(OPT)`. OfflineAlg is an `α`-approximation with seeds `ω` of probability `μ ω`
(`IsApproxOffline`), and `E[f(S₂)] = Σ_ω μ(ω) f(Off ω (supp x̂))`. -/
theorem solution {E : Type} [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (hf0 : ∀ S, 0 ≤ f S) (hf : Submodular f) (k : ℕ) (hk : 1 ≤ k) (p : ℝ) (hp0 : 0 < p)
    (hp1 : p < 1) (c : ℝ) (hc : 0 < c)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) {Ω : Type} [Fintype Ω] (μ : Ω → ℝ)
    (Off : Ω → Finset E → Finset E) (hOff : IsApproxOffline f k α μ Off)
    (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ optVal f k) (σ : List E) (hσ : IsStream σ)
    (O : Finset E) (hOk : O.card ≤ k) (hOopt : f O = optVal f k) :
    let xh := alg3Run f k p c τ σ
    let b : ℝ := ((O \ supp xh).card : ℝ) / (k : ℝ)
    l1 xh < (k : ℝ) →
      α * b * (1 - p - c * b) * τ + α * (1 - b) * f (O ∩ supp xh) ≤
        ∑ ω, μ ω * f (Off ω (supp xh)) := by
          have hsplit : ∀ (y : E → ℝ) (e : E), F f y = y e * F f (Function.update y e 1) + (1 - y e) * F f (Function.update y e 0) := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hp0 hp1
            intro y e
            have key : ∀ (t : ℝ) (S : Finset E), ∏ i : E, (if i ∈ S then Function.update y e t i else 1 - Function.update y e t i) = (if e ∈ S then t else 1 - t) * ∏ i ∈ Finset.univ.erase e, (if i ∈ S then y i else 1 - y i) := by
              intro t S
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e)]
              congr 1
              · simp
              · apply Finset.prod_congr rfl; intro i hi; rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
            have key0 : ∀ S : Finset E, ∏ i : E, (if i ∈ S then y i else 1 - y i) = (if e ∈ S then y e else 1 - y e) * ∏ i ∈ Finset.univ.erase e, (if i ∈ S then y i else 1 - y i) := fun S => (Finset.mul_prod_erase _ _ (Finset.mem_univ e)).symm
            simp only [F, key, key0, Finset.mul_sum]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro S _
            split_ifs <;> ring
          have hbase : ∀ S : Finset E, F f (ind S) = f S := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hp0 hp1
            intro S
            unfold F
            rw [Finset.sum_eq_single S]
            · have : ∏ i : E, (if i ∈ S then ind S i else 1 - ind S i) = 1 :=
                Finset.prod_eq_one (fun i _ => by by_cases h : i ∈ S <;> simp [ind, h])
              rw [this, mul_one]
            · intro T _ hT
              obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ T ↔ i ∈ S) := by
                by_contra h; push Not at h; exact hT (Finset.ext h)
              rw [Finset.prod_eq_zero (Finset.mem_univ i)]
              · ring
              · by_cases h1 : i ∈ T <;> by_cases h2 : i ∈ S <;> simp_all [ind]
            · intro h; exact absurd (Finset.mem_univ S) h
          have hupd1 : ∀ (S : Finset E) e, Function.update (ind S) e 1 = ind (insert e S) := by
            intro S e; funext i; by_cases h : i = e
            · subst h; simp [ind]
            · simp [ind, Function.update_of_ne h, h]
          have hupd0 : ∀ (S : Finset E) e, Function.update (ind S) e 0 = ind (S.erase e) := by
            intro S e; funext i; by_cases h : i = e
            · subst h; simp [ind]
            · simp [ind, Function.update_of_ne h, h]
          have hDR : ∀ (V : Finset E) (y y' : E → ℝ) (e : E), (∀ i, 0 ≤ y i) → (∀ i, y i ≤ y' i) → (∀ i, y' i ≤ 1) →
              (∀ i ∉ V, (y i = 0 ∨ y i = 1) ∧ (y' i = 0 ∨ y' i = 1)) →
              F f (Function.update y' e 1) - F f (Function.update y' e 0) ≤ F f (Function.update y e 1) - F f (Function.update y e 0) := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hp0 hp1
            intro V
            induction V using Finset.induction_on with
            | empty =>
              intro y y' e h0 hle h1 hint
              have hy : y = ind (Finset.univ.filter (fun i => y i = 1)) := by
                funext i; rcases (hint i (Finset.notMem_empty i)).1 with h | h <;> simp [ind, h]
              have hy' : y' = ind (Finset.univ.filter (fun i => y' i = 1)) := by
                funext i; rcases (hint i (Finset.notMem_empty i)).2 with h | h <;> simp [ind, h]
              have hSS : Finset.univ.filter (fun i => y i = 1) ⊆ Finset.univ.filter (fun i => y' i = 1) := by
                intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                linarith [hle i, h1 i]
              generalize Finset.univ.filter (fun i => y i = 1) = S at hy hSS
              generalize Finset.univ.filter (fun i => y' i = 1) = S' at hy' hSS
              subst hy hy'
              rw [hupd1, hupd0, hupd1, hupd0, hbase, hbase, hbase, hbase]
              have := hf (insert e S) (S'.erase e)
              have e1 : insert e S ∪ S'.erase e = insert e S' := by
                ext i; have := @hSS i; by_cases hie : i = e <;> simp [hie] <;> tauto
              have e2 : insert e S ∩ S'.erase e = S.erase e := by
                ext i; have := @hSS i; by_cases hie : i = e <;> simp [hie] <;> tauto
              rw [e1, e2] at this; linarith
            | insert v V hv ih =>
              intro y y' e h0 hle h1 hint
              by_cases hve : v = e
              · subst hve
                have := ih (Function.update y v 0) (Function.update y' v 0) v
                  (by intro i; by_cases h : i = v <;> simp [Function.update_apply, h, h0 i])
                  (by intro i; by_cases h : i = v <;> simp [Function.update_apply, h, hle i])
                  (by intro i; by_cases h : i = v <;> simp [Function.update_apply, h, h1 i])
                  (by intro i hi; by_cases h : i = v
                      · simp [Function.update_apply, h]
                      · simp only [Function.update_apply, h, if_false]
                        exact hint i (by simp [h, hi]))
                simpa [Function.update_idem] using this
              · have hc : ∀ (z : E → ℝ) (s t : ℝ), Function.update (Function.update z e t) v s = Function.update (Function.update z v s) e t :=
                  fun z s t => (Function.update_comm hve _ _ _).symm
                have hsp : ∀ (z : E → ℝ) (t : ℝ), F f (Function.update z e t) = z v * F f (Function.update (Function.update z v 1) e t) + (1 - z v) * F f (Function.update (Function.update z v 0) e t) := by
                  intro z t
                  rw [hsplit (Function.update z e t) v, hc, hc, Function.update_of_ne hve]
                rw [hsp y, hsp y, hsp y', hsp y']
                have hint' : ∀ (z : E → ℝ) (s : ℝ), (s = 0 ∨ s = 1) → (∀ i ∉ insert v V, z i = 0 ∨ z i = 1) → ∀ i ∉ V, Function.update z v s i = 0 ∨ Function.update z v s i = 1 := by
                  intro z s hs hz i hi
                  by_cases h : i = v
                  · subst h; simpa using hs
                  · rw [Function.update_of_ne h]; exact hz i (by simp [h, hi])
                have hyI : ∀ i ∉ insert v V, y i = 0 ∨ y i = 1 := fun i hi => (hint i hi).1
                have hy'I : ∀ i ∉ insert v V, y' i = 0 ∨ y' i = 1 := fun i hi => (hint i hi).2
                have hb0 : ∀ (z : E → ℝ) (s : ℝ), 0 ≤ s → (∀ i, 0 ≤ z i) → ∀ i, 0 ≤ Function.update z v s i := by
                  intro z s hs hz i; by_cases h : i = v
                  · subst h; simpa using hs
                  · rw [Function.update_of_ne h]; exact hz i
                have hb1 : ∀ (z : E → ℝ) (s : ℝ), s ≤ 1 → (∀ i, z i ≤ 1) → ∀ i, Function.update z v s i ≤ 1 := by
                  intro z s hs hz i; by_cases h : i = v
                  · subst h; simpa using hs
                  · rw [Function.update_of_ne h]; exact hz i
                have hble : ∀ (z z' : E → ℝ) (s s' : ℝ), s ≤ s' → (∀ i, z i ≤ z' i) → ∀ i, Function.update z v s i ≤ Function.update z' v s' i := by
                  intro z z' s s' hs hz i; by_cases h : i = v
                  · subst h; simpa using hs
                  · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hz i
                have y1 : ∀ i, y i ≤ 1 := fun i => (hle i).trans (h1 i)
                have A1 := ih (Function.update y v 1) (Function.update y' v 1) e (hb0 y 1 zero_le_one h0)
                  (hble y y' 1 1 le_rfl hle) (hb1 y' 1 le_rfl h1)
                  (fun i hi => ⟨hint' y 1 (Or.inr rfl) hyI i hi, hint' y' 1 (Or.inr rfl) hy'I i hi⟩)
                have A0 := ih (Function.update y v 0) (Function.update y' v 0) e (hb0 y 0 le_rfl h0)
                  (hble y y' 0 0 le_rfl hle) (hb1 y' 0 zero_le_one h1)
                  (fun i hi => ⟨hint' y 0 (Or.inl rfl) hyI i hi, hint' y' 0 (Or.inl rfl) hy'I i hi⟩)
                have C := ih (Function.update y v 0) (Function.update y v 1) e (hb0 y 0 le_rfl h0)
                  (hble y y 0 1 zero_le_one (fun i => le_rfl)) (hb1 y 1 le_rfl y1)
                  (fun i hi => ⟨hint' y 0 (Or.inl rfl) hyI i hi, hint' y 1 (Or.inr rfl) hyI i hi⟩)
                have hv0 := h0 v; have hv1 := h1 v; have hvle := hle v
                linarith [mul_le_mul_of_nonneg_left A1 (h0 v |>.trans hvle), mul_le_mul_of_nonneg_left A0 (sub_nonneg.mpr hv1), mul_le_mul_of_nonneg_left C (sub_nonneg.mpr hvle)]
          have hL3 : ∀ (V Q : Finset E) (lam r : ℝ), 0 ≤ lam → lam ≤ 1 → 0 ≤ r → r ≤ 1 → Disjoint Q V →
              (1 - lam) * f Q + lam * F f (fun i => ind Q i + r * ind V i) ≤ F f (fun i => ind Q i + lam * r * ind V i) := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hp0 hp1
            intro V
            induction V using Finset.induction_on with
            | empty =>
              intro Q lam r _ _ _ _ _
              have e : ∀ s : ℝ, (fun i => ind Q i + s * ind (∅ : Finset E) i) = ind Q := by
                intro s; funext i; simp [ind]
              rw [e, e, hbase]; ring_nf; rfl
            | insert w V hw ih =>
              intro Q lam r hl0 hl1 hr0 hr1 hd
              have hwQ : w ∉ Q := fun h => Finset.disjoint_left.mp hd h (Finset.mem_insert_self w V)
              have hdQ : Disjoint Q V := Finset.disjoint_of_subset_right (Finset.subset_insert w V) hd
              have hdwQ : Disjoint (insert w Q) V := by
                rw [Finset.disjoint_insert_left]; exact ⟨hw, hdQ⟩
              have vS : ∀ s : ℝ, ind Q w + s * ind (insert w V) w = s := by
                intro s; simp [ind, hwQ]
              have u1 : ∀ (s : ℝ) (V' : Finset E), w ∉ V' → Function.update (fun i => ind Q i + s * ind (insert w V') i) w 1 = fun i => ind (insert w Q) i + s * ind V' i := by
                intro s V' hV'; funext i; by_cases h : i = w
                · subst h; simp [ind, hwQ, hV']
                · simp [ind, h, Function.update_of_ne h]
              have u0 : ∀ (s : ℝ) (V' : Finset E), w ∉ V' → Function.update (fun i => ind Q i + s * ind (insert w V') i) w 0 = fun i => ind Q i + s * ind V' i := by
                intro s V' hV'; funext i; by_cases h : i = w
                · subst h; simp [ind, hwQ, hV']
                · simp [ind, h, Function.update_of_ne h]
              have v1 : Function.update (fun i => ind Q i + r * ind V i) w 1 = fun i => ind (insert w Q) i + r * ind V i := by
                funext i; by_cases h : i = w
                · subst h; simp [ind, hwQ, hw]
                · simp [ind, h, Function.update_of_ne h]
              have v0 : Function.update (fun i => ind Q i + r * ind V i) w 0 = fun i => ind Q i + r * ind V i := by
                funext i; by_cases h : i = w
                · subst h; simp [ind, hwQ, hw]
                · simp [ind, h, Function.update_of_ne h]
              have hDRi := hDR Finset.univ (ind Q) (fun i => ind Q i + r * ind V i) w
                (fun i => by unfold ind; split_ifs <;> norm_num)
                (fun i => by unfold ind; split_ifs <;> nlinarith)
                (fun i => by
                  unfold ind; split_ifs with h1 h2
                  · exact absurd h2 (Finset.disjoint_left.mp hdQ h1)
                  · simp
                  · linarith
                  · simp)
                (fun i hi => absurd (Finset.mem_univ i) hi)
              rw [v1, v0, hupd1, hupd0, Finset.erase_eq_of_notMem hwQ, hbase, hbase] at hDRi
              rw [hsplit _ w, hsplit (fun i => ind Q i + lam * r * ind (insert w V) i) w, vS, vS, u1 _ _ hw, u0 _ _ hw, u1 _ _ hw, u0 _ _ hw]
              have I1 := ih (insert w Q) lam r hl0 hl1 hr0 hr1 hdwQ
              have I0 := ih Q lam r hl0 hl1 hr0 hr1 hdQ
              have hlr : 0 ≤ lam * r := mul_nonneg hl0 hr0
              have hlr1 : lam * r ≤ 1 := mul_le_one₀ hl1 hr0 hr1
              linarith [mul_le_mul_of_nonneg_left I1 hlr, mul_le_mul_of_nonneg_left I0 (sub_nonneg.mpr hlr1),
                mul_le_mul_of_nonneg_left hDRi (mul_nonneg hlr (sub_nonneg.mpr hl1))]
          have hsumupd : ∀ (y : E → ℝ) i s, ∑ l, Function.update y i s l = ∑ l, y l - y i + s := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hp0 hp1
            intro y i s
            have : ∀ l, Function.update y i s l = y l + if l = i then s - y i else 0 := by
              intro l; by_cases h : l = i
              · subst h; simp
              · simp [h, Function.update_of_ne h]
            simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
          have hintg : ∀ z : E → ℝ, (∀ i, z i = 0 ∨ z i = 1) → ∑ i, z i < k + 1 →
              ∃ A : Finset E, (∀ i ∈ A, 0 < z i) ∧ A.card ≤ k ∧ F f z ≤ f A := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hp0 hp1
            intro z hz hs
            have hzA : z = ind (Finset.univ.filter (fun i => z i = 1)) := by
              funext i; rcases hz i with h | h <;> simp [ind, h]
            have hmem : ∀ i ∈ Finset.univ.filter (fun i => z i = 1), 0 < z i := by
              intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; rw [hi]; norm_num
            generalize Finset.univ.filter (fun i => z i = 1) = S at hzA hmem
            subst hzA
            refine ⟨S, hmem, ?_, by rw [hbase]⟩
            have hc : ∑ i, ind S i = (S.card : ℝ) := by simp [ind]
            rw [hc] at hs
            have : S.card < k + 1 := by exact_mod_cast hs
            omega
          have hround : ∀ n : ℕ, ∀ y : E → ℝ, (∀ i, 0 ≤ y i) → (∀ i, y i ≤ 1) → ∑ i, y i ≤ k →
              (Finset.univ.filter (fun i => 0 < y i ∧ y i < 1)).card ≤ n →
              ∃ A : Finset E, (∀ i ∈ A, 0 < y i) ∧ A.card ≤ k ∧ F f y ≤ f A := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hp0 hp1
            intro n
            induction n with
            | zero =>
              intro y h0 h1 hs hn
              have hI : ∀ i, y i = 0 ∨ y i = 1 := by
                intro i
                have : i ∉ Finset.univ.filter (fun i => 0 < y i ∧ y i < 1) := by
                  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hn)]; simp
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at this
                rcases (h0 i).lt_or_eq with h | h
                · right; linarith [this h, h1 i]
                · left; exact h.symm
              exact hintg y hI (by linarith)
            | succ n ih =>
              intro y h0 h1 hs hn
              by_cases h2 : ∃ i j, i ≠ j ∧ (0 < y i ∧ y i < 1) ∧ (0 < y j ∧ y j < 1)
              · obtain ⟨i, j, hij, ⟨hi0, hi1⟩, ⟨hj0, hj1⟩⟩ := h2
                set Q : ℝ → ℝ → ℝ := fun s s' => F f (Function.update (Function.update y j s') i s) with hQdef
                have hQ : ∀ a s', F f (Function.update (Function.update y j s') i a) = a * Q 1 s' + (1 - a) * Q 0 s' := by
                  intro a s'; rw [hsplit _ i]; simp [hQdef, Function.update_idem]
                have hform : ∀ t : ℝ, F f (Function.update (Function.update y i (y i + t)) j (y j - t)) =
                    (y j - t) * ((y i + t) * Q 1 1 + (1 - (y i + t)) * Q 0 1) + (1 - (y j - t)) * ((y i + t) * Q 1 0 + (1 - (y i + t)) * Q 0 0) := by
                  intro t
                  rw [hsplit _ j]
                  simp only [Function.update_self, Function.update_idem]
                  rw [Function.update_comm hij, Function.update_comm hij, hQ, hQ]
                have hy0 : Function.update (Function.update y i (y i + 0)) j (y j - 0) = y := by simp
                have hDRQ : Q 1 1 - Q 0 1 ≤ Q 1 0 - Q 0 0 := by
                  have := hDR Finset.univ (Function.update y j 0) (Function.update y j 1) i
                    (fun l => by by_cases h : l = j <;> simp [Function.update_apply, h, h0 l])
                    (fun l => by by_cases h : l = j <;> simp [Function.update_apply, h])
                    (fun l => by by_cases h : l = j <;> simp [Function.update_apply, h, h1 l])
                    (fun l hl => absurd (Finset.mem_univ l) hl)
                  simpa [hQdef] using this
                -- generic facts for admissible t
                have hgood : ∀ t : ℝ, -min (y i) (1 - y j) ≤ t → t ≤ min (1 - y i) (y j) →
                    (y i + t = 0 ∨ y i + t = 1 ∨ y j - t = 0 ∨ y j - t = 1) →
                    ∃ A : Finset E, (∀ l ∈ A, 0 < y l) ∧ A.card ≤ k ∧
                      F f (Function.update (Function.update y i (y i + t)) j (y j - t)) ≤ f A := by
                  intro t ht1 ht2 hend
                  have m1 := min_le_left (y i) (1 - y j); have m2 := min_le_right (y i) (1 - y j)
                  have m3 := min_le_left (1 - y i) (y j); have m4 := min_le_right (1 - y i) (y j)
                  set z := Function.update (Function.update y i (y i + t)) j (y j - t) with hz
                  have zi : z i = y i + t := by simp [hz, Function.update_of_ne hij]
                  have zj : z j = y j - t := by simp [hz]
                  have zl : ∀ l, l ≠ i → l ≠ j → z l = y l := by
                    intro l h1 h2; simp [hz, Function.update_of_ne h1, Function.update_of_ne h2]
                  have zall : ∀ l, (l = i ∧ z l = y i + t) ∨ (l = j ∧ z l = y j - t) ∨ (l ≠ i ∧ l ≠ j ∧ z l = y l) := by
                    intro l
                    by_cases h1 : l = i
                    · subst h1; left; exact ⟨rfl, zi⟩
                    · by_cases h2 : l = j
                      · subst h2; right; left; exact ⟨rfl, zj⟩
                      · right; right; exact ⟨h1, h2, zl l h1 h2⟩
                  have z0 : ∀ l, 0 ≤ z l := by
                    intro l; rcases zall l with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> linarith [h0 l]
                  have z1 : ∀ l, z l ≤ 1 := by
                    intro l; rcases zall l with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] <;> linarith [h1 l]
                  have zs : ∑ l, z l = ∑ l, y l := by
                    rw [hz, hsumupd, hsumupd, Function.update_of_ne hij.symm]; ring
                  have hsub : Finset.univ.filter (fun l => 0 < z l ∧ z l < 1) ⊂ Finset.univ.filter (fun l => 0 < y l ∧ y l < 1) := by
                    rw [Finset.ssubset_iff_of_subset]
                    · rcases hend with h | h | h | h
                      · exact ⟨i, by simp [hi0, hi1], by simp [zi, h]⟩
                      · exact ⟨i, by simp [hi0, hi1], by simp [zi, h]⟩
                      · exact ⟨j, by simp [hj0, hj1], by simp [zj, h]⟩
                      · exact ⟨j, by simp [hj0, hj1], by simp [zj, h]⟩
                    · intro l hl
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
                      rcases zall l with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h⟩
                      · subst h1; exact ⟨hi0, hi1⟩
                      · subst h1; exact ⟨hj0, hj1⟩
                      · rw [h] at hl; exact hl
                  have hc := Finset.card_lt_card hsub
                  obtain ⟨A, hA, hAk, hFA⟩ := ih z z0 z1 (by rw [zs]; exact hs) (by omega)
                  refine ⟨A, fun l hl => ?_, hAk, hFA⟩
                  rcases zall l with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, h⟩
                  · subst h1; exact hi0
                  · subst h1; exact hj0
                  · rw [← h]; exact hA l hl
                set t1 := -min (y i) (1 - y j) with ht1
                set t2 := min (1 - y i) (y j) with ht2
                have ht1n : t1 < 0 := by rw [ht1]; simp only [neg_lt_zero, lt_min_iff]; constructor <;> linarith
                have ht2p : 0 < t2 := by rw [ht2]; simp only [lt_min_iff]; constructor <;> linarith
                obtain ⟨A1, hA1, hA1k, hF1⟩ := hgood t1 le_rfl (by linarith) (by
                  rcases min_choice (y i) (1 - y j) with h | h <;> rw [ht1, h]
                  · left; ring
                  · right; right; right; ring)
                obtain ⟨A2, hA2, hA2k, hF2⟩ := hgood t2 (by linarith) le_rfl (by
                  rcases min_choice (1 - y i) (y j) with h | h <;> rw [ht2, h]
                  · right; left; ring
                  · right; right; left; ring)
                rw [hform] at hF1 hF2
                have hFy : F f y = (y j - 0) * ((y i + 0) * Q 1 1 + (1 - (y i + 0)) * Q 0 1) + (1 - (y j - 0)) * ((y i + 0) * Q 1 0 + (1 - (y i + 0)) * Q 0 0) := by
                  rw [← hform, hy0]
                by_cases hc : F f y ≤ f A1
                · exact ⟨A1, hA1, hA1k, hc⟩
                · refine ⟨A2, hA2, hA2k, ?_⟩
                  by_contra hc2
                  push Not at hc hc2
                  have hD : Q 1 1 - Q 0 1 - Q 1 0 + Q 0 0 ≤ 0 := by linarith
                  have key : 0 ≤ (t1 * t2) * (Q 1 1 - Q 0 1 - Q 1 0 + Q 0 0) * (t2 - t1) := by
                    apply mul_nonneg
                    · exact mul_nonneg_of_nonpos_of_nonpos (mul_neg_of_neg_of_pos ht1n ht2p).le hD
                    · linarith
                  rw [hFy] at hc hc2
                  have e1 : 0 < ((y j - 0) * ((y i + 0) * Q 1 1 + (1 - (y i + 0)) * Q 0 1) + (1 - (y j - 0)) * ((y i + 0) * Q 1 0 + (1 - (y i + 0)) * Q 0 0)) - ((y j - t1) * ((y i + t1) * Q 1 1 + (1 - (y i + t1)) * Q 0 1) + (1 - (y j - t1)) * ((y i + t1) * Q 1 0 + (1 - (y i + t1)) * Q 0 0)) := by linarith
                  have e2 : 0 < ((y j - 0) * ((y i + 0) * Q 1 1 + (1 - (y i + 0)) * Q 0 1) + (1 - (y j - 0)) * ((y i + 0) * Q 1 0 + (1 - (y i + 0)) * Q 0 0)) - ((y j - t2) * ((y i + t2) * Q 1 1 + (1 - (y i + t2)) * Q 0 1) + (1 - (y j - t2)) * ((y i + t2) * Q 1 0 + (1 - (y i + t2)) * Q 0 0)) := by linarith
                  clear_value Q t1 t2
                  linarith [mul_pos ht2p e1, mul_pos (neg_pos.mpr ht1n) e2]
              · push Not at h2
                by_cases h3 : ∃ i, 0 < y i ∧ y i < 1
                · obtain ⟨i, hi0, hi1⟩ := h3
                  have hoth : ∀ l, l ≠ i → y l = 0 ∨ y l = 1 := by
                    intro l hl
                    by_contra hc
                    push Not at hc
                    have hl0 : 0 < y l := lt_of_le_of_ne (h0 l) (Ne.symm hc.1)
                    have hl1 : y l < 1 := lt_of_le_of_ne (h1 l) hc.2
                    exact absurd (h2 l i hl ⟨hl0, hl1⟩ hi0) (not_le.mpr hi1)
                  have hI : ∀ s : ℝ, (s = 0 ∨ s = 1) → ∀ l, Function.update y i s l = 0 ∨ Function.update y i s l = 1 := by
                    intro s hs l; by_cases h : l = i
                    · subst h; simpa using hs
                    · rw [Function.update_of_ne h]; exact hoth l h
                  obtain ⟨A1, hA1, hA1k, hF1⟩ := hintg _ (hI 1 (Or.inr rfl)) (by rw [hsumupd]; linarith)
                  obtain ⟨A0, hA0, hA0k, hF0⟩ := hintg _ (hI 0 (Or.inl rfl)) (by rw [hsumupd]; linarith)
                  have hsupp : ∀ s : ℝ, ∀ A : Finset E, (∀ l ∈ A, 0 < Function.update y i s l) → ∀ l ∈ A, 0 < y l := by
                    intro s A hA l hl; by_cases h : l = i
                    · subst h; exact hi0
                    · have := hA l hl; rwa [Function.update_of_ne h] at this
                  have hFy := hsplit y i
                  by_cases hc : f A0 ≤ f A1
                  · refine ⟨A1, hsupp 1 A1 hA1, hA1k, ?_⟩
                    linarith [mul_le_mul_of_nonneg_left hF1 hi0.le, mul_le_mul_of_nonneg_left hF0 (sub_nonneg.mpr hi1.le), mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hi1.le)]
                  · refine ⟨A0, hsupp 0 A0 hA0, hA0k, ?_⟩
                    linarith [mul_le_mul_of_nonneg_left hF1 hi0.le, mul_le_mul_of_nonneg_left hF0 (sub_nonneg.mpr hi1.le), mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hc)) hi0.le]
                · push Not at h3
                  have hI : ∀ l, y l = 0 ∨ y l = 1 := by
                    intro l
                    rcases (h0 l).lt_or_eq with h | h
                    · right; linarith [h3 l h, h1 l]
                    · left; exact h.symm
                  exact hintg y hI (by linarith)
          have hl1add : ∀ (x : E → ℝ) (δ : ℝ) (e : E), l1 (fun i => x i + δ * ind {e} i) = l1 x + δ := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hsplit hbase hupd1 hupd0 hDR hL3 hsumupd hintg hround
            intro x δ e; simp [l1, Finset.sum_add_distrib, ind]
          have hS1 : ∀ (x : E → ℝ) (e : E), (∀ i, 0 ≤ x i) → l1 x ≤ k →
              (∀ i, x i ≤ alg3Step f k p c τ x e i) ∧ (∀ i, 0 ≤ alg3Step f k p c τ x e i) ∧ l1 (alg3Step f k p c τ x e) ≤ k := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hsplit hbase hupd1 hupd0 hDR hL3 hsumupd hintg hround
            intro x e h0 hl
            by_cases h : c * τ / (k : ℝ) ≤ partialDeriv f x e
            · rw [alg3Step, if_pos h]
              have hd : 0 ≤ min p ((k : ℝ) - l1 x) := le_min hp0.le (by linarith only [hl])
              have hd2 : min p ((k : ℝ) - l1 x) ≤ k - l1 x := min_le_right _ _
              have hind : ∀ i, 0 ≤ ind {e} i := fun i => by unfold ind; split_ifs <;> norm_num
              refine ⟨fun i => ?_, fun i => ?_, ?_⟩
              · have := mul_nonneg hd (hind i); show x i ≤ x i + min p ((k : ℝ) - l1 x) * ind {e} i; linarith only [this]
              · have := mul_nonneg hd (hind i); show 0 ≤ x i + min p ((k : ℝ) - l1 x) * ind {e} i; linarith only [this, h0 i]
              · rw [hl1add]; linarith only [hd2]
            · rw [alg3Step, if_neg h]; exact ⟨fun i => le_rfl, h0, hl⟩
          have hS2 : ∀ (L : List E) (x : E → ℝ), (∀ i, 0 ≤ x i) → l1 x ≤ k →
              (∀ i, x i ≤ L.foldl (alg3Step f k p c τ) x i) ∧ (∀ i, 0 ≤ L.foldl (alg3Step f k p c τ) x i) ∧
                l1 (L.foldl (alg3Step f k p c τ) x) ≤ k := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hsplit hbase hupd1 hupd0 hDR hL3 hsumupd hintg hround
            intro L
            induction L with
            | nil => intro x h0 hl; exact ⟨fun i => le_rfl, h0, hl⟩
            | cons e L ih =>
              intro x h0 hl
              obtain ⟨a1, a2, a3⟩ := hS1 x e h0 hl
              obtain ⟨b1, b2, b3⟩ := ih _ a2 a3
              exact ⟨fun i => (a1 i).trans (b1 i), b2, b3⟩
          have hstep_ne : ∀ (x : E → ℝ) (e i : E), i ≠ e → alg3Step f k p c τ x e i = x i := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hsplit hbase hupd1 hupd0 hDR hL3 hsumupd hintg hround
            intro x e i h
            have hi0 : ind {e} i = 0 := by simp [ind, h]
            by_cases h' : c * τ / (k : ℝ) ≤ partialDeriv f x e
            · rw [alg3Step, if_pos h']; show x i + _ * ind {e} i = x i; rw [hi0]; ring
            · rw [alg3Step, if_neg h']
          have hS3 : ∀ (L : List E) (x : E → ℝ) (i : E), i ∉ L → L.foldl (alg3Step f k p c τ) x i = x i := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hsplit hbase hupd1 hupd0 hDR hL3 hsumupd hintg hround
            intro L
            induction L with
            | nil => intro x i _; rfl
            | cons e L ih =>
              intro x i hi
              simp only [List.mem_cons, not_or] at hi
              rw [List.foldl_cons, ih _ i hi.2, hstep_ne x e i hi.1]
          have hS4 : ∀ (L : List E) (x : E → ℝ), L.Nodup → (∀ i, 0 ≤ x i) → l1 x ≤ k → (∀ i ∈ L, x i = 0) → (∀ i, x i ≤ p) →
              (l1 x < k → ∀ i, x i = 0 ∨ x i = p) →
              (∀ i, L.foldl (alg3Step f k p c τ) x i ≤ p) ∧
                (l1 (L.foldl (alg3Step f k p c τ) x) < k → ∀ i, L.foldl (alg3Step f k p c τ) x i = 0 ∨ L.foldl (alg3Step f k p c τ) x i = p) := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hσ hk hsplit hbase hupd1 hupd0 hDR hL3 hsumupd hintg hround
            intro L
            induction L with
            | nil => intro x _ _ _ _ hp hv; exact ⟨hp, hv⟩
            | cons e L ih =>
              intro x hnd h0 hl hz hp hv
              rw [List.nodup_cons] at hnd
              obtain ⟨a1, a2, a3⟩ := hS1 x e h0 hl
              have hxe : x e = 0 := hz e (List.mem_cons_self)
              rw [List.foldl_cons]
              apply ih _ hnd.2 a2 a3
              · intro i hi
                have hie : i ≠ e := fun h => hnd.1 (h ▸ hi)
                rw [hstep_ne x e i hie]; exact hz i (List.mem_cons_of_mem e hi)
              · intro i
                unfold alg3Step; split_ifs
                · by_cases hie : i = e
                  · subst hie; simp [ind, hxe]
                  · simp [ind, hie, hp i]
                · exact hp i
              · intro hlt
                unfold alg3Step at hlt ⊢
                split_ifs with h
                · rw [if_pos h, hl1add] at hlt
                  have hd : 0 ≤ min p ((k : ℝ) - l1 x) := le_min hp0.le (by linarith only [hl])
                  have hmin : min p ((k : ℝ) - l1 x) = p := by
                    rcases min_choice p ((k : ℝ) - l1 x) with h' | h'
                    · exact h'
                    · rw [h'] at hlt; linarith only [hlt]
                  have hv' := hv (by linarith only [hlt, hd])
                  intro i
                  by_cases hie : i = e
                  · subst hie; right; simp [ind, hxe, hmin]
                  · simp only [ind, Finset.mem_singleton, hie, if_false, mul_zero, add_zero]; exact hv' i
                · rw [if_neg h] at hlt; exact hv hlt
          have h00 : ∀ i, 0 ≤ (fun _ : E => (0:ℝ)) i := fun _ => le_rfl
          have hl00 : l1 (fun _ : E => (0:ℝ)) ≤ k := by simp [l1]
          have hS5 : ∀ e ∈ σ, alg3Run f k p c τ σ e = 0 → l1 (alg3Run f k p c τ σ) < k →
              ∃ y : E → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ alg3Run f k p c τ σ i) ∧ y e = 0 ∧ partialDeriv f y e < c * τ / k := by
            clear hτ1 hOopt hOff hα0 hα1 hτ0 hc hOk hk hsplit hbase hupd1 hupd0 hDR hL3 hsumupd hintg hround
            intro e he hxe hl
            obtain ⟨L1, L2, hL⟩ := List.append_of_mem he
            have hnd := hσ.1
            rw [hL] at hnd
            have heL1 : e ∉ L1 := by
              intro h
              have := List.nodup_append.mp hnd
              exact this.2.2 e h e List.mem_cons_self rfl
            have hrun : alg3Run f k p c τ σ = L2.foldl (alg3Step f k p c τ) (alg3Step f k p c τ (L1.foldl (alg3Step f k p c τ) (fun _ => 0)) e) := by
              unfold alg3Run; rw [hL, List.foldl_append, List.foldl_cons]
            obtain ⟨b1, b2, b3⟩ := hS2 L1 _ h00 hl00
            obtain ⟨c1, c2, c3⟩ := hS1 _ e b2 b3
            obtain ⟨d1, _, _⟩ := hS2 L2 _ c2 c3
            have hye : L1.foldl (alg3Step f k p c τ) (fun _ => 0) e = 0 := hS3 L1 _ e heL1
            have hle : ∀ i, L1.foldl (alg3Step f k p c τ) (fun _ => 0) i ≤ alg3Run f k p c τ σ i := by
              intro i; rw [hrun]; exact (c1 i).trans (d1 i)
            refine ⟨_, b2, hle, hye, ?_⟩
            by_contra hcon
            push Not at hcon
            have hst : alg3Step f k p c τ (L1.foldl (alg3Step f k p c τ) (fun _ => 0)) e e =
                L1.foldl (alg3Step f k p c τ) (fun _ => 0) e + min p ((k : ℝ) - l1 (L1.foldl (alg3Step f k p c τ) (fun _ => 0))) := by
              rw [alg3Step, if_pos hcon]; simp [ind]
            have h2 : alg3Step f k p c τ (L1.foldl (alg3Step f k p c τ) (fun _ => 0)) e e ≤ alg3Run f k p c τ σ e := by
              rw [hrun]; exact d1 e
            have hl1le : l1 (L1.foldl (alg3Step f k p c τ) (fun _ => 0)) ≤ l1 (alg3Run f k p c τ σ) :=
              Finset.sum_le_sum (fun i _ => hle i)
            rw [hst, hye, hxe] at h2
            rcases min_choice p ((k : ℝ) - l1 (L1.foldl (alg3Step f k p c τ) (fun _ => 0))) with h | h
            · rw [h] at h2; linarith only [h2, hp0]
            · rw [h] at h2; linarith only [h2, hl1le, hl]
          have hτO : τ ≤ f O := hOopt ▸ hτ1
          clear hτ1 hOopt
          intro xh b hl
          have hval : ∀ i, xh i = 0 ∨ xh i = p :=
            (hS4 σ (fun _ => 0) hσ.1 h00 hl00 (fun _ _ => rfl) (fun _ => hp0.le) (fun _ i => Or.inl rfl)).2 hl
          have hxh0 : ∀ i, 0 ≤ xh i := (hS2 σ _ h00 hl00).2.1
          have hb : b = ((O \ supp xh).card : ℝ) / k := rfl
          have hS5' : ∀ e ∈ σ, xh e = 0 → ∃ y : E → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ xh i) ∧ y e = 0 ∧ partialDeriv f y e < c * τ / k :=
            fun e he hxe => hS5 e he hxe hl
          clear_value xh b
          clear hS5 hS4 hS3 hS2 hS1 hstep_ne hl1add
          have hmemU : ∀ i, i ∈ supp xh ↔ xh i = p := by
            intro i
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hval i with h | h <;> rw [h]
            · constructor
              · intro h'; exact absurd h' (lt_irrefl 0)
              · intro h'; linarith only [h', hp0]
            · exact ⟨fun _ => rfl, fun _ => hp0⟩
          have hxhU : ∀ i, xh i = p * ind (supp xh) i := by
            intro i
            by_cases h : i ∈ supp xh
            · rw [(hmemU i).mp h]; simp [ind, h]
            · simp only [ind, h, if_false, mul_zero]
              rcases hval i with h' | h'
              · exact h'
              · exact absurd ((hmemU i).mpr h') h
          have hl1U : l1 xh = p * (supp xh).card := by
            unfold l1
            rw [Finset.sum_congr rfl (fun i _ => hxhU i), ← Finset.mul_sum]
            simp [ind]
          generalize supp xh = U at hmemU hxhU hl1U hb ⊢
          set A0 := O ∩ U with hA0
          set B := O \ U with hB
          set W := U \ O with hW
          have mA0 : ∀ i, i ∈ A0 ↔ i ∈ O ∧ i ∈ U := fun i => Finset.mem_inter
          have mB : ∀ i, i ∈ B ↔ i ∈ O ∧ i ∉ U := fun i => Finset.mem_sdiff
          have mW : ∀ i, i ∈ W ↔ i ∈ U ∧ i ∉ O := fun i => Finset.mem_sdiff
          have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
          have hcardO : A0.card + B.card = O.card := Finset.card_inter_add_card_sdiff O U
          have hBk : (B.card : ℝ) ≤ k := by exact_mod_cast (by omega : B.card ≤ k)
          have hb0 : 0 ≤ b := by rw [hb]; positivity
          have hb1 : b ≤ 1 := by rw [hb, div_le_one hkpos]; exact hBk
          have hbk : b * k = B.card := by rw [hb]; field_simp
          have hWU : W.card ≤ U.card := Finset.card_le_card Finset.sdiff_subset
          have hAB : A0 ∪ B = O := by rw [Finset.union_comm]; exact Finset.sdiff_union_inter O U
          have hdOW : Disjoint O W := Finset.disjoint_sdiff
          have hdAW : Disjoint A0 W := Finset.disjoint_of_subset_left Finset.inter_subset_left hdOW
          -- Step 1
          have s1 := hL3 W O p 1 hp0.le hp1.le zero_le_one le_rfl hdOW
          have hv1 : (fun i => ind O i + 1 * ind W i) = ind (O ∪ W) := by
            funext i
            by_cases h1 : i ∈ O <;> by_cases h2 : i ∈ W
            · exact absurd h1 ((mW i).mp h2).2
            all_goals simp [ind, h1, h2]
          have hv1' : (fun i => ind O i + p * 1 * ind W i) = (fun i => ind O i + p * ind W i) := by
            simp only [mul_one]
          rw [hv1, hv1', hbase] at s1
          have hfOW := hf0 (O ∪ W)
          -- Step 2
          have hB2 : ∀ B' : Finset E, B' ⊆ B → F f (fun i => ind (A0 ∪ B') i + p * ind W i) ≤
              F f (fun i => ind A0 i + p * ind W i) + B'.card * (c * τ / k) := by
            intro B'
            induction B' using Finset.induction_on with
            | empty => intro _; simp
            | insert e B'' he ih =>
              intro hsub
              have heB : e ∈ B := hsub (Finset.mem_insert_self e B'')
              have hB''B : B'' ⊆ B := (Finset.subset_insert e B'').trans hsub
              have heO := ((mB e).mp heB).1
              have heU := ((mB e).mp heB).2
              have hxe : xh e = 0 := by
                rcases hval e with h | h
                · exact h
                · exact absurd ((hmemU e).mpr h) heU
              obtain ⟨y, hy0, hyle, hye, hyd⟩ := hS5' e (hσ.2 e) hxe
              have heA0 : e ∉ A0 := fun h => heU ((mA0 e).mp h).2
              have heW : e ∉ W := fun h => heU ((mW e).mp h).1
              have hB''O : ∀ i, i ∈ B'' → i ∈ O := fun i hi => ((mB i).mp (hB''B hi)).1
              have hz1 : Function.update (fun i => ind (A0 ∪ B'') i + p * ind W i) e 1 = fun i => ind (A0 ∪ insert e B'') i + p * ind W i := by
                funext i
                by_cases h : i = e
                · subst h; simp [ind, heW]
                · rw [Function.update_of_ne h]; simp [ind, h]
              have hz0 : Function.update (fun i => ind (A0 ∪ B'') i + p * ind W i) e 0 = fun i => ind (A0 ∪ B'') i + p * ind W i := by
                funext i
                by_cases h : i = e
                · subst h; simp [ind, heW, heA0, he]
                · rw [Function.update_of_ne h]
              have hyz : ∀ i, y i ≤ ind (A0 ∪ B'') i + p * ind W i := by
                intro i
                have h1 := hyle i
                rw [hxhU i] at h1
                by_cases hiU : i ∈ U
                · by_cases hiO : i ∈ O
                  · have : i ∈ A0 ∪ B'' := Finset.mem_union_left _ ((mA0 i).mpr ⟨hiO, hiU⟩)
                    have hiW : i ∉ W := fun h => ((mW i).mp h).2 hiO
                    simp only [ind, this, hiW, hiU, if_true, if_false] at h1 ⊢
                    linarith only [h1, hp1]
                  · have hiW : i ∈ W := (mW i).mpr ⟨hiU, hiO⟩
                    simp only [ind, hiW, hiU, if_true] at h1 ⊢
                    have : (0:ℝ) ≤ if i ∈ A0 ∪ B'' then 1 else 0 := by split_ifs <;> norm_num
                    linarith only [h1, this]
                · simp only [ind, hiU, if_false, mul_zero] at h1
                  have : (0:ℝ) ≤ (if i ∈ A0 ∪ B'' then 1 else 0) + p * (if i ∈ W then 1 else 0) := by
                    split_ifs <;> linarith only [hp0]
                  simp only [ind]; linarith only [h1, this]
              have hz1' : ∀ i, ind (A0 ∪ B'') i + p * ind W i ≤ 1 := by
                intro i
                by_cases hiW : i ∈ W
                · have hiO := ((mW i).mp hiW).2
                  have : i ∉ A0 ∪ B'' := by
                    rw [Finset.mem_union]; rintro (h | h)
                    · exact hiO ((mA0 i).mp h).1
                    · exact hiO (hB''O i h)
                  simp only [ind, this, hiW, if_true, if_false]; linarith only [hp1]
                · simp only [ind, hiW, if_false, mul_zero, add_zero]; split_ifs <;> norm_num
              have hy1 : ∀ i, y i ≤ 1 := fun i => (hyz i).trans (hz1' i)
              have hDRi := hDR Finset.univ y _ e hy0 hyz hz1' (fun i hi => absurd (Finset.mem_univ i) hi)
              rw [hz1, hz0] at hDRi
              have hpd : partialDeriv f y e = F f (Function.update y e 1) - F f (Function.update y e 0) := by
                unfold partialDeriv
                congr 2
                · funext i
                  by_cases h : i = e
                  · subst h; simp [ind, hye]
                  · rw [Function.update_of_ne h]; simp [ind, h, hy0 i]
                · funext i
                  by_cases h : i = e
                  · subst h; simp [ind, hye]
                  · rw [Function.update_of_ne h]; simp [ind, h, hy1 i]
              have ih' := ih hB''B
              rw [Finset.card_insert_of_notMem he]
              push_cast
              linarith only [ih', hDRi, hpd, hyd]
          have s2 := hB2 B subset_rfl
          rw [hAB] at s2
          -- Step 3
          have s3 := hL3 W A0 b p hb0 hb1 hp0.le hp1.le hdAW
          -- Step 4
          have hbp0 : 0 ≤ b * p := mul_nonneg hb0 hp0.le
          have hbp1 : b * p ≤ 1 := mul_le_one₀ hb1 hp0.le hp1.le
          have hsum : ∑ i, (ind A0 i + b * p * ind W i) = A0.card + b * p * W.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [ind]
          have hWp : p * W.card ≤ k := by
            have : (W.card : ℝ) ≤ U.card := by exact_mod_cast hWU
            have := mul_le_mul_of_nonneg_left this hp0.le
            linarith only [this, hl1U, hl]
          have hOkR : (O.card : ℝ) ≤ k := by exact_mod_cast hOk
          have hcardOR : (A0.card : ℝ) + B.card = O.card := by exact_mod_cast hcardO
          obtain ⟨A, hApos, hAk, hFA⟩ := hround (Fintype.card E) (fun i => ind A0 i + b * p * ind W i)
            (fun i => by
              have : (0:ℝ) ≤ ind A0 i := by unfold ind; split_ifs <;> norm_num
              have : (0:ℝ) ≤ ind W i := by unfold ind; split_ifs <;> norm_num
              show 0 ≤ ind A0 i + b * p * ind W i
              nlinarith only [this, hbp0, ‹(0:ℝ) ≤ ind A0 i›])
            (fun i => by
              show ind A0 i + b * p * ind W i ≤ 1
              by_cases hiW : i ∈ W
              · have : i ∉ A0 := fun h => Finset.disjoint_left.mp hdAW h hiW
                simp only [ind, this, hiW, if_true, if_false]; linarith only [hbp1]
              · simp only [ind, hiW, if_false, mul_zero, add_zero]; split_ifs <;> norm_num)
            (by
              rw [hsum]
              have := mul_le_mul_of_nonneg_left hWp hb0
              linarith only [this, hbk, hcardOR, hOkR])
            (Finset.card_le_univ _)
          have hAU : A ⊆ U := by
            intro i hi
            have := hApos i hi
            by_contra hiU
            have h1 : i ∉ A0 := fun h => hiU ((mA0 i).mp h).2
            have h2 : i ∉ W := fun h => hiU ((mW i).mp h).1
            simp only [ind, h1, h2, if_false, mul_zero, add_zero] at this
            exact lt_irrefl 0 this
          have happ := hOff.approx U A hAU hAk
          have hcb : (B.card : ℝ) * (c * τ / k) = b * c * τ := by rw [← hbk]; field_simp
          have hG : (1 - p) * τ - b * c * τ ≤ F f (fun i => ind A0 i + p * ind W i) := by
            have := mul_le_mul_of_nonneg_left hτO (sub_nonneg.mpr hp1.le)
            have := mul_nonneg hp0.le hfOW
            linarith only [s1, s2, hcb, this, ‹(1 - p) * τ ≤ (1 - p) * f O›]
          have hfin : b * (1 - p - c * b) * τ + (1 - b) * f A0 ≤ f A := by
            have := mul_le_mul_of_nonneg_left hG hb0
            linarith only [this, s3, hFA]
          have := mul_le_mul_of_nonneg_left hfin hα0.le
          linarith only [this, happ]
