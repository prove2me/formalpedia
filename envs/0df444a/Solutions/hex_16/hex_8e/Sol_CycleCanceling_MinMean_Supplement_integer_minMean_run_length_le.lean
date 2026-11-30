-- Prove2me | solution 1 for CycleCanceling.MinMean.Supplement.integer_minMean_run_length_le
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:38.895342+00:00
-- url     : https://prove2.me/submissions/566e5276-e199-4bb0-9e9c-cb8f24da5fcd

import Mathlib
import Definitions.hex_68.hex_dc.Def_CycleCanceling_MinMean_Algorithm

open CycleCanceling
open CycleCanceling.MinMean

/-- Theorem 3.7, p. 879, with its proof's explicit bound; C=0 terminates immediately. -/
theorem solution
    {V : Type*} [Fintype V] [DecidableEq V] (N : CircNetwork V)
    (hn : 2 ≤ Fintype.card V) (hm : Fintype.card V ≤ N.E.card)
    (hInt : ∀ v w, (v, w) ∈ N.E → ∃ z : ℤ, N.c v w = (z : ℝ))
    (C : ℕ) (hC : ∀ v w, (v, w) ∈ N.E → |N.c v w| ≤ (C : ℝ))
    (F : ℕ → V → V → ℝ) (K : ℕ) (hRun : IsMinMeanRun N F K) :
    if C = 0 then K = 0 else
      (K : ℝ) ≤ (N.E.card : ℝ) *
        ((Fintype.card V : ℝ) * Real.log ((Fintype.card V : ℝ) * (C : ℝ)) + 1) := by
          classical
          -- generic list facts
          have hZA : ∀ (s t : List V) (x : V),
              (s ++ x :: t).zip (s ++ x :: t).tail = (s ++ [x]).zip (s ++ [x]).tail ++ (x :: t).zip t := by
            intro s t x
            induction s with
            | nil => simp
            | cons y s ih =>
              cases s with
              | nil => simp
              | cons z s => simp_all
          have hZL : ∀ (t : List V) (y x z : V), (y :: t).getLast? = some z →
              (y :: t).zip (t ++ [x]) = (y :: t).zip t ++ [(z, x)] := by
            intro t
            induction t with
            | nil => intro y x z h; simp_all
            | cons u t ih => intro y x z h; simp_all
          have hSumC : ∀ (l : List (V × V)) (g : V × V → ℝ) (e : ℝ),
              (l.map (fun a => g a + e)).sum = (l.map g).sum + l.length * e := by
            intro l g e
            induction l with
            | nil => simp
            | cons a l ih => simp [ih]; ring
          have hLen : ∀ Γ : List V, (cycleArcs Γ).length = Γ.length := by
            intro Γ; simp [cycleArcs]
          have hTele : ∀ (Γ : List V) (g : V × V → ℝ) (p : V → ℝ),
              ((cycleArcs Γ).map (fun a => g a + p a.1 - p a.2)).sum = ((cycleArcs Γ).map g).sum := by
            intro Γ g p
            have h1 : ((cycleArcs Γ).map (fun a => p a.1)).sum = (Γ.map p).sum := by
              have : (cycleArcs Γ).map (fun a => p a.1) = ((cycleArcs Γ).map Prod.fst).map p := by
                simp [List.map_map]
              rw [this, cycleArcs, List.map_fst_zip (by simp)]
            have h2 : ((cycleArcs Γ).map (fun a => p a.2)).sum = (Γ.map p).sum := by
              have : (cycleArcs Γ).map (fun a => p a.2) = ((cycleArcs Γ).map Prod.snd).map p := by
                simp [List.map_map]
              rw [this, cycleArcs, List.map_snd_zip (by simp)]
              exact ((List.rotate_perm Γ 1).map p).sum_eq
            have h3 : ∀ l : List (V × V), (l.map (fun a => g a + p a.1 - p a.2)).sum =
                (l.map g).sum + (l.map (fun a => p a.1)).sum - (l.map (fun a => p a.2)).sum := by
              intro l; induction l with
              | nil => simp
              | cons a l ih => simp [ih]; ring
            rw [h3, h1, h2]; ring
          -- potentials
          have hPot : ∀ (f : V → V → ℝ) (e : ℝ),
              (∀ Γ', IsResidualCycle N f Γ' → 0 ≤ ((cycleArcs Γ').map (fun a => N.c a.1 a.2 + e)).sum) →
              ∃ p : V → ℝ, ∀ v w, (v, w) ∈ N.E → 0 < resCap N f v w → 0 ≤ N.c v w + p v - p w + e := by
            intro f e hcyc
            let R : V × V → Prop := fun a => a ∈ N.E ∧ 0 < resCap N f a.1 a.2
            let g : V × V → ℝ := fun a => N.c a.1 a.2 + e
            let W : List V → ℝ := fun l => ((l.zip l.tail).map g).sum
            let S : V → Set (List V) := fun v =>
              {P | P.Nodup ∧ (∀ a ∈ P.zip P.tail, R a) ∧ ∃ A, P = A ++ [v]}
            have hex : ∀ v, ∃ P ∈ S v, ∀ Q ∈ S v, W P ≤ W Q := by
              intro v
              apply Set.exists_min_image
              · apply (List.finite_length_le V (Fintype.card V)).subset
                intro P hP
                exact hP.1.length_le_card
              · exact ⟨[v], by simp, by simp, ⟨[], by simp⟩⟩
            choose P hPS hPmin using hex
            refine ⟨fun v => W (P v), ?_⟩
            intro v w hvw hres
            obtain ⟨hnd, hR, A, hA⟩ := hPS v
            show 0 ≤ N.c v w + W (P v) - W (P w) + e
            by_cases hw : w ∈ P v
            · obtain ⟨s, t, hst⟩ := List.append_of_mem hw
              have hz := hZA s t w
              rw [← hst] at hz
              have hQ : s ++ [w] ∈ S w := by
                refine ⟨?_, ?_, ⟨s, rfl⟩⟩
                · rw [hst] at hnd
                  exact hnd.sublist (List.Sublist.append_left (List.Sublist.cons_cons w (List.nil_sublist t)) s)
                · intro a ha; exact hR a (by rw [hz]; exact List.mem_append_left _ ha)
              have hlast : (w :: t).getLast? = some v := by
                have := congrArg List.getLast? (hst.symm.trans hA)
                simpa using this
              have harcs : cycleArcs (w :: t) = (w :: t).zip t ++ [(v, w)] := by
                rw [← hZL t w w v hlast]; simp [cycleArcs, List.rotate_cons_succ]
              have hcyc' := hcyc (w :: t) ⟨by simp, by rw [hst] at hnd; exact hnd.of_append_right, ?_⟩
              · rw [harcs] at hcyc'
                have hW : W (P v) = W (s ++ [w]) + ((w :: t).zip t |>.map g).sum := by
                  show (((P v).zip (P v).tail).map g).sum = _
                  rw [hz]; simp [W]
                have := hPmin w _ hQ
                simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
                  List.sum_nil] at hcyc'
                simp only [g] at hcyc' hW
                linarith
              · rw [harcs]
                intro a ha
                rcases List.mem_append.1 ha with ha | ha
                · exact hR a (by rw [hz]; exact List.mem_append_right _ ha)
                · simp at ha; subst ha; exact ⟨hvw, hres⟩
            · have hQ : P v ++ [w] ∈ S w := by
                refine ⟨?_, ?_, ⟨P v, rfl⟩⟩
                · rw [List.nodup_append]
                  refine ⟨hnd, List.nodup_singleton w, ?_⟩
                  intro a ha b hb; simp at hb; subst hb; rintro rfl; exact hw ha
                · intro a ha
                  rw [hA, List.append_assoc, List.singleton_append, hZA A [w] v, ← hA] at ha
                  rcases List.mem_append.1 ha with ha | ha
                  · exact hR a ha
                  · simp at ha; subst ha; exact ⟨hvw, hres⟩
              have hW : W (P v ++ [w]) = W (P v) + g (v, w) := by
                show (((P v ++ [w]).zip (P v ++ [w]).tail).map g).sum = _
                rw [hA, List.append_assoc, List.singleton_append, hZA A [w] v, ← hA]; simp [W]
              have := hPmin w _ hQ
              simp only [g] at hW
              linarith
          have hResCancel : ∀ (f : V → V → ℝ) (Γ : List V) v w,
              resCap N (cancel N f Γ) v w = resCap N f v w - cycleCap N f Γ * ((cycleArcs Γ).count (v, w) : ℝ)
                + cycleCap N f Γ * ((cycleArcs Γ).count (w, v) : ℝ) := by
            intro f Γ v w; simp only [resCap, cancel]; ring
          have hFold : ∀ (l : List (V × V)) (h : V × V → ℝ) (x : ℝ),
              l.foldr (fun b acc => min (h b) acc) x = x ∨
                ∃ b ∈ l, l.foldr (fun b acc => min (h b) acc) x = h b := by
            intro l h x
            induction l with
            | nil => simp
            | cons a l ih =>
              simp only [List.foldr_cons]
              rcases min_choice (h a) (l.foldr (fun b acc => min (h b) acc) x) with hm | hm
              · right; exact ⟨a, by simp, hm⟩
              · rw [hm]; rcases ih with ih | ⟨b, hb, ih⟩
                · left; exact ih
                · right; exact ⟨b, by simp [hb], ih⟩
          have hCap : ∀ (f : V → V → ℝ) (Γ : List V), Γ ≠ [] →
              ∃ b ∈ cycleArcs Γ, cycleCap N f Γ = resCap N f b.1 b.2 := by
            intro f Γ hΓ
            unfold cycleCap
            cases hc : cycleArcs Γ with
            | nil =>
              exact absurd (List.eq_nil_of_length_eq_zero
                (by have := hLen Γ; rw [hc] at this; simpa using this.symm)) hΓ
            | cons a l =>
              simp only
              rcases hFold l (fun b => resCap N f b.1 b.2) (resCap N f a.1 a.2) with h | ⟨b, hb, h⟩
              · exact ⟨a, by simp, h⟩
              · exact ⟨b, by simp [hb], h⟩
          have hCapNN : ∀ (f : V → V → ℝ) (Γ : List V), IsResidualCycle N f Γ → 0 ≤ cycleCap N f Γ := by
            intro f Γ hΓ
            obtain ⟨b, hb, h⟩ := hCap f Γ hΓ.1
            rw [h]; exact (hΓ.2.2 b hb).2.le
          have hCYC : ∀ (f : V → V → ℝ) (p : V → ℝ) (e : ℝ) (Γ : List V), IsResidualCycle N f Γ →
              (∀ v w, (v, w) ∈ N.E → 0 < resCap N f v w → -e ≤ N.c v w + p v - p w) →
              -e * Γ.length ≤ cycleCost N Γ := by
            intro f p e Γ hΓ hp
            have h1 := hTele Γ (fun a => N.c a.1 a.2 + e) p
            have h2 := hSumC (cycleArcs Γ) (fun a => N.c a.1 a.2) e
            have h3 : 0 ≤ ((cycleArcs Γ).map (fun a => N.c a.1 a.2 + e + p a.1 - p a.2)).sum := by
              apply List.sum_nonneg
              intro x hx
              obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
              have := hp a.1 a.2 (hΓ.2.2 a ha).1 (hΓ.2.2 a ha).2
              linarith
            rw [h1, h2, hLen] at h3
            unfold cycleCost; linarith
          have hINV : ∀ (f : V → V → ℝ) (Γ : List V) (p : V → ℝ) (e : ℝ), IsResidualCycle N f Γ →
              (∀ v w, (v, w) ∈ N.E → 0 < resCap N f v w → -e ≤ N.c v w + p v - p w) →
              (∀ a ∈ cycleArcs Γ, N.c a.1 a.2 + p a.1 - p a.2 ≤ e) →
              ∀ v w, (v, w) ∈ N.E → 0 < resCap N (cancel N f Γ) v w → -e ≤ N.c v w + p v - p w := by
            intro f Γ p e hΓ hp hle v w hvw hr
            rw [hResCancel] at hr
            have hδ := hCapNN f Γ hΓ
            by_cases hcnt : (cycleArcs Γ).count (w, v) = 0
            · have : 0 ≤ cycleCap N f Γ * ((cycleArcs Γ).count (v, w) : ℝ) :=
                mul_nonneg hδ (Nat.cast_nonneg _)
              rw [hcnt] at hr
              exact hp v w hvw (by push_cast at hr; linarith)
            · have hmem : (w, v) ∈ cycleArcs Γ := List.count_pos_iff.1 (Nat.pos_of_ne_zero hcnt)
              have := hle _ hmem
              have hanti := N.cost_antisymm v w hvw
              simp only at this
              linarith
          have hIntSum : ∀ l : List (V × V), (∀ a ∈ l, a ∈ N.E) →
              ∃ z : ℤ, (l.map (fun a => N.c a.1 a.2)).sum = z := by
            intro l hl
            induction l with
            | nil => exact ⟨0, by simp⟩
            | cons a l ih =>
              obtain ⟨z, hz⟩ := ih (fun b hb => hl b (by simp [hb]))
              obtain ⟨y, hy⟩ := hInt a.1 a.2 (hl a (by simp))
              exact ⟨y + z, by simp [hz, hy]⟩
          obtain ⟨_, hstep⟩ := hRun
          have hG : ∃ G : ℕ → List V, ∀ i < K, IsMinMeanResidualCycle N (F i) (G i) ∧
              cycleCost N (G i) < 0 ∧ F (i+1) = cancel N (F i) (G i) := by
            refine ⟨fun i => if h : i < K then Classical.choose (hstep i h) else [], ?_⟩
            intro i hi; simp only [dif_pos hi]; exact Classical.choose_spec (hstep i hi)
          obtain ⟨G, hG⟩ := hG
          have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
          have hlenpos : ∀ i < K, (0 : ℝ) < (G i).length := by
            intro i hi
            have := (hG i hi).1.1.1
            exact_mod_cast List.length_pos_iff.2 this
          have hlenle : ∀ i < K, ((G i).length : ℝ) ≤ Fintype.card V := by
            intro i hi; exact_mod_cast (hG i hi).1.1.2.1.length_le_card
          have hμdef : ∀ i < K, cycleCost N (G i) = meanCost N (G i) * (G i).length := by
            intro i hi; unfold meanCost; field_simp [(hlenpos i hi).ne']
          have hMinB : ∀ i < K, ∀ Γ', IsResidualCycle N (F i) Γ' →
              meanCost N (G i) * Γ'.length ≤ cycleCost N Γ' := by
            intro i hi Γ' hΓ'
            have h1 := (hG i hi).1.2 Γ' hΓ'
            have hl : (0 : ℝ) < Γ'.length := by exact_mod_cast List.length_pos_iff.2 hΓ'.1
            unfold meanCost at h1 ⊢
            rwa [le_div_iff₀ hl] at h1
          have hPotI : ∀ i < K, ∃ p : V → ℝ, ∀ v w, (v, w) ∈ N.E → 0 < resCap N (F i) v w →
              meanCost N (G i) ≤ N.c v w + p v - p w := by
            intro i hi
            obtain ⟨p, hp⟩ := hPot (F i) (-meanCost N (G i)) (by
              intro Γ' hΓ'
              rw [hSumC, hLen]
              have := hMinB i hi Γ' hΓ'
              unfold cycleCost at this; linarith)
            exact ⟨p, fun v w h1 h2 => by have := hp v w h1 h2; linarith⟩
          have hTight : ∀ i < K, ∀ p : V → ℝ, (∀ v w, (v, w) ∈ N.E → 0 < resCap N (F i) v w →
              meanCost N (G i) ≤ N.c v w + p v - p w) →
              ∀ a ∈ cycleArcs (G i), N.c a.1 a.2 + p a.1 - p a.2 ≤ meanCost N (G i) := by
            intro i hi p hp a ha
            have hres := (hG i hi).1.1
            have h1 := hTele (G i) (fun a => N.c a.1 a.2 - meanCost N (G i)) p
            have h2 := hSumC (cycleArcs (G i)) (fun a => N.c a.1 a.2) (- meanCost N (G i))
            have h3 := List.single_le_sum (l := (cycleArcs (G i)).map
                (fun a => N.c a.1 a.2 - meanCost N (G i) + p a.1 - p a.2)) (by
              intro x hx
              obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
              have := hp b.1 b.2 (hres.2.2 b hb).1 (hres.2.2 b hb).2
              linarith) _ (List.mem_map_of_mem ha)
            simp only [sub_eq_add_neg] at h1 h3
            rw [h1, h2, hLen] at h3
            have := hμdef i hi
            unfold cycleCost at this
            simp only [sub_eq_add_neg] at this ⊢
            linarith
          have hMono : ∀ j, j + 1 < K → meanCost N (G j) ≤ meanCost N (G (j+1)) := by
            intro j hj
            obtain ⟨p, hp⟩ := hPotI j (by omega)
            have hneg : meanCost N (G j) < 0 := by
              unfold meanCost; exact div_neg_of_neg_of_pos (hG j (by omega)).2.1 (hlenpos j (by omega))
            have hinv := hINV (F j) (G j) p (-meanCost N (G j)) (hG j (by omega)).1.1
              (fun v w h1 h2 => by have := hp v w h1 h2; linarith)
              (fun a ha => by have := hTight j (by omega) p hp a ha; linarith)
            rw [← (hG j (by omega)).2.2] at hinv
            have := hCYC (F (j+1)) p _ (G (j+1)) (hG (j+1) hj).1.1 hinv
            have h2 := hμdef (j+1) hj
            have h3 := hlenpos (j+1) hj
            nlinarith
          have hMonoLe : ∀ i j, i ≤ j → j < K → meanCost N (G i) ≤ meanCost N (G j) := by
            intro i j hij
            induction j, hij using Nat.le_induction with
            | base => intro _; exact le_refl _
            | succ j hij ih => intro hj; exact (ih (by omega)).trans (hMono j hj)
          have hContract : ∀ i, i + N.E.card < K →
              (1 - 1 / (Fintype.card V : ℝ)) * meanCost N (G i) ≤ meanCost N (G (i + N.E.card)) := by
            intro i hiK
            obtain ⟨p, hp⟩ := hPotI i (by omega)
            set e := -meanCost N (G i) with he
            have hepos : 0 < e := by
              have : meanCost N (G i) < 0 := by
                unfold meanCost; exact div_neg_of_neg_of_pos (hG i (by omega)).2.1 (hlenpos i (by omega))
              linarith
            let Adm : ℕ → Finset (V × V) := fun j => N.E.filter
              (fun a => 0 < resCap N (F j) a.1 a.2 ∧ N.c a.1 a.2 + p a.1 - p a.2 < 0)
            have key : ∀ t, t ≤ N.E.card + 1 →
                (∃ j, i ≤ j ∧ j < i + t ∧
                  (1 - 1 / (Fintype.card V : ℝ)) * meanCost N (G i) ≤ meanCost N (G j)) ∨
                ((∀ v w, (v, w) ∈ N.E → 0 < resCap N (F (i+t)) v w → -e ≤ N.c v w + p v - p w) ∧
                  (Adm (i+t)).card + t ≤ N.E.card) := by
              intro t
              induction t with
              | zero =>
                intro _; right
                refine ⟨fun v w h1 h2 => by have := hp v w h1 h2; linarith, ?_⟩
                simp only [Adm, add_zero]; exact Finset.card_filter_le _ _
              | succ t ih =>
                intro ht
                rcases ih (by omega) with ⟨j, h1, h2, h3⟩ | ⟨hinv, hcard⟩
                · left; exact ⟨j, h1, by omega, h3⟩
                · have hk : i + t < K := by omega
                  have hres := (hG (i+t) hk).1.1
                  have hF := (hG (i+t) hk).2.2
                  by_cases hadm : ∀ a ∈ cycleArcs (G (i+t)), N.c a.1 a.2 + p a.1 - p a.2 < 0
                  · right
                    rw [show i + (t+1) = i + t + 1 by omega]
                    have hinv' := hINV _ _ p e hres hinv (fun a ha => by have := hadm a ha; linarith)
                    rw [← hF] at hinv'
                    refine ⟨hinv', ?_⟩
                    have hzero : ∀ a1 a2, (a1, a2) ∈ N.E → N.c a1 a2 + p a1 - p a2 < 0 →
                        (cycleArcs (G (i+t))).count (a2, a1) = 0 := by
                      intro a1 a2 haE hneg
                      by_contra hc
                      have hmem := List.count_pos_iff.1 (Nat.pos_of_ne_zero hc)
                      have := hadm _ hmem
                      have hanti := N.cost_antisymm a1 a2 haE
                      simp only at this
                      linarith
                    have hδ := hCapNN _ _ hres
                    have hsub : Adm (i+t+1) ⊂ Adm (i+t) := by
                      rw [Finset.ssubset_iff_of_subset]
                      · obtain ⟨⟨b1, b2⟩, hb, hbcap⟩ := hCap (F (i+t)) _ hres.1
                        refine ⟨(b1, b2), ?_, ?_⟩
                        · simp only [Adm, Finset.mem_filter]
                          exact ⟨(hres.2.2 _ hb).1, (hres.2.2 _ hb).2, hadm _ hb⟩
                        · simp only [Adm, Finset.mem_filter, hF, hResCancel, not_and]
                          intro hbE hpos
                          rw [hzero b1 b2 hbE (hadm _ hb)] at hpos
                          have h1 : (1 : ℝ) ≤ ((cycleArcs (G (i+t))).count (b1, b2) : ℝ) := by
                            exact_mod_cast List.count_pos_iff.2 hb
                          simp only at hbcap
                          rw [← hbcap] at hpos
                          push_cast at hpos
                          intro _
                          nlinarith
                      · rintro ⟨a1, a2⟩ ha
                        simp only [Adm, Finset.mem_filter, hF, hResCancel] at ha ⊢
                        obtain ⟨haE, hpos, hneg⟩ := ha
                        rw [hzero a1 a2 haE hneg] at hpos
                        refine ⟨haE, ?_, hneg⟩
                        have : 0 ≤ cycleCap N (F (i+t)) (G (i+t)) *
                            ((cycleArcs (G (i+t))).count (a1, a2) : ℝ) := mul_nonneg hδ (Nat.cast_nonneg _)
                        push_cast at hpos
                        linarith
                    have := Finset.card_lt_card hsub
                    omega
                  · left
                    refine ⟨i + t, by omega, by omega, ?_⟩
                    push_neg at hadm
                    obtain ⟨a, ha, ha0⟩ := hadm
                    have h1 := hTele (G (i+t)) (fun a => N.c a.1 a.2 + e) p
                    have h2 := hSumC (cycleArcs (G (i+t))) (fun a => N.c a.1 a.2) e
                    have h3 := List.single_le_sum (l := (cycleArcs (G (i+t))).map
                        (fun a => N.c a.1 a.2 + e + p a.1 - p a.2)) (by
                      intro x hx
                      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
                      have := hinv b.1 b.2 (hres.2.2 b hb).1 (hres.2.2 b hb).2
                      linarith) _ (List.mem_map_of_mem ha)
                    rw [h1, h2, hLen] at h3
                    have hμ := hμdef (i+t) hk
                    unfold cycleCost at hμ
                    have hl := hlenpos (i+t) hk
                    have hln := hlenle (i+t) hk
                    have h4 : e ≤ (meanCost N (G (i+t)) + e) * (G (i+t)).length := by nlinarith
                    have h5 : e / (G (i+t)).length ≤ meanCost N (G (i+t)) + e := by
                      rwa [div_le_iff₀ hl]
                    have h6 : e / (Fintype.card V : ℝ) ≤ e / (G (i+t)).length :=
                      div_le_div_of_nonneg_left hepos.le hl hln
                    have h7 : (1 - 1 / (Fintype.card V : ℝ)) * meanCost N (G i) =
                        -e + e / (Fintype.card V : ℝ) := by rw [he]; ring
                    linarith
            rcases key (N.E.card + 1) le_rfl with ⟨j, h1, h2, h3⟩ | ⟨_, hcard⟩
            · exact h3.trans (hMonoLe j (i + N.E.card) (by omega) hiK)
            · omega
          have hlow : ∀ i < K, -(C : ℝ) ≤ meanCost N (G i) := by
            intro i hi
            have hres := (hG i hi).1.1
            have h2 := hSumC (cycleArcs (G i)) (fun a => N.c a.1 a.2) (C : ℝ)
            have h3 : 0 ≤ ((cycleArcs (G i)).map (fun a => N.c a.1 a.2 + (C : ℝ))).sum := by
              apply List.sum_nonneg
              intro x hx
              obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
              have := hC a.1 a.2 (hres.2.2 a ha).1
              have := (abs_le.1 this).1
              linarith
            rw [h2, hLen] at h3
            have hμ := hμdef i hi
            unfold cycleCost at hμ
            have hl := hlenpos i hi
            nlinarith
          have hup : ∀ i < K, meanCost N (G i) ≤ -1 / (Fintype.card V : ℝ) := by
            intro i hi
            have hres := (hG i hi).1.1
            obtain ⟨z, hz⟩ := hIntSum (cycleArcs (G i)) (fun a ha => (hres.2.2 a ha).1)
            have hneg := (hG i hi).2.1
            unfold cycleCost at hneg
            rw [hz] at hneg
            have hz1 : (z : ℝ) ≤ -1 := by
              have : z < 0 := by exact_mod_cast hneg
              have : z ≤ -1 := by omega
              exact_mod_cast this
            have hl := hlenpos i hi
            have hln := hlenle i hi
            unfold meanCost cycleCost
            rw [hz, div_le_div_iff₀ hl hnpos]
            nlinarith
          split_ifs with hC0
          · by_contra hK
            have h0 : 0 < K := Nat.pos_of_ne_zero hK
            have h1 := hlow 0 h0
            have h2 := hup 0 h0
            rw [hC0] at h1
            have : (0 : ℝ) < 1 / (Fintype.card V : ℝ) := by positivity
            simp at h1
            linarith [show -1 / (Fintype.card V : ℝ) = -(1 / (Fintype.card V : ℝ)) by ring]
          · have hCpos : (1 : ℝ) ≤ C := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hC0
            have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 1 ≤ Fintype.card V)
            have hnC : (1 : ℝ) ≤ (Fintype.card V : ℝ) * C := by nlinarith
            have hlog0 : 0 ≤ Real.log ((Fintype.card V : ℝ) * C) := Real.log_nonneg hnC
            have hmpos : 0 < N.E.card := by omega
            rcases Nat.eq_zero_or_pos K with hK | hK
            · rw [hK]; push_cast; positivity
            set m := N.E.card with hmdef
            set n := Fintype.card V with hndef
            set L := K - 1 with hL
            set k := L / m with hk
            have hpow : ∀ k', m * k' ≤ L →
                (1 - 1 / (n : ℝ)) ^ k' * meanCost N (G 0) ≤ meanCost N (G (m * k')) := by
              intro k'
              induction k' with
              | zero => intro _; simp
              | succ k' ih =>
                intro hk'
                have h1 := ih (by nlinarith)
                have h2 := hContract (m * k') (by rw [Nat.mul_succ] at hk'; omega)
                have hq : 0 ≤ 1 - 1 / (n : ℝ) := by
                  rw [sub_nonneg, div_le_one hnpos]; exact hn1
                rw [Nat.mul_succ, pow_succ]
                calc (1 - 1 / (n : ℝ)) ^ k' * (1 - 1 / (n : ℝ)) * meanCost N (G 0)
                    = (1 - 1 / (n : ℝ)) * ((1 - 1 / (n : ℝ)) ^ k' * meanCost N (G 0)) := by ring
                  _ ≤ (1 - 1 / (n : ℝ)) * meanCost N (G (m * k')) := mul_le_mul_of_nonneg_left h1 hq
                  _ ≤ _ := h2
            have hmk : m * k ≤ L := Nat.mul_div_le L m
            have hA := hpow k hmk
            have hB := hMonoLe (m * k) L hmk (by omega)
            have hC1 := hup L (by omega)
            have hD := hlow 0 hK
            have hq : 0 ≤ 1 - 1 / (n : ℝ) := by
              rw [sub_nonneg, div_le_one hnpos]; exact hn1
            have hqk : 0 ≤ (1 - 1 / (n : ℝ)) ^ k := pow_nonneg hq k
            have hE : 1 / (n : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ k * C := by
              have : (1 - 1 / (n : ℝ)) ^ k * (-(C : ℝ)) ≤ (1 - 1 / (n : ℝ)) ^ k * meanCost N (G 0) :=
                mul_le_mul_of_nonneg_left hD hqk
              have h' : -1 / (n : ℝ) = -(1 / (n : ℝ)) := by ring
              linarith
            have hexp : (1 - 1 / (n : ℝ)) ^ k ≤ Real.exp (-((k : ℝ) / n)) := by
              have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
                have := Real.add_one_le_exp (-(1 / (n : ℝ))); linarith
              calc (1 - 1 / (n : ℝ)) ^ k ≤ Real.exp (-(1 / (n : ℝ))) ^ k := pow_le_pow_left₀ hq h1 k
                _ = Real.exp (-((k : ℝ) / n)) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
            have hF1 : 1 / (n : ℝ) ≤ Real.exp (-((k : ℝ) / n)) * C := by
              have : (1 - 1 / (n : ℝ)) ^ k * C ≤ Real.exp (-((k : ℝ) / n)) * C :=
                mul_le_mul_of_nonneg_right hexp (by linarith)
              linarith
            have hF2 : Real.exp ((k : ℝ) / n) ≤ (n : ℝ) * C := by
              rw [Real.exp_neg] at hF1
              have hpos := Real.exp_pos ((k : ℝ) / n)
              rw [div_le_iff₀ hnpos] at hF1
              have : 1 ≤ (Real.exp ((k : ℝ) / n))⁻¹ * C * n := hF1
              have h2 : Real.exp ((k : ℝ) / n) * ((Real.exp ((k : ℝ) / n))⁻¹ * C * n) = C * n := by
                field_simp
              nlinarith
            have hF3 : (k : ℝ) / n ≤ Real.log ((n : ℝ) * C) :=
              (Real.le_log_iff_exp_le (by linarith)).2 hF2
            have hF4 : (k : ℝ) ≤ n * Real.log ((n : ℝ) * C) := by
              rwa [div_le_iff₀ hnpos, mul_comm] at hF3
            have hKnat : K ≤ m * k + m := by
              have h1 : m * k + L % m = L := Nat.div_add_mod L m
              have h2 : L % m < m := Nat.mod_lt L hmpos
              have h3 : L = K - 1 := rfl
              omega
            have hKr : (K : ℝ) ≤ (m : ℝ) * k + m := by exact_mod_cast hKnat
            have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
            nlinarith
