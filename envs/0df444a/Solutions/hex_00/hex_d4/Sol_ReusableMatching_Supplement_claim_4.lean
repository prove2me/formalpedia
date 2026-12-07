-- Prove2me | solution 1 for ReusableMatching.Supplement.claim_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:06:16.365926+00:00
-- url     : https://prove2.me/submissions/7c961a1f-35bd-44c9-97cc-b5583bc0f87a

import Mathlib
import Definitions.hex_8e.hex_9d.Def_ReusableMatching_Supplement_OPDMatching

open ReusableMatching
open ReusableMatching.Supplement

set_option autoImplicit false

/-- **Claim 4** of Delong et al., arXiv:2110.07084v2, p.24.

For a vertex proposed in round `j`, the sum of its `α` assignments in the preceding rental window
is bounded below by the two portions determined by `φⁱ_j`.  The constants satisfy exactly the
standing condition `β₁ ≥ β₂` from p.23.

**Formalization Note.** The paper numbers rounds from 1.  With zero-based rounds, its window
`max {j-d+1,1} ≤ t ≤ j-1` is the subtraction-free filter `t < j ∧ j < t+d`.  The probabilities
`p`, `q`, and `Δμ` are exact probabilities of Algorithm 2 on the supplied proposal history.
The paper states the claim for the proposals `Q₁,…,Q_n` chosen by OPD; here `Q` is an arbitrary
list of proposals of size at most two (empty rounds allowed), which contains OPD's sequence
`OPDProposals I select` as a special case.  The proof on p.24 uses only the dual rule and the
OCR guarantee `Δμⁱ_t ≥ qⁱ_t/2`, not how `Q` was chosen. -/
theorem solution {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (I : ReusableMatching.OBMRRInstance V n) (β1 β2 : ℝ) (hβ : β2 ≤ β1)
    (Q : List (Proposal V)) (i : V) (j : ℕ)
    (hj : j < Q.length) (hi : i ∈ proposalAt Q j) :
    (∑ t ∈ (Finset.range j).filter (fun t => j < t + I.d),
        opdAlpha I.r I.d β1 β2 Q i t) ≥
      (1 - β1) * I.r i * opdPhi I.d Q i j +
        (1 - β2) * I.r i * (1 - availableProbability I.d Q i j - opdPhi I.d Q i j) := by
          classical
          obtain ⟨d, hd_def⟩ : ∃ d, d = I.d := ⟨_, rfl⟩
          rw [← hd_def]
          have hd1 : 1 ≤ d := hd_def ▸ I.one_le_d
          have hAdvTau : ∀ (s : OCRState V) tau' sel, (advanceOCR d s tau' sel).tau = tau' := fun _ _ _ => rfl
          have hAdvRound : ∀ (s : OCRState V) tau' sel, (advanceOCR d s tau' sel).round = s.round + 1 :=
            fun _ _ _ => rfl
          have hAdvM : ∀ (s : OCRState V) tau' sel, (advanceOCR d s tau' sel).matchedAt =
              s.matchedAt ++ [match sel with
                | some i => if ocrAvailable d s i then some i else none
                | none => none] := fun _ _ _ => rfl
          have hmemO : ∀ (q : Proposal V) v, v ∈ orderedProposal q → v ∈ q.vertices := by
            intro q v hv; simpa [orderedProposal] using hv
          have hStep : ∀ (s : OCRState V) (q : Proposal V) (c : OCRCoins),
              (ocrStep d s q c).round = s.round + 1 ∧
              ∃ x : Option V, (ocrStep d s q c).matchedAt = s.matchedAt ++ [x] ∧
                ∀ v, x = some v → v ∈ q.vertices ∧ ocrAvailable d s v := by
            intro s q c
            have key : ∀ (sel : Option V), (∀ v, sel = some v → v ∈ q.vertices) → ∀ tau',
                (advanceOCR d s tau' sel).round = s.round + 1 ∧
                ∃ x : Option V, (advanceOCR d s tau' sel).matchedAt = s.matchedAt ++ [x] ∧
                ∀ v, x = some v → v ∈ q.vertices ∧ ocrAvailable d s v := by
              intro sel hsel tau'
              refine ⟨rfl, _, hAdvM _ _ _, ?_⟩
              intro v hv
              rcases sel with _ | w
              · simp at hv
              · change (if _ then _ else _) = _ at hv
                split_ifs at hv with hav
                · simp only [Option.some.injEq] at hv
                  subst hv; exact ⟨hsel _ rfl, hav⟩
            have hO := hmemO q
            have hcases : ∀ l : List V, l = [] ∨ (∃ a, l = [a]) ∨ ∃ a b rest, l = a :: b :: rest := by
              intro l; rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp
            obtain h | ⟨a, h⟩ | ⟨a, b, rest, h⟩ := hcases (orderedProposal q)
            · simp only [ocrStep, h]
              exact key _ (by simp) _
            · simp only [ocrStep, h]
              exact key _ (by intro v hv; simp only [Option.some.injEq] at hv; subst hv; exact hO _ (by simp [h])) _
            · simp only [ocrStep, h]
              have hbv : ∀ bb v, bitVertex [a, b] bb = some v → v ∈ q.vertices := by
                intro bb v hv
                cases bb <;> simp [bitVertex] at hv <;> subst hv <;> exact hO _ (by simp [h])
              split_ifs <;> refine key _ ?_ _ <;> intro v hv <;> (repeat' split at hv) <;> exact hbv _ _ hv
          have hApp : ∀ (Q1 : List (Proposal V)) (s : OCRState V) (Q2 : List (Proposal V))
              (c1 c2 : List OCRCoins), Q1.length = c1.length →
              ocrRunList d s (Q1 ++ Q2) (c1 ++ c2) = ocrRunList d (ocrRunList d s Q1 c1) Q2 c2 := by
            intro Q1
            induction Q1 with
            | nil =>
              intro s Q2 c1 c2 h
              cases c1 with
              | nil => cases Q2 <;> cases c2 <;> rfl
              | cons _ _ => simp at h
            | cons q Q1 ih =>
              intro s Q2 c1 c2 h
              cases c1 with
              | nil => simp at h
              | cons c c1 =>
                simp only [List.cons_append, ocrRunList]
                exact ih _ _ _ _ (by simpa using h)
          obtain ⟨N, hN⟩ : ∃ N, N = Q.length := ⟨_, rfl⟩
          obtain ⟨st, hst⟩ : ∃ st : ℕ → (Fin Q.length → OCRCoins) → OCRState V,
              ∀ k ω, st k ω = ocrRunList d (initialOCRState V) (Q.take k) ((List.ofFn ω).take k) :=
            ⟨_, fun _ _ => rfl⟩
          have hS1 : ∀ k (hk : k < Q.length) ω,
              st (k+1) ω = ocrStep d (st k ω) (Q[k]) (ω ⟨k, hk⟩) := by
            intro k hk ω
            rw [hst, hst, List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hk,
              List.getElem?_eq_getElem (by simpa using hk)]
            rw [hApp _ _ _ _ _ (by simp only [List.length_take, List.length_ofFn])]
            simp only [Option.toList_some, List.getElem_ofFn]
            rfl
          have hS0 : ∀ k ω, (st k ω).round = min k Q.length ∧
              (st k ω).matchedAt.length = min k Q.length := by
            intro k ω
            induction k with
            | zero => simp [hst, ocrRunList, initialOCRState]
            | succ k ih =>
              by_cases hk : k < Q.length
              · rw [hS1 k hk]
                obtain ⟨h1, x, h2, -⟩ := hStep (st k ω) (Q[k]) (ω ⟨k, hk⟩)
                rw [h1, h2]; simp [ih.1, ih.2]; omega
              · have : st (k+1) ω = st k ω := by
                  have e1 : Q.take (k+1) = Q := List.take_of_length_le (by omega)
                  have e2 : Q.take k = Q := List.take_of_length_le (by omega)
                  have e3 : (List.ofFn ω).take (k+1) = List.ofFn ω :=
                    List.take_of_length_le (by simp only [List.length_ofFn]; omega)
                  have e4 : (List.ofFn ω).take k = List.ofFn ω :=
                    List.take_of_length_le (by simp only [List.length_ofFn]; omega)
                  rw [hst, hst, e1, e2, e3, e4]
                rw [this, ih.1, ih.2]; omega
          have hSN : ∀ ω, st Q.length ω = OCRRun d Q ω := by
            intro ω
            rw [hst, List.take_of_length_le le_rfl, List.take_of_length_le (by simp)]
            rfl
          have hPre : ∀ ω m k, ∃ l, (st (k+m) ω).matchedAt = (st k ω).matchedAt ++ l := by
            intro ω m
            induction m with
            | zero => intro k; exact ⟨[], by simp⟩
            | succ m ih =>
              intro k
              obtain ⟨l, hl⟩ := ih k
              by_cases hk : k + m < Q.length
              · rw [← add_assoc, hS1 _ hk]
                obtain ⟨-, x, h2, -⟩ := hStep (st (k+m) ω) (Q[k+m]) (ω ⟨k+m, hk⟩)
                exact ⟨l ++ [x], by rw [h2, hl]; simp⟩
              · refine ⟨l, ?_⟩
                have e1 : Q.take (k+(m+1)) = Q := List.take_of_length_le (by omega)
                have e2 : Q.take (k+m) = Q := List.take_of_length_le (by omega)
                have e3 : (List.ofFn ω).take (k+(m+1)) = List.ofFn ω :=
                  List.take_of_length_le (by simp only [List.length_ofFn]; omega)
                have e4 : (List.ofFn ω).take (k+m) = List.ofFn ω :=
                  List.take_of_length_le (by simp only [List.length_ofFn]; omega)
                rw [← hl, hst, hst, e1, e2, e3, e4]
          have hPfx : ∀ ω k s, s < k → k ≤ Q.length →
              (OCRRun d Q ω).matchedAt[s]? = (st k ω).matchedAt[s]? := by
            intro ω k s hs hk
            obtain ⟨l, hl⟩ := hPre ω (Q.length - k) k
            rw [← hSN, show Q.length = k + (Q.length - k) by omega, hl,
              List.getElem?_append_left (by rw [(hS0 k ω).2]; omega)]
          -- decision at round t
          have hDec : ∀ ω t (ht : t < Q.length), ∃ x : Option V,
              (OCRRun d Q ω).matchedAt[t]? = some x ∧
              (st (t+1) ω).matchedAt = (st t ω).matchedAt ++ [x] ∧
              ∀ v, x = some v → v ∈ Q[t].vertices ∧ ocrAvailable d (st t ω) v := by
            intro ω t ht
            obtain ⟨-, x, h2, h3⟩ := hStep (st t ω) (Q[t]) (ω ⟨t, ht⟩)
            refine ⟨x, ?_, by rw [hS1 t ht]; exact h2, h3⟩
            rw [hPfx ω (t+1) t (by omega) (by omega), hS1 t ht, h2,
              List.getElem?_append_right (by rw [(hS0 t ω).2]; omega)]
            simp [(hS0 t ω).2, min_eq_left ht.le]
          have hAvEq : ∀ ω t, t ≤ Q.length →
              (availableAt d (OCRRun d Q ω).matchedAt i t ↔ ocrAvailable d (st t ω) i) := by
            intro ω t ht
            unfold availableAt ocrAvailable
            rw [(hS0 t ω).1, min_eq_left ht]
            constructor
            · intro h s hs hm; exact h s hs (by rw [hPfx ω t s hs ht]; exact hm)
            · intro h s hs hm; exact h s hs (by rw [← hPfx ω t s hs ht]; exact hm)
          have hR2 : ∀ ω t v, (OCRRun d Q ω).matchedAt[t]? = some (some v) →
              v ∈ proposalAt Q t ∧ availableAt d (OCRRun d Q ω).matchedAt v t := by
            intro ω t v hm
            have ht : t < Q.length := by
              have := (List.getElem?_eq_some_iff.mp hm).1
              rw [← hSN, (hS0 _ ω).2] at this; omega
            obtain ⟨x, hx1, -, hx3⟩ := hDec ω t ht
            rw [hx1] at hm
            simp only [Option.some.injEq] at hm
            obtain ⟨h1, h2⟩ := hx3 v hm
            refine ⟨by simp [proposalAt, List.getElem?_eq_getElem ht, h1], ?_⟩
            unfold availableAt; unfold ocrAvailable at h2
            rw [(hS0 t ω).1, min_eq_left ht.le] at h2
            intro s hs hm'; exact h2 s hs (by rw [← hPfx ω t s hs ht.le]; exact hm')
          have hDep : ∀ k ω ω', (∀ r : Fin Q.length, r.val < k → ω r = ω' r) → st k ω = st k ω' := by
            intro k ω ω' h
            have : (List.ofFn ω).take k = (List.ofFn ω').take k := by
              apply List.ext_getElem (by simp)
              intro m h1 h2
              simp only [List.getElem_take, List.getElem_ofFn]
              simp only [List.length_take, List.length_ofFn] at h1
              exact h ⟨m, by omega⟩ (by simp; omega)
            rw [hst, hst, this]
          obtain ⟨fl, hfl⟩ : ∃ fl : OCRCoins → OCRCoins, ∀ c, fl c = ⟨c.sender, !c.first, c.second⟩ :=
            ⟨_, fun _ => rfl⟩
          have hflfl : ∀ c, fl (fl c) = c := by intro c; rw [hfl, hfl]; cases c; simp
          obtain ⟨sw, hsw1, hsw2, hsw3⟩ : ∃ sw : OCRStatus → OCRStatus, sw .unknown = .unknown ∧
              sw .selected = .notSelected ∧ sw .notSelected = .selected :=
            ⟨fun x => match x with
              | .unknown => .unknown | .selected => .notSelected | .notSelected => .selected, rfl, rfl, rfl⟩
          obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → (Fin Q.length → OCRCoins) → (Fin Q.length → OCRCoins),
              ∀ t ω r, σ t ω r = if t < r.val + d then fl (ω r) else ω r := ⟨_, fun _ _ _ => rfl⟩
          have hσσ : ∀ t ω, σ t (σ t ω) = ω := by
            intro t ω; funext r; rw [hσ, hσ]; split_ifs <;> simp [hflfl]
          have hcases : ∀ l : List V, l = [] ∨ (∃ a, l = [a]) ∨ ∃ a b rest, l = a :: b :: rest := by
            intro l; rcases l with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp
          have hTauFar : ∀ (s : OCRState V) q c v u, s.round + d ≤ u →
              (ocrStep d s q c).tau v u = s.tau v u := by
            intro s q c v u hu
            obtain h | ⟨a, h⟩ | ⟨a, b, rest, h⟩ := hcases (orderedProposal q)
            · simp only [ocrStep, h, hAdvTau]
            · simp only [ocrStep, h, hAdvTau, setTauInterval]
              split_ifs <;> first | rfl | omega
            · obtain ⟨sn, f, sc⟩ := c
              cases sn <;> cases f <;> cases sc <;>
                simp only [ocrStep, h, bitVertex] <;>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, hAdvTau, setTauInterval, zero_add] <;>
                split_ifs <;> first | rfl | omega
          have hTauSw : ∀ (s s' : OCRState V) q c, s.round = s'.round → ∀ v u, s.round < u →
              u < s.round + d → s'.tau v u = sw (s.tau v u) →
              (ocrStep d s' q (fl c)).tau v u = sw ((ocrStep d s q c).tau v u) := by
            intro s s' q c hr v u h1 h2 h3
            obtain h | ⟨a, h⟩ | ⟨a, b, rest, h⟩ := hcases (orderedProposal q)
            · simp only [ocrStep, h, hAdvTau]; exact h3
            · simp only [ocrStep, h, hAdvTau, setTauInterval, ← hr]
              split_ifs <;> (try simp only [hsw1, hsw2, hsw3]) <;> first | rfl | exact h3 | omega | trace_state
            · obtain ⟨sn, f, sc⟩ := c
              cases sn <;> cases f <;> cases sc <;>
                simp only [ocrStep, h, bitVertex, hfl, ← hr] <;>
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, hAdvTau, setTauInterval, zero_add] <;>
                split_ifs <;> (try simp only [hsw1, hsw2, hsw3]) <;> (try subst_vars) <;> first | rfl | exact h3 | omega | (simp at *) | trace_state
          have hStop : ∀ k ω, Q.length ≤ k → st (k+1) ω = st k ω := by
            intro k ω hk
            have e1 : Q.take (k+1) = Q := List.take_of_length_le (by omega)
            have e2 : Q.take k = Q := List.take_of_length_le (by omega)
            have e3 : (List.ofFn ω).take (k+1) = List.ofFn ω :=
              List.take_of_length_le (by simp only [List.length_ofFn]; omega)
            have e4 : (List.ofFn ω).take k = List.ofFn ω :=
              List.take_of_length_le (by simp only [List.length_ofFn]; omega)
            rw [hst, hst, e1, e2, e3, e4]
          have hTauInv : ∀ t ω k, ∀ v u, t ≤ u → k ≤ u →
              (st k (σ t ω)).tau v u = sw ((st k ω).tau v u) := by
            intro t ω k
            induction k with
            | zero =>
              intro v u _ _
              rw [hst, hst]; simp [ocrRunList, initialOCRState, hsw1]
            | succ k ih =>
              intro v u htu hku
              by_cases hk : k < Q.length
              · rw [hS1 k hk, hS1 k hk]
                have hr : (st k ω).round = k := by rw [(hS0 k ω).1]; omega
                have hr' : (st k (σ t ω)).round = k := by rw [(hS0 k _).1]; omega
                rw [hσ]
                by_cases hf : t < k + d
                · rw [if_pos hf]
                  by_cases hu : u < k + d
                  · exact hTauSw (st k ω) (st k (σ t ω)) _ _ (by rw [hr, hr']) v u (by rw [hr]; omega)
                      (by rw [hr]; omega) (ih v u (by omega) (by omega))
                  · rw [hTauFar _ _ _ _ _ (by rw [hr']; omega), hTauFar _ _ _ _ _ (by rw [hr]; omega)]
                    exact ih v u (by omega) (by omega)
                · rw [if_neg hf]
                  rw [hTauFar _ _ _ _ _ (by rw [hr']; omega), hTauFar _ _ _ _ _ (by rw [hr]; omega)]
                  exact ih v u (by omega) (by omega)
              · rw [hStop k _ (by omega), hStop k _ (by omega)]
                exact ih v u htu (by omega)
          have hChoose : ∀ (s s' : OCRState V) (q : Proposal V) c, s.round = s'.round →
              q.vertices.card = 2 → i ∈ q.vertices →
              (∀ v, s'.tau v s.round = sw (s.tau v s.round)) → ocrAvailable d s i →
              ocrAvailable d s' i →
              ∀ x x', (ocrStep d s q c).matchedAt = s.matchedAt ++ [x] →
                (ocrStep d s' q (fl c)).matchedAt = s'.matchedAt ++ [x'] →
                (x = some i ↔ ¬ x' = some i) := by
            intro s s' q c hr hc hiq htau hav hav' x x' hx hx'
            have hlen : (orderedProposal q).length = 2 := by simp [orderedProposal, hc]
            have hnd : (orderedProposal q).Nodup := Finset.sort_nodup _ _
            have hio : i ∈ orderedProposal q := by simpa [orderedProposal] using hiq
            obtain ⟨a, b, h⟩ : ∃ a b, orderedProposal q = [a, b] := by
              rcases hl : orderedProposal q with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> rw [hl] at hlen <;>
                simp at hlen
              exact ⟨a, b, rfl⟩
            rw [h] at hnd hio
            have hab : a ≠ b := by simpa using hnd
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hio
            obtain ⟨sn, f, sc⟩ := c
            cases sn <;> cases f <;> cases sc <;>
              simp only [ocrStep, h, bitVertex, hfl] at hx hx' <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
                List.getElem?_cons_zero, List.getElem?_cons_succ, zero_add, hAdvM, ← hr,
                List.append_cancel_left_eq, List.cons.injEq, and_true] at hx hx' <;>
              subst hx hx' <;> (try simp only [htau]) <;>
              cases hA : s.tau a s.round <;> cases hB : s.tau b s.round <;>
              rcases hio with rfl | rfl <;>
              simp [hsw1, hsw2, hsw3, hav, hav', hab, Ne.symm hab]
          have hPrevSome : ∀ t p, previousOccurrence Q i t = some p →
              p < t ∧ i ∈ proposalAt Q p ∧ ∀ s, s < t → i ∈ proposalAt Q s → s ≤ p := by
            intro t p hp
            simp only [previousOccurrence] at hp
            split at hp
            swap
            · simp at hp
            rename_i hne
            simp only [Option.some.injEq] at hp
            subst hp
            have hm := Finset.max'_mem _ hne
            simp only [Finset.mem_filter, Finset.mem_range] at hm
            exact ⟨hm.1, hm.2, fun s hs his => Finset.le_max' _ _ (by simp [hs, his])⟩
          have hPrevNone : ∀ t, previousOccurrence Q i t = none → ∀ s, s < t → i ∉ proposalAt Q s := by
            intro t hp s hs his
            simp only [previousOccurrence] at hp
            split at hp
            · simp at hp
            rename_i hne
            exact hne ⟨s, by simp [hs, his]⟩
          have hAlways : ∀ ω t, (∀ p, previousOccurrence Q i t = some p → p + d ≤ t) →
              availableAt d (OCRRun d Q ω).matchedAt i t := by
            intro ω t hp s hs hm
            obtain ⟨hmem, -⟩ := hR2 ω s i hm
            rcases hpr : previousOccurrence Q i t with _ | p
            · exact absurd hmem (hPrevNone t hpr s hs)
            · obtain ⟨-, -, hle⟩ := hPrevSome t p hpr
              have h1 := hp p hpr
              have h2 := hle s hs hmem
              omega
          obtain ⟨G, hG⟩ : ∃ G : ℕ → (Fin Q.length → OCRCoins) → Prop, ∀ t ω, G t ω ↔
              (availableAt d (OCRRun d Q ω).matchedAt i t ∧ ∀ p, previousOccurrence Q i t = some p →
                t < p + d → ¬ availableAt d (OCRRun d Q ω).matchedAt i p) := ⟨_, fun _ _ => Iff.rfl⟩
          have hEqPre : ∀ t ω s, s + d ≤ t → t < Q.length →
              (OCRRun d Q (σ t ω)).matchedAt[s]? = (OCRRun d Q ω).matchedAt[s]? := by
            intro t ω s hs ht
            rw [hPfx _ (s+1) s (by omega) (by omega), hPfx ω (s+1) s (by omega) (by omega),
              hDep (s+1) (σ t ω) ω (fun r hr => by rw [hσ, if_neg (by omega)])]
          have hGσ : ∀ t ω, t < Q.length → G t ω → G t (σ t ω) := by
            intro t ω ht hGω
            rw [hG] at hGω ⊢
            obtain ⟨hav, hnp⟩ := hGω
            by_cases hcase : ∃ p, previousOccurrence Q i t = some p ∧ t < p + d
            · obtain ⟨p, hp, hpd⟩ := hcase
              have hna := hnp p hp hpd
              unfold availableAt at hna
              push_neg at hna
              obtain ⟨s, hs, hms, hsd⟩ := hna
              obtain ⟨hpt, -, hle⟩ := hPrevSome t p hp
              have hsd' : s + d ≤ t := hav s (by omega) hms
              have hms' : (OCRRun d Q (σ t ω)).matchedAt[s]? = some (some i) := by
                rw [hEqPre t ω s hsd' ht]; exact hms
              refine ⟨?_, ?_⟩
              · intro s' hs' hm'
                by_contra hs'd
                obtain ⟨hmem, hav'⟩ := hR2 _ s' i hm'
                have h1 := hle s' hs' hmem
                have h2 := hav' s (by omega) hms'
                omega
              · intro p' hp' _ hav2
                rw [hp] at hp'
                simp only [Option.some.injEq] at hp'
                subst hp'
                have := hav2 s hs hms'
                omega
            · push_neg at hcase
              refine ⟨hAlways _ t (fun p hp => by have := hcase p hp; omega), ?_⟩
              intro p hp hpd
              have := hcase p hp
              omega
          have hPA : ∀ t (ht : t < Q.length), proposalAt Q t = Q[t].vertices := by
            intro t ht; simp [proposalAt, List.getElem?_eq_getElem ht]
          have hMσ : ∀ t ω (ht : t < Q.length), i ∈ proposalAt Q t → (proposalAt Q t).card = 2 →
              G t ω → ((OCRRun d Q (σ t ω)).matchedAt[t]? = some (some i) ↔
                ¬ (OCRRun d Q ω).matchedAt[t]? = some (some i)) := by
            intro t ω ht hit hc hGω
            have hGω' := hGσ t ω ht hGω
            obtain ⟨x, hx1, hx2, -⟩ := hDec ω t ht
            obtain ⟨x', hx1', hx2', -⟩ := hDec (σ t ω) t ht
            rw [hx1, hx1']
            simp only [Option.some.injEq]
            rw [hS1 t ht] at hx2 hx2'
            rw [hσ, if_pos (show t < t + d by omega)] at hx2'
            have hr : (st t ω).round = t := by rw [(hS0 t ω).1]; omega
            have hr' : (st t (σ t ω)).round = t := by rw [(hS0 t _).1]; omega
            have hav : ocrAvailable d (st t ω) i := (hAvEq ω t ht.le).1 ((hG t ω).1 hGω).1
            have hav' : ocrAvailable d (st t (σ t ω)) i := (hAvEq _ t ht.le).1 ((hG t _).1 hGω').1
            have := hChoose (st t ω) (st t (σ t ω)) Q[t] (ω ⟨t, ht⟩) (by rw [hr, hr'])
              (by rw [← hPA t ht]; exact hc) (by rw [← hPA t ht]; exact hit)
              (fun v => by rw [hr]; exact hTauInv t ω t v t le_rfl le_rfl) hav hav' x x' hx2 hx2'
            tauto
          have hSingle : ∀ (s : OCRState V) (q : Proposal V) c x, q.vertices.card = 1 → i ∈ q.vertices →
              ocrAvailable d s i → (ocrStep d s q c).matchedAt = s.matchedAt ++ [x] → x = some i := by
            intro s q c x hc hiq hav hx
            have hlen : (orderedProposal q).length = 1 := by simp [orderedProposal, hc]
            have hio : i ∈ orderedProposal q := by simpa [orderedProposal] using hiq
            obtain ⟨a, h⟩ : ∃ a, orderedProposal q = [a] := by
              rcases hl : orderedProposal q with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rw [hl] at hlen <;>
                simp at hlen
              exact ⟨a, rfl⟩
            rw [h] at hio
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hio
            subst hio
            simp only [ocrStep, h, hAdvM, List.append_cancel_left_eq, List.cons.injEq, and_true] at hx
            rw [← hx]
            simp [hav]
          have hCpos : (0:ℝ) < (Fintype.card (Fin Q.length → OCRCoins) : ℝ) := by
            exact_mod_cast Fintype.card_pos
          have hΔμnn : ∀ t, 0 ≤ deltaMu d Q i t := by
            intro t; unfold deltaMu finiteExpectation
            exact div_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hCpos.le
          have hΔμ0 : ∀ t, i ∉ proposalAt Q t → deltaMu d Q i t = 0 := by
            intro t ht; unfold deltaMu finiteExpectation
            rw [Finset.sum_eq_zero, zero_div]
            intro ω _
            rw [if_neg]
            intro hm; exact ht (hR2 ω t i hm).1
          have hp1 : ∀ t, availableProbability d Q i t ≤ 1 := by
            intro t; unfold availableProbability
            have := Finset.sum_nonneg
              (fun t' (_ : t' ∈ (Finset.range t).filter (fun t' => t < t' + d)) => hΔμnn t')
            linarith
          have hEmono : ∀ f g : (Fin Q.length → OCRCoins) → ℝ, (∀ ω, f ω ≤ g ω) →
              finiteExpectation _ f ≤ finiteExpectation _ g := by
            intro f g h; unfold finiteExpectation
            exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ω _ => h ω)) hCpos.le
          have hE1 : finiteExpectation (Fin Q.length → OCRCoins) (fun _ => (1:ℝ)) = 1 := by
            unfold finiteExpectation
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            exact div_self hCpos.ne'
          have hqG : ∀ t, qProbability d Q i t ≤
              finiteExpectation (Fin Q.length → OCRCoins) (fun ω => if G t ω then 1 else 0) := by
            intro t
            have hcase1 : (∀ p, previousOccurrence Q i t = some p → p + d ≤ t) →
                availableProbability d Q i t ≤
                  finiteExpectation (Fin Q.length → OCRCoins) (fun ω => if G t ω then 1 else 0) := by
              intro hp
              have hall : ∀ ω, G t ω := fun ω =>
                (hG t ω).2 ⟨hAlways ω t hp, fun p hp' hpd => by have := hp p hp'; omega⟩
              calc availableProbability d Q i t ≤ 1 := hp1 t
                _ = finiteExpectation (Fin Q.length → OCRCoins) (fun _ => (1:ℝ)) := hE1.symm
                _ ≤ _ := hEmono _ _ (fun ω => by rw [if_pos (hall ω)])
            rcases hpr : previousOccurrence Q i t with _ | p
            · simp only [qProbability, hpr]
              exact hcase1 (fun p hp => by rw [hpr] at hp; cases hp)
            · by_cases hpd : p + d ≤ t
              · simp only [qProbability, hpr, if_pos hpd]
                exact hcase1 (fun p' hp => by
                  rw [hpr] at hp; simp only [Option.some.injEq] at hp; subst hp; exact hpd)
              · simp only [qProbability, hpr, if_neg hpd]
                apply hEmono
                intro ω
                have key : (¬ availableAt d (OCRRun d Q ω).matchedAt i p ∧
                    availableAt d (OCRRun d Q ω).matchedAt i t) → G t ω := by
                  intro h1
                  rw [hG]
                  exact ⟨h1.2, fun p' hp' _ => by
                    rw [hpr] at hp'; simp only [Option.some.injEq] at hp'; subst hp'; exact h1.1⟩
                by_cases hA : (¬ availableAt d (OCRRun d Q ω).matchedAt i p ∧
                    availableAt d (OCRRun d Q ω).matchedAt i t)
                · rw [if_pos hA, if_pos (key hA)]
                · rw [if_neg hA]; split_ifs <;> norm_num
          have hAS : ∀ t (ht : t < Q.length), i ∈ proposalAt Q t →
              finiteExpectation (Fin Q.length → OCRCoins) (fun ω => if G t ω then 1 else 0) ≤
                2 * deltaMu d Q i t := by
            intro t ht hit
            unfold deltaMu finiteExpectation
            rw [mul_div_assoc']
            apply div_le_div_of_nonneg_right _ hCpos.le
            have hcard : (proposalAt Q t).card = 1 ∨ (proposalAt Q t).card = 2 := by
              have h1 : (proposalAt Q t).card ≤ 2 := by rw [hPA t ht]; exact Q[t].card_le_two
              have h2 : 0 < (proposalAt Q t).card := Finset.card_pos.2 ⟨i, hit⟩
              omega
            rcases hcard with hc | hc
            · have hle : ∀ ω, (if G t ω then (1:ℝ) else 0) ≤
                  (if (OCRRun d Q ω).matchedAt[t]? = some (some i) then 1 else 0) := by
                intro ω
                by_cases hGω : G t ω
                · rw [if_pos hGω, if_pos]
                  obtain ⟨x, hx1, hx2, -⟩ := hDec ω t ht
                  rw [hS1 t ht] at hx2
                  have hav : ocrAvailable d (st t ω) i := (hAvEq ω t ht.le).1 ((hG t ω).1 hGω).1
                  rw [hx1, hSingle _ _ _ _ (by rw [← hPA t ht]; exact hc) (by rw [← hPA t ht]; exact hit)
                    hav hx2]
                · rw [if_neg hGω]; split_ifs <;> norm_num
              have h1 := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hle ω)
              have h2 := Finset.sum_nonneg (fun ω (_ : ω ∈ (Finset.univ : Finset (Fin Q.length → OCRCoins))) =>
                (show (0:ℝ) ≤ (if (OCRRun d Q ω).matchedAt[t]? = some (some i) then 1 else 0) by
                  split_ifs <;> norm_num))
              linarith
            · obtain ⟨gm, hgm⟩ : ∃ gm : (Fin Q.length → OCRCoins) → ℝ, ∀ ω, gm ω =
                  (if G t ω then (1:ℝ) else 0) *
                    (if (OCRRun d Q ω).matchedAt[t]? = some (some i) then 1 else 0) := ⟨_, fun _ => rfl⟩
              have hle : ∀ ω, (if G t ω then (1:ℝ) else 0) ≤ gm ω + gm (σ t ω) := by
                intro ω
                by_cases hGω : G t ω
                · have hGω' := hGσ t ω ht hGω
                  have hM := hMσ t ω ht hit hc hGω
                  rw [hgm, hgm, if_pos hGω, if_pos hGω']
                  by_cases hm : (OCRRun d Q ω).matchedAt[t]? = some (some i)
                  · rw [if_pos hm, if_neg (fun h => (hM.1 h) hm)]; norm_num
                  · rw [if_neg hm, if_pos (hM.2 hm)]; norm_num
                · rw [if_neg hGω, hgm, hgm]
                  have : ∀ ω', 0 ≤ (if G t ω' then (1:ℝ) else 0) *
                      (if (OCRRun d Q ω').matchedAt[t]? = some (some i) then 1 else 0) := by
                    intro ω'; split_ifs <;> norm_num
                  linarith [this ω, this (σ t ω)]
              have hgm_le : ∀ ω, gm ω ≤ (if (OCRRun d Q ω).matchedAt[t]? = some (some i) then 1 else 0) := by
                intro ω; rw [hgm]; split_ifs <;> norm_num
              have h1 := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hle ω)
              rw [Finset.sum_add_distrib] at h1
              have hperm : ∑ ω, gm (σ t ω) = ∑ ω, gm ω :=
                Equiv.sum_comp (Function.Involutive.toPerm (σ t) (hσσ t)) gm
              rw [hperm] at h1
              have h2 := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => hgm_le ω)
              linarith
          obtain ⟨W, hW⟩ : ∃ W, W = (Finset.range j).filter (fun t => j < t + d) := ⟨_, rfl⟩
          obtain ⟨Wi, hWi⟩ : ∃ Wi, Wi = W.filter (fun t => i ∈ proposalAt Q t) := ⟨_, rfl⟩
          have hWi_mem : ∀ t, t ∈ Wi ↔ t < j ∧ j < t + d ∧ i ∈ proposalAt Q t := by
            intro t; simp [hWi, hW, and_assoc]
          have hjWi : j ∉ Wi := by rw [hWi_mem]; omega
          have hDisj : ∀ ω t1 t2, t1 ∈ insert j Wi → t2 ∈ insert j Wi → t1 < t2 →
              G t1 ω → G t2 ω → False := by
            intro ω t1 t2 h1 h2 hlt hG1 hG2
            have m1 : t1 ≤ j ∧ j < t1 + d ∧ i ∈ proposalAt Q t1 := by
              rcases Finset.mem_insert.1 h1 with h | h
              · subst h; exact ⟨le_rfl, by omega, hi⟩
              · obtain ⟨a, b, c⟩ := (hWi_mem t1).1 h; exact ⟨a.le, b, c⟩
            have m2 : t2 ≤ j := by
              rcases Finset.mem_insert.1 h2 with h | h
              · omega
              · exact ((hWi_mem t2).1 h).1.le
            rw [hG] at hG1 hG2
            rcases hpr : previousOccurrence Q i t2 with _ | p
            · exact hPrevNone t2 hpr t1 hlt m1.2.2
            · obtain ⟨hpt, -, hle⟩ := hPrevSome t2 p hpr
              have htp := hle t1 hlt m1.2.2
              have hna := hG2.2 p hpr (by omega)
              rcases Nat.eq_or_lt_of_le htp with heq | hlt2
              · subst heq; exact hna hG1.1
              · apply hna
                intro s hs hms
                by_contra hsd
                by_cases hst1 : s < t1
                · have := hG1.1 s hst1 hms; omega
                · have := hG2.1 s (by omega) hms; omega
          have hpt : ∀ ω, ∑ t ∈ insert j Wi, (if G t ω then (1:ℝ) else 0) ≤ 1 := by
            intro ω
            rw [Finset.sum_boole]
            have : ((insert j Wi).filter (fun t => G t ω)).card ≤ 1 := by
              rw [Finset.card_le_one]
              intro a ha b hb
              simp only [Finset.mem_filter] at ha hb
              rcases lt_trichotomy a b with h | h | h
              · exact (hDisj ω a b ha.1 hb.1 h ha.2 hb.2).elim
              · exact h
              · exact (hDisj ω b a hb.1 ha.1 h hb.2 ha.2).elim
            exact_mod_cast this
          have hsumq : ∑ t ∈ insert j Wi, qProbability d Q i t ≤ 1 := by
            calc _ ≤ ∑ t ∈ insert j Wi, finiteExpectation (Fin Q.length → OCRCoins)
                    (fun ω => if G t ω then (1:ℝ) else 0) := Finset.sum_le_sum (fun t _ => hqG t)
              _ = finiteExpectation (Fin Q.length → OCRCoins)
                    (fun ω => ∑ t ∈ insert j Wi, if G t ω then (1:ℝ) else 0) := by
                  unfold finiteExpectation; rw [← Finset.sum_div, Finset.sum_comm]
              _ ≤ finiteExpectation (Fin Q.length → OCRCoins) (fun _ => (1:ℝ)) := hEmono _ _ hpt
              _ = 1 := hE1
          rw [Finset.sum_insert hjWi] at hsumq
          have hLHS : ∑ t ∈ W, opdAlpha I.r d β1 β2 Q i t = ∑ t ∈ Wi, deltaAlpha I.r d β1 β2 Q i t := by
            rw [hWi, Finset.sum_filter]; rfl
          have hS : ∑ t ∈ W, deltaMu d Q i t = ∑ t ∈ Wi, deltaMu d Q i t := by
            rw [hWi, Finset.sum_filter]; apply Finset.sum_congr rfl; intro t _
            split_ifs with h
            · rfl
            · exact hΔμ0 t h
          have hAv : availableProbability d Q i j = 1 - ∑ t ∈ Wi, deltaMu d Q i t := by
            unfold availableProbability; rw [← hS, hW]
          have hA1 : ∑ t ∈ Wi, qProbability d Q i t / 2 ≤ ∑ t ∈ Wi, deltaMu d Q i t :=
            Finset.sum_le_sum (fun t ht => by
              obtain ⟨h1, _, h3⟩ := (hWi_mem t).1 ht
              have := hqG t; have := hAS t (by omega) h3; linarith)
          have hA2 : ∑ t ∈ Wi, qProbability d Q i t / 2 ≤ (1 - qProbability d Q i j) / 2 := by
            rw [← Finset.sum_div]; linarith
          have hdA : ∀ t, deltaAlpha I.r d β1 β2 Q i t = (1-β1) * I.r i * (qProbability d Q i t / 2) +
              (1-β2) * I.r i * (deltaMu d Q i t - qProbability d Q i t / 2) := by
            intro t; unfold deltaAlpha; ring
          rw [← hW, hLHS, Finset.sum_congr rfl (fun t _ => hdA t), Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
          unfold opdPhi
          rw [hAv]
          have hφ : ∑ t ∈ Wi, qProbability d Q i t / 2 ≤ min (1 - (1 - ∑ t ∈ Wi, deltaMu d Q i t))
              ((1 - qProbability d Q i j) / 2) := le_min (by linarith) hA2
          have hr := I.r_nonneg i
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hβ) hr) (sub_nonneg.2 hφ)]
