-- Prove2me | solution 1 for BauerleRiederMDP.LQ.Supplement.theorem_A_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T08:12:18.355023+00:00
-- url     : https://prove2.me/submissions/c267bc0d-1d6e-4959-b4b5-5968331ffbf4

import Mathlib

open MeasureTheory


/-- **Theorem A.2.4** (corrected) (Bäuerle & Rieder, *Markov Decision Processes with Applications to
Finance* (2011), Theorem A.2.4, p.352, PDF 358). Let `E`, `A` be Borel spaces and `x ↦ D(x)` a
compact-valued mapping such that `D := {(x, a) ∈ E × A | a ∈ D(x)}` is a Borel subset of `E × A`.
Let `w : D → ℝ` be Borel measurable **and let `a ↦ w(x, a)` be upper semicontinuous on `D(x)` for
every `x ∈ E`**. Then there exists a Borel measurable maximizer `f` of `w`: a Borel measurable
`f : E → A` with `f(x) ∈ D(x)` for all `x ∈ E` and `w(x, f(x)) = sup_{a ∈ D(x)} w(x, a) =: v(x)`.
Moreover, `v` is Borel measurable.

**Formalization Note.** As printed (without the bold premise) the theorem is false: `E` a point,
`A = D = [0, 1]`, `w(a) = a` for `a < 1`, `w(1) = 0` is Borel and has no maximum point. The premise
is the upper semicontinuity of Proposition 2.4.11, whose proof this theorem is, and holds in every
use of the theorem in the book. Borel spaces are encoded as in the published Theorem A.2.3
(`MetrizableSpace`, `SecondCountableTopology`, `BorelSpace`, `StandardBorelSpace`); `D(x)` is
nonempty, as in the book's definition of a set-valued mapping (p.351). `w` is given on `E × A`;
only its values on `D` enter, and a Borel function on the Borel set `D` extends by `0` to a Borel
function on `E × A`. The maximum property is `∀ a ∈ D(x), w(x, a) ≤ w(x, f(x))`; `v` is the
supremum over the subtype `D(x)`, which is attained, so no junk value of a real supremum enters. -/
theorem solution {E A : Type*}
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [StandardBorelSpace E]
    [TopologicalSpace A] [TopologicalSpace.MetrizableSpace A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] [StandardBorelSpace A]
    (D : E → Set A) (hD_ne : ∀ x, (D x).Nonempty) (hD_cpt : ∀ x, IsCompact (D x))
    (hD_graph : MeasurableSet {p : E × A | p.2 ∈ D p.1})
    (w : E × A → ℝ) (hw : Measurable w)
    (hw_usc : ∀ x, UpperSemicontinuousOn (fun a => w (x, a)) (D x)) :
    ∃ f : E → A, Measurable f ∧ (∀ x, f x ∈ D x) ∧
      (∀ x, ∀ a ∈ D x, w (x, a) ≤ w (x, f x)) ∧
      (∀ x, w (x, f x) = ⨆ a : D x, w (x, (a : A))) ∧
      Measurable (fun x => ⨆ a : D x, w (x, (a : A))) := by
        have SEP : ∀ (P : ℕ → Set (ℝ × (ℕ → Bool))), (∀ i, AnalyticSet (P i)) → (⋂ i, P i) = ∅ →
            (∀ n (x : ℝ) (y y' : ℕ → Bool), (∀ j < n, y j = y' j) → (x, y) ∈ P (n+1) → (x, y') ∈ P (n+1)) →
            ∃ Dd : ℕ → Set (ℝ × (ℕ → Bool)), (∀ i, P i ⊆ Dd i) ∧ (⋂ i, Dd i) = ∅ ∧
              (∀ i, MeasurableSet (Dd i)) ∧
              (∀ n (x : ℝ) (y y' : ℕ → Bool), (∀ j < n, y j = y' j) → (x, y) ∈ Dd (n+1) → (x, y') ∈ Dd (n+1)) := by
          classical
          let inv : ℕ → Set (ℝ × (ℕ → Bool)) → Prop := fun n S =>
            ∀ (x : ℝ) (y y' : ℕ → Bool), (∀ j < n, y j = y' j) → (x, y) ∈ S → (x, y') ∈ S
          let Cl : ℕ → Set (ℝ × (ℕ → Bool)) → Prop := fun i S =>
            MeasurableSet S ∧ ∀ n, i = n + 1 → inv n S
          let Sep : (ℕ → Set (ℝ × (ℕ → Bool))) → Prop := fun Q =>
            ∃ Dd : ℕ → Set (ℝ × (ℕ → Bool)), (∀ i, Q i ⊆ Dd i) ∧ (⋂ i, Dd i) = ∅ ∧ ∀ i, Cl i (Dd i)
          intro P hP hPint hPinv
          suffices hS : Sep P by
            obtain ⟨Dd, h1, h2, h3⟩ := hS
            exact ⟨Dd, h1, h2, fun i => (h3 i).1, fun n => (h3 (n+1)).2 n rfl⟩
          have Cl_univ : ∀ i, Cl i Set.univ :=
            fun i => ⟨MeasurableSet.univ, fun n _ x y y' _ _ => Set.mem_univ _⟩
          have two : ∀ (Q : ℕ → Set (ℝ × (ℕ → Bool))) (i j : ℕ) (Si Sj : Set (ℝ × (ℕ → Bool))),
              i ≠ j → Cl i Si → Cl j Sj → Disjoint Si Sj → Q i ⊆ Si → Q j ⊆ Sj → Sep Q := by
            intro Q i j Si Sj hij hi hj hd hQi hQj
            refine ⟨fun k => if k = i then Si else if k = j then Sj else Set.univ, ?_, ?_, ?_⟩
            · intro k
              by_cases hki : k = i
              · subst hki; simpa using hQi
              · by_cases hkj : k = j
                · subst hkj; simpa [hki] using hQj
                · simp [hki, hkj]
            · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
              rw [Set.mem_iInter] at hp
              have h1 := hp i
              have h2 := hp j
              simp only [if_pos rfl] at h1
              simp only [if_neg (Ne.symm hij), if_pos rfl] at h2
              exact Set.disjoint_left.1 hd h1 h2
            · intro k
              by_cases hki : k = i
              · subst hki; simpa using hi
              · by_cases hkj : k = j
                · subst hkj; simpa [hki] using hj
                · simpa [hki, hkj] using Cl_univ k
          have uni : ∀ (Q : ℕ → Set (ℝ × (ℕ → Bool))) (m : ℕ) (Q' : ℕ → Set (ℝ × (ℕ → Bool))),
              Q m ⊆ ⋃ k, Q' k → (∀ k, Sep (Function.update Q m (Q' k))) → Sep Q := by
            intro Q m Q' hQ hk
            choose Dk hDk1 hDk2 hDk3 using hk
            refine ⟨fun i => if i = m then ⋃ k, Dk k m else ⋂ k, Dk k i, ?_, ?_, ?_⟩
            · intro i
              by_cases him : i = m
              · subst him
                simp only [if_pos rfl]
                refine hQ.trans (Set.iUnion_mono fun k => ?_)
                simpa using hDk1 k i
              · simp only [if_neg him]
                refine Set.subset_iInter fun k => ?_
                simpa [Function.update_of_ne him] using hDk1 k i
            · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
              rw [Set.mem_iInter] at hp
              have h1 : p ∈ ⋃ k, Dk k m := by simpa using hp m
              obtain ⟨k, hk⟩ := Set.mem_iUnion.1 h1
              have : p ∈ ⋂ i, Dk k i := by
                rw [Set.mem_iInter]
                intro i
                by_cases him : i = m
                · subst him; exact hk
                · have h3 : p ∈ ⋂ k, Dk k i := by simpa [him] using hp i
                  exact Set.mem_iInter.1 h3 k
              rw [hDk2 k] at this
              exact this
            · intro i
              by_cases him : i = m
              · subst him
                simp only [if_pos rfl]
                refine ⟨MeasurableSet.iUnion fun k => (hDk3 k i).1, fun n hn x y y' hyy hxy => ?_⟩
                obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hxy
                exact Set.mem_iUnion.2 ⟨k, (hDk3 k i).2 n hn x y y' hyy hk⟩
              · simp only [if_neg him]
                refine ⟨MeasurableSet.iInter fun k => (hDk3 k i).1, fun n hn x y y' hyy hxy => ?_⟩
                exact Set.mem_iInter.2 fun k => (hDk3 k i).2 n hn x y y' hyy (Set.mem_iInter.1 hxy k)
          by_cases hemp : ∃ i, P i = ∅
          · obtain ⟨i, hi⟩ := hemp
            exact two P i (i+1) ∅ Set.univ (by omega) ⟨MeasurableSet.empty, fun n _ x y y' _ h => h⟩
              (Cl_univ _) (by simp) (by intro p hp; rw [hi] at hp; exact hp) (Set.subset_univ _)
          push_neg at hemp
          have hg : ∀ i, ∃ g : (ℕ → ℕ) → ℝ × (ℕ → Bool), Continuous g ∧ Set.range g = P i := by
            intro i
            have := hP i
            rw [AnalyticSet] at this
            exact this.resolve_left (Set.nonempty_iff_ne_empty.1 (hemp i))
          choose g hgc hgr using hg
          by_contra hns
          let piece : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → Set (ℝ × (ℕ → Bool)) :=
            fun L a i => g i '' PiNat.cylinder (a i) (L i)
          have I : ∀ (L : ℕ → ℕ) (a : ℕ → ℕ → ℕ) (m : ℕ), ¬ Sep (piece L a) →
              ∃ b ∈ PiNat.cylinder (a m) (L m),
                ¬ Sep (piece (Function.update L m (L m + 1)) (Function.update a m b)) := by
            intro L a m h
            by_contra hc
            simp only [not_exists, not_and, not_not] at hc
            apply h
            refine uni _ m (fun k => g m '' PiNat.cylinder (Function.update (a m) (L m) k) (L m + 1)) ?_ ?_
            · show g m '' PiNat.cylinder (a m) (L m) ⊆ _
              rw [← PiNat.iUnion_cylinder_update (a m) (L m)]
              exact Set.image_iUnion.subset
            · intro k
              have := hc _ (PiNat.update_mem_cylinder (a m) (L m) k)
              convert this using 1
              funext i
              by_cases him : i = m
              · subst him; simp [piece]
              · simp [piece, Function.update_of_ne him]
          let St := {p : (ℕ → ℕ) × (ℕ → ℕ → ℕ) // ¬ Sep (piece p.1 p.2)}
          have hF : ∀ (m : ℕ) (p : St), ∃ q : St, q.1.1 = Function.update p.1.1 m (p.1.1 m + 1) ∧
              ∃ b ∈ PiNat.cylinder (p.1.2 m) (p.1.1 m), q.1.2 = Function.update p.1.2 m b := by
            intro m p
            obtain ⟨b, hb, h⟩ := I p.1.1 p.1.2 m p.2
            exact ⟨⟨(_, _), h⟩, rfl, b, hb, rfl⟩
          choose F hF1 hF2 using hF
          have h0 : piece (fun _ => 0) (fun _ _ => 0) = P := by
            funext i
            simp [piece, PiNat.cylinder_zero, Set.image_univ, hgr]
          let s0 : St := ⟨(fun _ => 0, fun _ _ => 0), by
            show ¬ Sep (piece (fun _ => 0) (fun _ _ => 0))
            rw [h0]; exact hns⟩
          let s : ℕ → St := fun n => Nat.rec s0 (fun k p => F k.unpair.1 p) n
          let Ls : ℕ → ℕ → ℕ := fun n => (s n).1.1
          let as : ℕ → ℕ → ℕ → ℕ := fun n => (s n).1.2
          have step : ∀ n i, Ls n i ≤ Ls (n+1) i ∧ as (n+1) i ∈ PiNat.cylinder (as n i) (Ls n i) := by
            intro n i
            have e1 : Ls (n+1) = Function.update (Ls n) n.unpair.1 (Ls n n.unpair.1 + 1) := by
              show (F n.unpair.1 (s n)).1.1 = _
              exact hF1 _ _
            obtain ⟨b, hb, e2⟩ := hF2 n.unpair.1 (s n)
            have e2' : as (n+1) = Function.update (as n) n.unpair.1 b := by
              show (F n.unpair.1 (s n)).1.2 = _
              exact e2
            by_cases hi : i = n.unpair.1
            · subst hi; rw [e1, e2']; simp only [Function.update_self]; exact ⟨by omega, hb⟩
            · rw [e1, e2']; simp only [Function.update_of_ne hi]
              exact ⟨le_rfl, PiNat.self_mem_cylinder _ _⟩
          have mono : ∀ n n', n ≤ n' → ∀ i, Ls n i ≤ Ls n' i ∧
              as n' i ∈ PiNat.cylinder (as n i) (Ls n i) := by
            intro n n' h
            induction n', h using Nat.le_induction with
            | base => intro i; exact ⟨le_rfl, PiNat.self_mem_cylinder _ _⟩
            | succ k hk ih =>
              intro i
              obtain ⟨h1, h2⟩ := ih i
              obtain ⟨h3, h4⟩ := step k i
              refine ⟨h1.trans h3, ?_⟩
              rw [PiNat.mem_cylinder_iff] at h2 h4 ⊢
              intro j hj
              rw [h4 j (lt_of_lt_of_le hj h1), h2 j hj]
          have unb : ∀ i k, k + 1 ≤ Ls (Nat.pair i k + 1) i := by
            intro i k
            have e : ∀ k, Ls (Nat.pair i k + 1) i = Ls (Nat.pair i k) i + 1 := by
              intro k
              show (F (Nat.pair i k).unpair.1 (s (Nat.pair i k))).1.1 i = _
              rw [hF1]; simp [Nat.unpair_pair, Ls]
            induction k with
            | zero => rw [e]; omega
            | succ k ih =>
              rw [e]
              have := (mono (Nat.pair i k + 1) (Nat.pair i (k+1))
                (Nat.pair_lt_pair_right i (Nat.lt_succ_self k)) i).1
              omega
          let α : ℕ → ℕ → ℕ := fun i k => as (Nat.pair i k + 1) i k
          have hα : ∀ n i, α i ∈ PiNat.cylinder (as n i) (Ls n i) := by
            intro n i
            rw [PiNat.mem_cylinder_iff]
            intro k hk
            have h1 := (mono n (max n (Nat.pair i k + 1)) (le_max_left _ _) i).2
            have h2 := (mono (Nat.pair i k + 1) (max n (Nat.pair i k + 1)) (le_max_right _ _) i).2
            rw [PiNat.mem_cylinder_iff] at h1 h2
            show as (Nat.pair i k + 1) i k = as n i k
            rw [← h2 k (unb i k), h1 k hk]
          have hns' : ∀ n, ¬ Sep (fun i => g i '' PiNat.cylinder (α i) (Ls n i)) := by
            intro n
            have e : (fun i => g i '' PiNat.cylinder (α i) (Ls n i)) = piece (s n).1.1 (s n).1.2 := by
              funext i
              simp only [piece]
              rw [PiNat.mem_cylinder_iff_eq.1 (hα n i)]
            rw [e]; exact (s n).2
          have kill : ∀ (i j : ℕ) (Si Sj : Set (ℝ × (ℕ → Bool))), i ≠ j → Cl i Si → Cl j Sj →
              Disjoint Si Sj → IsOpen Si → IsOpen Sj → g i (α i) ∈ Si → g j (α j) ∈ Sj → False := by
            intro i j Si Sj hij hi hj hd hoi hoj hmi hmj
            have nb : ∀ l (S : Set (ℝ × (ℕ → Bool))), IsOpen S → g l (α l) ∈ S →
                ∃ ℓ, g l '' PiNat.cylinder (α l) ℓ ⊆ S := by
              intro l S hS hm
              have : g l ⁻¹' S ∈ nhds (α l) := (hgc l).continuousAt.preimage_mem_nhds (hS.mem_nhds hm)
              rw [(PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).mem_nhds_iff] at this
              obtain ⟨t, ⟨x, ℓ, rfl⟩, hxt, hts⟩ := this
              refine ⟨ℓ, ?_⟩
              rw [Set.image_subset_iff, PiNat.mem_cylinder_iff_eq.1 hxt]
              exact hts
            obtain ⟨ℓi, hℓi⟩ := nb i Si hoi hmi
            obtain ⟨ℓj, hℓj⟩ := nb j Sj hoj hmj
            apply hns' (max (Nat.pair i ℓi + 1) (Nat.pair j ℓj + 1))
            refine two _ i j Si Sj hij hi hj hd ?_ ?_
            · refine subset_trans (Set.image_mono (PiNat.cylinder_anti _ ?_)) hℓi
              have := unb i ℓi
              have := (mono (Nat.pair i ℓi + 1) (max (Nat.pair i ℓi + 1) (Nat.pair j ℓj + 1))
                (le_max_left _ _) i).1
              omega
            · refine subset_trans (Set.image_mono (PiNat.cylinder_anti _ ?_)) hℓj
              have := unb j ℓj
              have := (mono (Nat.pair j ℓj + 1) (max (Nat.pair i ℓi + 1) (Nat.pair j ℓj + 1))
                (le_max_right _ _) j).1
              omega
          by_cases h1 : ∃ i j, (g i (α i)).1 ≠ (g j (α j)).1
          · obtain ⟨i, j, hij⟩ := h1
            obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ := t2_separation hij
            refine kill i j (Prod.fst ⁻¹' U) (Prod.fst ⁻¹' V) ?_ ⟨measurable_fst hU.measurableSet,
              fun n _ x y y' _ h => h⟩ ⟨measurable_fst hV.measurableSet, fun n _ x y y' _ h => h⟩
              (hUV.preimage Prod.fst) (hU.preimage continuous_fst) (hV.preimage continuous_fst) hiU hjV
            rintro rfl; exact hij rfl
          push_neg at h1
          by_cases h2 : ∃ i j k, (i = 0 ∨ k + 1 < i) ∧ (j = 0 ∨ k + 1 < j) ∧
              (g i (α i)).2 k ≠ (g j (α j)).2 k
          · obtain ⟨i, j, k, hi, hj, hne⟩ := h2
            have hClk : ∀ l b, (l = 0 ∨ k + 1 < l) → Cl l {q : ℝ × (ℕ → Bool) | q.2 k = b} := by
              intro l b hl
              refine ⟨measurableSet_eq_fun (by fun_prop) measurable_const, ?_⟩
              intro n hn x y y' hyy h
              have : k < n := by omega
              simp only [Set.mem_setOf_eq] at h ⊢
              rw [← hyy k this]; exact h
            have hop : ∀ b, IsOpen {q : ℝ × (ℕ → Bool) | q.2 k = b} := fun b => by
              have := (isOpen_discrete {b}).preimage
                (show Continuous fun q : ℝ × (ℕ → Bool) => q.2 k by fun_prop)
              exact this
            refine kill i j _ _ ?_ (hClk i ((g i (α i)).2 k) hi) (hClk j ((g j (α j)).2 k) hj) ?_
              (hop _) (hop _) rfl rfl
            · rintro rfl; exact hne rfl
            · rw [Set.disjoint_left]; intro q h h'; exact hne (h.symm.trans h')
          push_neg at h2
          have hmem : ((g 0 (α 0)).1, (g 0 (α 0)).2) ∈ ⋂ i, P i := by
            rw [Set.mem_iInter]
            intro i
            cases i with
            | zero => rw [← hgr 0]; exact ⟨α 0, rfl⟩
            | succ n =>
              have hm : ((g (n+1) (α (n+1))).1, (g (n+1) (α (n+1))).2) ∈ P (n+1) := by
                rw [← hgr]; exact ⟨α (n+1), rfl⟩
              rw [h1 (n+1) 0] at hm
              exact hPinv n _ _ _ (fun j hj => h2 (n+1) 0 j (Or.inr (by omega)) (Or.inl rfl)) hm
          rw [hPint] at hmem
          exact hmem
        have P0 : ∀ B : Set (ℝ × (ℕ → Bool)), MeasurableSet B →
            (∀ x : ℝ, IsClosed {y : ℕ → Bool | (x, y) ∈ B}) → MeasurableSet (Prod.fst '' B) := by
          intro B hB hcl
          let P : ℕ → Set (ℝ × (ℕ → Bool)) := fun i => match i with
            | 0 => Bᶜ
            | n+1 => {p | ∃ y' : ℕ → Bool, (∀ j < n, y' j = p.2 j) ∧ (p.1, y') ∈ B}
          have hP0 : P 0 = Bᶜ := rfl
          have hPs : ∀ n, P (n+1) = {p | ∃ y' : ℕ → Bool, (∀ j < n, y' j = p.2 j) ∧ (p.1, y') ∈ B} :=
            fun n => rfl
          have hPan : ∀ i, AnalyticSet (P i) := by
            intro i
            cases i with
            | zero => simpa using hB.compl.analyticSet_image measurable_id
            | succ n =>
              have hS : MeasurableSet {q : (ℝ × (ℕ → Bool)) × (ℕ → Bool) |
                  (q.1.1, q.2) ∈ B ∧ ∀ j < n, q.2 j = q.1.2 j} := by
                have h1 : MeasurableSet {q : (ℝ × (ℕ → Bool)) × (ℕ → Bool) | (q.1.1, q.2) ∈ B} :=
                  hB.preimage (by fun_prop)
                have h2 : MeasurableSet (⋂ j, ⋂ (_ : j < n),
                    {q : (ℝ × (ℕ → Bool)) × (ℕ → Bool) | q.2 j = q.1.2 j}) :=
                  MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
                    measurableSet_eq_fun (by fun_prop) (by fun_prop)
                convert h1.inter h2 using 1
                ext q; simp
              have himg : P (n+1) = Prod.fst '' {q : (ℝ × (ℕ → Bool)) × (ℕ → Bool) |
                  (q.1.1, q.2) ∈ B ∧ ∀ j < n, q.2 j = q.1.2 j} := by
                rw [hPs]
                ext p
                simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists]
                constructor
                · rintro ⟨y', hy', hB'⟩
                  exact ⟨p.1, p.2, y', ⟨hB', hy'⟩, rfl⟩
                · rintro ⟨a, b, y', ⟨hB', hy'⟩, rfl⟩
                  exact ⟨y', hy', hB'⟩
              rw [himg]
              exact hS.analyticSet_image measurable_fst
          have hPint : (⋂ i, P i) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            intro p hp
            rw [Set.mem_iInter] at hp
            have h0 : p ∉ B := hp 0
            have hs : ∀ n, ∃ y' : ℕ → Bool, (∀ j < n, y' j = p.2 j) ∧ (p.1, y') ∈ B := fun n => hp (n+1)
            choose y' hy'1 hy'2 using hs
            have ht : Filter.Tendsto y' Filter.atTop (nhds p.2) := by
              rw [tendsto_pi_nhds]
              intro j
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [Filter.eventually_gt_atTop j] with n hn
              exact (hy'1 n j hn).symm
            exact h0 ((hcl p.1).mem_of_tendsto ht (Filter.Eventually.of_forall hy'2))
          have hPinv : ∀ n (x : ℝ) (y y' : ℕ → Bool), (∀ j < n, y j = y' j) →
              (x, y) ∈ P (n+1) → (x, y') ∈ P (n+1) := by
            intro n x y y' h hxy
            rw [hPs] at hxy ⊢
            obtain ⟨z, hz, hzB⟩ := hxy
            exact ⟨z, fun j hj => (hz j hj).trans (h j hj), hzB⟩
          obtain ⟨Dd, hPD, hDint, hDm, hDinv⟩ := SEP P hPan hPint hPinv
          let W : ℕ → Set ℝ := fun N => {x | ∀ y : ℕ → Bool, ∃ n ≤ N, (x, y) ∉ Dd (n+1)}
          have hWm : ∀ N, MeasurableSet (W N) := by
            intro N
            let ext : (Fin N → Bool) → ℕ → Bool := fun t j => if h : j < N then t ⟨j, h⟩ else false
            have : W N = ⋂ t : Fin N → Bool, ⋃ n, ⋃ (_ : n ≤ N), {x | (x, ext t) ∈ Dd (n+1)}ᶜ := by
              ext x
              simp only [W, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion, Set.mem_compl_iff,
                exists_prop]
              constructor
              · intro h t
                exact h (ext t)
              · intro h y
                obtain ⟨n, hn, hnD⟩ := h (fun j => y j)
                refine ⟨n, hn, fun hy => hnD ?_⟩
                refine hDinv n x y _ ?_ hy
                intro j hj
                simp only [ext, dif_pos (lt_of_lt_of_le hj hn)]
            rw [this]
            refine MeasurableSet.iInter fun t => MeasurableSet.iUnion fun n =>
              MeasurableSet.iUnion fun _ => ?_
            exact ((hDm (n+1)).preimage (measurable_id.prodMk measurable_const)).compl
          have heq : Prod.fst '' B = (⋃ N, W N)ᶜ := by
            ext x
            simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
            constructor
            · rintro ⟨p, hpB, rfl⟩ N hW
              obtain ⟨n, -, hn⟩ := hW p.2
              apply hn
              apply hPD (n+1)
              rw [hPs]
              exact ⟨p.2, fun _ _ => rfl, hpB⟩
            · intro hx
              by_contra hnot
              have hxB : ∀ y, (x, y) ∉ B := fun y hy => hnot ⟨(x, y), hy, rfl⟩
              have hcov : ∀ y, ∃ n, (x, y) ∉ Dd (n+1) := by
                intro y
                by_contra hc
                push_neg at hc
                have hmem : (x, y) ∈ ⋂ i, Dd i := by
                  rw [Set.mem_iInter]
                  intro i
                  cases i with
                  | zero => exact hPD 0 (by rw [hP0]; exact hxB y)
                  | succ n => exact hc n
                rw [hDint] at hmem
                exact hmem
              let O : ℕ → Set (ℕ → Bool) := fun n => {y | (x, y) ∉ Dd (n+1)}
              have hO : ∀ n, IsOpen (O n) := by
                intro n
                rw [isOpen_iff_mem_nhds]
                intro y hy
                have hev : ∀ᶠ y' in nhds y, ∀ j ∈ Set.Iio n, y' j = y j := by
                  rw [Filter.eventually_all_finite (Set.finite_Iio n)]
                  intro j _
                  exact (continuous_apply j).continuousAt.preimage_mem_nhds
                    ((isOpen_discrete {y j}).mem_nhds rfl)
                filter_upwards [hev] with y' hy'
                intro hD
                exact hy (hDinv n x y' y (fun j hj => hy' j hj) hD)
              obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
                (fun y _ => Set.mem_iUnion.2 (hcov y))
              apply hx (t.sup id)
              intro y
              have hy := ht (Set.mem_univ y)
              simp only [Set.mem_iUnion] at hy
              obtain ⟨i, hi, hyi⟩ := hy
              exact ⟨i, Finset.le_sup (f := id) hi, hyi⟩
          rw [heq]
          exact (MeasurableSet.iUnion hWm).compl
        have PK : ∀ K : Set (E × A), MeasurableSet K → (∀ x, IsCompact {a | (x, a) ∈ K}) →
            MeasurableSet (Prod.fst '' K) := by
          intro K hK hKc
          obtain ⟨e, he⟩ := exists_measurableEmbedding_real E
          letI : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
          obtain ⟨ι, hι⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := A)
          have hιm : MeasurableEmbedding ι := hι.continuous.measurable.measurableEmbedding hι.injective
          have hem : MeasurableEmbedding (Prod.map e ι) := he.prodMap hιm
          set B : Set (ℝ × (ℕ → Bool)) :=
            {q | (q.1, cantorToHilbert q.2) ∈ (Prod.map e ι) '' K} with hB
          have hBm : MeasurableSet B := by
            have h1 : MeasurableSet ((Prod.map e ι) '' K) := hem.measurableSet_image.2 hK
            have h2 : Measurable (fun q : ℝ × (ℕ → Bool) => (q.1, cantorToHilbert q.2)) :=
              measurable_fst.prodMk (cantorToHilbert_continuous.measurable.comp measurable_snd)
            exact h2 h1
          have hBc : ∀ r : ℝ, IsClosed {y : ℕ → Bool | (r, y) ∈ B} := by
            intro r
            by_cases hr : ∃ x, e x = r
            · obtain ⟨x, rfl⟩ := hr
              have hcl : IsClosed (ι '' {a | (x, a) ∈ K}) :=
                ((hKc x).image hι.continuous).isClosed
              have : {y : ℕ → Bool | (e x, y) ∈ B} = cantorToHilbert ⁻¹' (ι '' {a | (x, a) ∈ K}) := by
                ext y
                simp only [hB, Set.mem_setOf_eq, Set.mem_image, Set.mem_preimage, Prod.exists,
                  Prod.map, Prod.mk.injEq]
                constructor
                · rintro ⟨x', a, hxa, h1, h2⟩
                  rw [he.injective h1] at hxa
                  exact ⟨a, hxa, h2⟩
                · rintro ⟨a, hxa, h2⟩
                  exact ⟨x, a, hxa, rfl, h2⟩
              rw [this]
              exact hcl.preimage cantorToHilbert_continuous
            · have : {y : ℕ → Bool | (r, y) ∈ B} = ∅ := by
                ext y
                simp only [hB, Set.mem_setOf_eq, Set.mem_image, Prod.exists, Prod.map,
                  Prod.mk.injEq, Set.mem_empty_iff_false, iff_false]
                rintro ⟨x', a, _, h1, _⟩
                exact hr ⟨x', h1⟩
              rw [this]
              exact isClosed_empty
          have hproj : Prod.fst '' K = e ⁻¹' (Prod.fst '' B) := by
            ext x
            simp only [Set.mem_image, Set.mem_preimage, Prod.exists, exists_and_right,
              exists_eq_right, hB, Set.mem_setOf_eq, Prod.map, Prod.mk.injEq]
            constructor
            · rintro ⟨a, ha⟩
              obtain ⟨z, hz⟩ := cantorToHilbert_surjective (ι a)
              exact ⟨z, x, a, ha, rfl, hz.symm⟩
            · rintro ⟨z, x', a, ha, h1, _⟩
              rw [he.injective h1] at ha
              exact ⟨a, ha⟩
          rw [hproj]
          exact he.measurable (P0 B hBm hBc)
        -- main
        set v : E → ℝ := fun x => ⨆ a : D x, w (x, (a : A)) with hv_def
        have hmax : ∀ x, ∃ a ∈ D x, ∀ b ∈ D x, w (x, b) ≤ w (x, a) := by
          intro x
          obtain ⟨a, ha, hm⟩ := (hw_usc x).exists_isMaxOn (hD_ne x) (hD_cpt x)
          exact ⟨a, ha, fun b hb => hm hb⟩
        have hbdd : ∀ x, BddAbove (Set.range fun a : D x => w (x, (a : A))) := by
          intro x
          obtain ⟨a, ha, hm⟩ := hmax x
          exact ⟨w (x, a), by rintro _ ⟨b, rfl⟩; exact hm b b.2⟩
        have hle : ∀ x, ∀ a ∈ D x, w (x, a) ≤ v x := fun x a ha =>
          le_ciSup (f := fun a : D x => w (x, (a : A))) (hbdd x) ⟨a, ha⟩
        have hveq : ∀ x, ∀ a ∈ D x, (∀ b ∈ D x, w (x, b) ≤ w (x, a)) → v x = w (x, a) := by
          intro x a ha hm
          apply le_antisymm _ (hle x a ha)
          haveI : Nonempty (D x) := ⟨⟨a, ha⟩⟩
          exact ciSup_le fun b => hm b b.2
        have hv : Measurable v := by
          apply measurable_of_Ici
          intro c
          have : v ⁻¹' Set.Ici c = Prod.fst '' {p : E × A | p.2 ∈ D p.1 ∧ c ≤ w p} := by
            ext x
            simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_image, Set.mem_setOf_eq]
            constructor
            · intro hx
              obtain ⟨a, ha, hm⟩ := hmax x
              exact ⟨(x, a), ⟨ha, (hveq x a ha hm) ▸ hx⟩, rfl⟩
            · rintro ⟨⟨x', a⟩, ⟨ha, hc⟩, rfl⟩
              exact hc.trans (hle x' a ha)
          rw [this]
          apply PK
          · exact hD_graph.inter (measurableSet_le measurable_const hw)
          · intro x
            have := (hw_usc x).isCompact_inter_preimage_Ici (hD_cpt x) c
            exact this
        set Marg : Set (E × A) := {p | p.2 ∈ D p.1 ∧ v p.1 ≤ w p} with hMarg
        obtain ⟨bs, hbsc, -, hbs⟩ := TopologicalSpace.exists_countable_basis A
        set U : ℕ → Set A := Set.enumerateCountable hbsc ∅ with hU
        have hUb : bs ⊆ Set.range U := Set.subset_range_enumerate hbsc ∅
        let step : ℕ → Set (E × A) → Set (E × A) := fun k Mk =>
          Mk ∩ {p | p.1 ∈ Prod.fst '' (Mk ∩ {q | q.2 ∈ closure (U k)}) → p.2 ∈ closure (U k)}
        let M : ℕ → Set (E × A) := fun k => Nat.rec Marg (fun k Mk => step k Mk) k
        have hM0 : M 0 = Marg := rfl
        have hMs : ∀ k, M (k+1) = step k (M k) := fun k => rfl
        have hMprop : ∀ k, MeasurableSet (M k) ∧ ∀ x, IsCompact {a | (x, a) ∈ M k} ∧
            ({a | (x, a) ∈ M k}).Nonempty := by
          intro k
          induction k with
          | zero =>
            rw [hM0]
            refine ⟨hD_graph.inter (measurableSet_le (hv.comp measurable_fst) hw), fun x => ⟨?_, ?_⟩⟩
            · have := (hw_usc x).isCompact_inter_preimage_Ici (hD_cpt x) (v x)
              exact this
            · obtain ⟨a, ha, hm⟩ := hmax x
              exact ⟨a, ha, (hveq x a ha hm).le⟩
          | succ k ih =>
            obtain ⟨hm, hc⟩ := ih
            rw [hMs]
            have hS : MeasurableSet (Prod.fst '' (M k ∩ {q | q.2 ∈ closure (U k)})) := by
              apply PK _ (hm.inter (measurable_snd isClosed_closure.measurableSet))
              intro x
              exact (hc x).1.inter_right isClosed_closure
            refine ⟨?_, fun x => ?_⟩
            · have : step k (M k) = M k ∩ ((Prod.fst ⁻¹' (Prod.fst '' (M k ∩ {q | q.2 ∈ closure (U k)})))ᶜ
                  ∪ Prod.snd ⁻¹' closure (U k)) := by
                ext p; simp only [step, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union,
                  Set.mem_compl_iff, Set.mem_preimage]; tauto
              rw [this]
              exact hm.inter ((measurable_fst hS).compl.union (measurable_snd isClosed_closure.measurableSet))
            · by_cases hx : x ∈ Prod.fst '' (M k ∩ {q | q.2 ∈ closure (U k)})
              · have : {a | (x, a) ∈ step k (M k)} = {a | (x, a) ∈ M k} ∩ closure (U k) := by
                  ext a; simp only [step, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
                rw [this]
                refine ⟨(hc x).1.inter_right isClosed_closure, ?_⟩
                obtain ⟨⟨x', a⟩, ⟨h1, h2⟩, rfl⟩ := hx
                exact ⟨a, h1, h2⟩
              · have : {a | (x, a) ∈ step k (M k)} = {a | (x, a) ∈ M k} := by
                  ext a; simp only [step, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
                rw [this]
                exact hc x
        have hMsub : ∀ k, M (k+1) ⊆ M k := fun k => by rw [hMs]; exact Set.inter_subset_left
        have hne : ∀ x, (⋂ k, {a | (x, a) ∈ M k}).Nonempty := by
          intro x
          apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          · intro i a ha; exact hMsub i ha
          · intro i; exact ((hMprop i).2 x).2
          · exact ((hMprop 0).2 x).1
          · intro i; exact ((hMprop i).2 x).1.isClosed
        choose f hf using hne
        have hfM : ∀ x k, (x, f x) ∈ M k := fun x k => Set.mem_iInter.mp (hf x) k
        have hf0 : ∀ x, f x ∈ D x ∧ v x ≤ w (x, f x) := fun x => hfM x 0
        have hpre : ∀ k, f ⁻¹' closure (U k) = Prod.fst '' (M k ∩ {q | q.2 ∈ closure (U k)}) := by
          intro k
          ext x
          constructor
          · intro hx
            exact ⟨(x, f x), ⟨hfM x k, hx⟩, rfl⟩
          · intro hx
            have := hfM x (k+1)
            rw [hMs] at this
            exact this.2 hx
        have hfm : Measurable f := by
          apply measurable_of_isOpen
          intro O hO
          have : f ⁻¹' O = ⋃ k, ⋃ (_ : closure (U k) ⊆ O), f ⁻¹' closure (U k) := by
            ext x
            simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
            constructor
            · intro hx
              obtain ⟨t, ht, hxt, hts⟩ := hbs.exists_closure_subset (hO.mem_nhds hx)
              obtain ⟨k, rfl⟩ := hUb ht
              exact ⟨k, hts, subset_closure hxt⟩
            · rintro ⟨k, hk, hx⟩
              exact hk hx
          rw [this]
          refine MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => ?_
          rw [hpre k]
          apply PK _ (((hMprop k).1).inter (measurable_snd isClosed_closure.measurableSet))
          intro x
          exact ((hMprop k).2 x).1.inter_right isClosed_closure
        have hfeq : ∀ x, w (x, f x) = v x := fun x => le_antisymm (hle x _ (hf0 x).1) (hf0 x).2
        refine ⟨f, hfm, fun x => (hf0 x).1, fun x a ha => (hle x a ha).trans (hfeq x).ge, hfeq, hv⟩
