-- Prove2me | solution 1 for MPCRO.decode
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T01:07:33.581543+00:00
-- url     : https://prove2.me/submissions/1ef8d2f1-e3dd-417e-98b7-f9648b890ff4

import Definitions.hex_0e.hex_2b.Def_MPCRO

open MPCRO PIRLB

namespace MPCRODecAux

/-- Kraft's inequality for a finite prefix-free set of bit strings. -/
lemma kraft : ∀ (L : ℕ) (W : Finset (List Bool)), (∀ w ∈ W, w.length ≤ L) →
    (∀ u ∈ W, ∀ v ∈ W, u <+: v → u = v) → ∑ w ∈ W, (1 / 2 : ℝ) ^ w.length ≤ 1 := by
  intro L
  induction L with
  | zero =>
    intro W hL _
    have : W ⊆ {[]} := fun w hw => by
      have := hL w hw; simp at this; simp [this]
    calc ∑ w ∈ W, (1 / 2 : ℝ) ^ w.length ≤ ∑ w ∈ ({[]} : Finset (List Bool)), (1 / 2 : ℝ) ^ w.length :=
          Finset.sum_le_sum_of_subset_of_nonneg this (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | succ L ih =>
    intro W hL hpf
    by_cases hnil : [] ∈ W
    · have : W = {[]} := by
        ext w; constructor
        · intro hw; have := hpf [] hnil w hw (List.nil_prefix); simp [← this]
        · intro hw; simp at hw; subst hw; exact hnil
      subst this; simp
    · -- split by the first bit
      have hsplit : ∀ b : Bool, ∑ w ∈ W.filter (fun w => w.head? = some b), (1 / 2 : ℝ) ^ w.length
          ≤ 1 / 2 := by
        intro b
        set Wb := W.filter (fun w => w.head? = some b)
        have hinj : Set.InjOn List.tail (Wb : Set (List Bool)) := by
          intro u hu v hv h
          simp only [Wb, Finset.coe_filter, Set.mem_setOf_eq] at hu hv
          cases u with
          | nil => simp at hu
          | cons x u =>
            cases v with
            | nil => simp at hv
            | cons y v => simp at hu hv h; rw [hu.2, hv.2, h]
        have hsum : ∑ w ∈ Wb, (1 / 2 : ℝ) ^ w.length =
            1 / 2 * ∑ u ∈ Wb.image List.tail, (1 / 2 : ℝ) ^ u.length := by
          rw [Finset.sum_image (fun u hu v hv h => hinj hu hv h), Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w hw
          simp only [Wb, Finset.mem_filter] at hw
          cases w with
          | nil => simp at hw
          | cons x w => simp [pow_succ]; ring
        rw [hsum]
        have := ih (Wb.image List.tail)
          (fun u hu => by
            simp only [Finset.mem_image] at hu
            obtain ⟨w, hw, rfl⟩ := hu
            have := hL w (Finset.mem_filter.1 hw).1
            simp; omega)
          (fun u hu v hv huv => by
            simp only [Finset.mem_image] at hu hv
            obtain ⟨w, hw, rfl⟩ := hu
            obtain ⟨w', hw', rfl⟩ := hv
            simp only [Wb, Finset.mem_filter] at hw hw'
            cases w with
            | nil => simp at hw
            | cons x w =>
              cases w' with
              | nil => simp at hw'
              | cons y w' =>
                simp only [Option.some.injEq, List.head?_cons] at hw hw'
                have hxy : x = y := hw.2.trans hw'.2.symm
                subst hxy
                have := hpf _ hw.1 _ hw'.1 ((List.prefix_cons_inj x).2 huv)
                simp at this ⊢; exact this)
        linarith
      have hW : W = W.filter (fun w => w.head? = some false) ∪
          W.filter (fun w => w.head? = some true) := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hw
          cases w with
          | nil => exact absurd hw hnil
          | cons x w => cases x <;> simp [hw]
        · rintro (h | h) <;> exact h.1
      rw [hW, Finset.sum_union (by
        rw [Finset.disjoint_filter]; intro w _ h1 h2; rw [h1] at h2; simp at h2)]
      linarith [hsplit false, hsplit true]

/-- Kraft's inequality for sequences of `L` messages, each prefix-free given the earlier ones. -/
lemma slot_kraft : ∀ (L : ℕ) (A : Finset (List (List Bool))), (∀ s ∈ A, s.length = L) →
    (∀ s ∈ A, ∀ s' ∈ A, ∀ k, k < L → (∀ k', k' < k → s.getD k' [] = s'.getD k' []) →
      s.getD k [] <+: s'.getD k [] → s.getD k [] = s'.getD k []) →
    ∑ s ∈ A, (1 / 2 : ℝ) ^ (s.map List.length).sum ≤ 1 := by
  intro L
  induction L with
  | zero =>
    intro A hL _
    have : A ⊆ {[]} := fun s hs => by
      have := hL s hs; simp at this; simp [this]
    calc ∑ s ∈ A, (1 / 2 : ℝ) ^ (s.map List.length).sum
          ≤ ∑ s ∈ ({[]} : Finset (List (List Bool))), (1 / 2 : ℝ) ^ (s.map List.length).sum :=
          Finset.sum_le_sum_of_subset_of_nonneg this (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | succ L ih =>
    intro A hL hpf
    set F := A.image (fun s => s.headD [])
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => s.headD []) (t := F)
      (fun s hs => Finset.mem_image_of_mem _ hs)]
    have hin : ∀ m ∈ F, ∑ s ∈ A.filter (fun s => s.headD [] = m),
        (1 / 2 : ℝ) ^ (s.map List.length).sum ≤ (1 / 2 : ℝ) ^ m.length := by
      intro m _
      set Am := A.filter (fun s => s.headD [] = m)
      have hcons : ∀ s ∈ Am, s = m :: s.tail := by
        intro s hs
        simp only [Am, Finset.mem_filter] at hs
        have := hL s hs.1
        cases s with
        | nil => simp at this
        | cons x s => simp at hs ⊢; exact hs.2
      have hinj : Set.InjOn List.tail (Am : Set (List (List Bool))) := by
        intro u hu v hv h
        rw [hcons u hu, hcons v hv, h]
      have e1 : ∑ s ∈ Am, (1 / 2 : ℝ) ^ (s.map List.length).sum =
          ∑ s ∈ Am, (1 / 2 : ℝ) ^ m.length * (1 / 2 : ℝ) ^ (s.tail.map List.length).sum := by
        apply Finset.sum_congr rfl
        intro s hs
        conv_lhs => rw [hcons s hs]
        simp only [List.map_cons, List.sum_cons, pow_add]
      have e2 : ∑ s ∈ Am, (1 / 2 : ℝ) ^ (s.tail.map List.length).sum =
          ∑ u ∈ Am.image List.tail, (1 / 2 : ℝ) ^ (u.map List.length).sum :=
        (Finset.sum_image (f := fun u : List (List Bool) => (1 / 2 : ℝ) ^ (u.map List.length).sum)
          (fun u hu v hv h => hinj hu hv h)).symm
      rw [e1, ← Finset.mul_sum, e2]
      have := ih (Am.image List.tail)
        (fun u hu => by
          simp only [Finset.mem_image] at hu
          obtain ⟨s, hs, rfl⟩ := hu
          have := hL s (Finset.mem_filter.1 hs).1
          simp; omega)
        (fun u hu u' hu' k hk hagree hpre => by
          simp only [Finset.mem_image] at hu hu'
          obtain ⟨s, hs, rfl⟩ := hu
          obtain ⟨s', hs', rfl⟩ := hu'
          have e := hcons s hs
          have e' := hcons s' hs'
          have := hpf s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 (k + 1)
            (by omega)
            (fun k' hk' => by
              rw [e, e']
              rcases k' with _ | k'
              · rfl
              · simp only [List.getD_cons_succ]; exact hagree k' (by omega))
            (by rw [e, e']; simpa using hpre)
          rw [e, e'] at this; simpa using this)
      have hpos : (0 : ℝ) ≤ (1 / 2) ^ m.length := by positivity
      nlinarith
    calc ∑ m ∈ F, ∑ s ∈ A.filter (fun s => s.headD [] = m), (1 / 2 : ℝ) ^ (s.map List.length).sum
        ≤ ∑ m ∈ F, (1 / 2 : ℝ) ^ m.length := Finset.sum_le_sum hin
      _ ≤ 1 := kraft (F.sup List.length) F (fun m hm => Finset.le_sup (f := List.length) hm)
          (fun u hu v hv huv => by
            simp only [F, Finset.mem_image] at hu hv
            obtain ⟨s, hs, rfl⟩ := hu
            obtain ⟨s', hs', rfl⟩ := hv
            have h1 := hL s hs
            have h2 := hL s' hs'
            have := hpf s hs s' hs' 0 (by omega) (fun k' hk' => by omega)
            cases s with
            | nil => simp at h1
            | cons x s =>
              cases s' with
              | nil => simp at h2
              | cons y s' => simp at this huv ⊢; exact this huv)

section Transcripts

variable {n : ℕ}

/-- The messages of a transcript with `R` rounds, slot by slot: round, sender, receiver. -/
def seqOf (R : ℕ) (τ : Transcript n) : List (List Bool) :=
  List.ofFn fun k : Fin (R * (n * n)) =>
    msgAt τ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2

/-- The slot of round `j`, sender `a`, receiver `b`. -/
def slot (R : ℕ) (j : Fin R) (a b : Fin n) : Fin (R * (n * n)) :=
  finProdFinEquiv (j, finProdFinEquiv (a, b))

lemma slot_val (R : ℕ) (j : Fin R) (a b : Fin n) :
    (slot R j a b : ℕ) = b + n * a + n * n * j := by
  simp [slot, finProdFinEquiv]

lemma seqOf_length (R : ℕ) (τ : Transcript n) : (seqOf R τ).length = R * (n * n) := by
  simp [seqOf]

lemma seqOf_getD (R : ℕ) (τ : Transcript n) (j : Fin R) (a b : Fin n) :
    (seqOf R τ).getD (slot R j a b) [] = msgAt τ j a b := by
  rw [List.getD_eq_getElem _ _ (by rw [seqOf_length]; exact (slot R j a b).2)]
  simp only [seqOf, List.getElem_ofFn, slot, Fin.eta, Equiv.symm_apply_apply]

lemma seqOf_getD' (R : ℕ) (τ : Transcript n) (k : Fin (R * (n * n))) :
    (seqOf R τ).getD k [] = msgAt τ (finProdFinEquiv.symm k).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2 := by
  rw [List.getD_eq_getElem _ _ (by rw [seqOf_length]; exact k.2)]
  simp [seqOf]

lemma seqOf_sum (R : ℕ) (τ : Transcript n) :
    ((seqOf R τ).map List.length).sum = ∑ j : Fin R, ∑ a : Fin n, ∑ b : Fin n, (msgAt τ j a b).length := by
  rw [seqOf, List.map_ofFn, List.sum_ofFn]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

lemma msgAt_getElem (τ : Transcript n) (j : ℕ) (h : j < τ.length) (a b : Fin n) :
    msgAt τ j a b = τ[j] a b := by
  simp only [msgAt]; rw [List.getD_eq_getElem _ _ h]

lemma cost_eq (τ : Transcript n) :
    cost τ = ∑ j : Fin τ.length, ∑ a : Fin n, ∑ b : Fin n,
      if a = b then 0 else (msgAt τ j a b).length := by
  unfold cost
  conv_lhs => rw [← List.ofFn_getElem (xs := τ)]
  rw [List.map_ofFn, List.sum_ofFn]
  apply Finset.sum_congr rfl; intro j _
  simp [msgAt_getElem τ j j.2]

lemma cut_length (S : Finset (Fin n)) (τ : Transcript n) : (cut S τ).length = τ.length := by
  simp [cut]

lemma msgAt_cut (S : Finset (Fin n)) (τ : Transcript n) (j : ℕ) (a b : Fin n) :
    msgAt (cut S τ) j a b = if (a ∈ S ↔ b ∈ S) then [] else msgAt τ j a b := by
  simp only [msgAt, cut, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases τ[j]? <;> simp

lemma cost_cut_seq (R : ℕ) (S : Finset (Fin n)) (τ : Transcript n) (hR : τ.length = R) :
    (cost (cut S τ) : ℕ) = ((seqOf R (cut S τ)).map List.length).sum := by
  rw [seqOf_sum, cost_eq]
  rw [cut_length, hR]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  split_ifs with hab
  · subst hab; rw [msgAt_cut]; simp
  · rfl

lemma seqOf_inj (R : ℕ) (τ τ' : Transcript n) (h1 : τ.length = R) (h2 : τ'.length = R)
    (h : seqOf R τ = seqOf R τ') : τ = τ' := by
  apply List.ext_getElem (by rw [h1, h2])
  intro j hj hj'
  funext a b
  have := congrArg (fun s => s.getD (slot R ⟨j, by omega⟩ a b) []) h
  simp only [seqOf_getD] at this
  rwa [msgAt_getElem _ _ hj, msgAt_getElem _ _ hj'] at this

end Transcripts

lemma pair_lt {n : ℕ} (a b : Fin n) : (b : ℕ) + n * a < n * n := by
  have ha := a.2; have hb := b.2
  nlinarith

lemma slot_lt_of_lt {n R : ℕ} (j' : ℕ) (j : Fin R) (hj : j' < j) (a b a' b' : Fin n) :
    (b : ℕ) + n * a + n * n * j' < b' + n * a' + n * n * j := by
  have h1 := pair_lt a b
  have h2 : n * n * j' + n * n ≤ n * n * j := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  omega

lemma trans_length {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {In Out : Fin n → Type}
    (P : Protocol n X ℓ In Out) (x : ∀ a, In a) (ω : P.Coins) :
    (P.trans x ω).length = P.rounds := by
  have key : ∀ k (st : ExecState n X ℓ),
      ((P.step ω.1 x (P.corr ω) ω.2.2)^[k] st).msgs.length = st.msgs.length + k := by
    intro k
    induction k with
    | zero => intro st; rfl
    | succ k ih =>
      intro st
      rw [Function.iterate_succ_apply, ih]
      simp [Protocol.step]; ring
  simp [Protocol.trans, Protocol.exec, key]

/-- Kraft's inequality for the cut transcripts of a protocol with self-delimiting messages. -/
lemma trans_kraft {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {In Out : Fin n → Type}
    (P : Protocol n X ℓ In Out) (S : Finset (Fin n)) {Ω : Type} [Fintype Ω]
    (inp : Ω → ∀ a, In a) (hsd : P.SelfDelimiting) :
    ∑ t ∈ Finset.univ.image (fun p : Ω × P.Coins => cut S (P.trans (inp p.1) p.2)),
      (1 / 2 : ℝ) ^ cost t ≤ 1 := by
  set T := Finset.univ.image (fun p : Ω × P.Coins => cut S (P.trans (inp p.1) p.2)) with hT
  set R := P.rounds
  have hlen : ∀ t ∈ T, t.length = R := by
    intro t ht
    simp only [hT, Finset.mem_image] at ht
    obtain ⟨p, -, rfl⟩ := ht
    rw [cut_length, trans_length]
  have hinj : Set.InjOn (seqOf R) (T : Set (Transcript n)) := fun t ht t' ht' h =>
    seqOf_inj R t t' (hlen t ht) (hlen t' ht') h
  have e : ∑ t ∈ T, (1 / 2 : ℝ) ^ cost t =
      ∑ s ∈ T.image (seqOf R), (1 / 2 : ℝ) ^ (s.map List.length).sum := by
    rw [Finset.sum_image (fun t ht t' ht' h => hinj ht ht' h)]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [hT, Finset.mem_image] at ht
    obtain ⟨p, -, rfl⟩ := ht
    rw [cost_cut_seq R S _ (trans_length P _ _)]
  rw [e]
  apply slot_kraft (R * (n * n))
  · intro s hs
    simp only [Finset.mem_image] at hs
    obtain ⟨t, -, rfl⟩ := hs
    exact seqOf_length R t
  intro s hs s' hs' k hk hagree hpre
  simp only [Finset.mem_image] at hs hs'
  obtain ⟨t, ht, rfl⟩ := hs
  obtain ⟨t', ht', rfl⟩ := hs'
  simp only [hT, Finset.mem_image] at ht ht'
  obtain ⟨p, -, rfl⟩ := ht
  obtain ⟨p', -, rfl⟩ := ht'
  set kk : Fin (R * (n * n)) := ⟨k, hk⟩
  set j := (finProdFinEquiv.symm kk).1
  set a := (finProdFinEquiv.symm (finProdFinEquiv.symm kk).2).1
  set b := (finProdFinEquiv.symm (finProdFinEquiv.symm kk).2).2
  have hkk : slot R j a b = kk := by
    simp only [slot, j, a, b, Prod.mk.eta, Equiv.apply_symm_apply]
  have hkv : k = b + n * a + n * n * j := by
    have := slot_val R j a b; rw [hkk] at this; exact this
  have hg : ∀ t : Transcript n, (seqOf R t).getD k [] = msgAt t j a b := by
    intro t; rw [← seqOf_getD R t j a b, hkk]
  rw [hg, hg] at hpre ⊢
  rw [msgAt_cut, msgAt_cut] at hpre ⊢
  by_cases hc : (a ∈ S ↔ b ∈ S)
  · simp [hc]
  simp only [if_neg hc] at hpre ⊢
  have hab : a ≠ b := fun h => hc (by rw [h])
  apply hsd _ _ _ _ j a b hab _ hpre
  intro j' hj'
  have hjR : j' < R := lt_trans hj' j.2
  have hcba : ¬ (b ∈ S ↔ a ∈ S) := fun h => hc h.symm
  have e1 := hagree (slot R ⟨j', hjR⟩ a b) (by rw [slot_val, hkv]; exact slot_lt_of_lt j' j hj' a b a b)
  have e2 := hagree (slot R ⟨j', hjR⟩ b a) (by rw [slot_val, hkv]; exact slot_lt_of_lt j' j hj' b a a b)
  rw [seqOf_getD, seqOf_getD, msgAt_cut, msgAt_cut, if_neg hc, if_neg hc] at e1
  rw [seqOf_getD, seqOf_getD, msgAt_cut, msgAt_cut, if_neg hcba, if_neg hcba] at e2
  exact ⟨e1, e2⟩

section Prob

variable {Ω : Type*} [Fintype Ω]

lemma prob_eq_card (A : Ω → Prop) [DecidablePred A] :
    prob A = ((Finset.univ.filter A).card : ℝ) / Fintype.card Ω := by
  unfold prob
  congr 2
  convert rfl

lemma prob_mono (A B : Ω → Prop) (h : ∀ x, A x → B x) : prob A ≤ prob B := by
  classical
  rw [prob_eq_card, prob_eq_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by simp at hx ⊢; exact h x hx)

lemma prob_pos [Nonempty Ω] (A : Ω → Prop) (x : Ω) (hx : A x) : 0 < prob A := by
  classical
  rw [prob_eq_card]
  apply div_pos _ (by exact_mod_cast Fintype.card_pos)
  exact_mod_cast Finset.card_pos.2 ⟨x, by simp [hx]⟩

lemma avg_add (f g : Ω → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib, add_div]

lemma avg_mul_left (c : ℝ) (f : Ω → ℝ) : avg (fun x => c * f x) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp

lemma avg_sum {ι : Type*} [Fintype ι] (F : ι → Ω → ℝ) :
    avg (fun x => ∑ i, F i x) = ∑ i, avg (F i) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]

lemma avg_mono (f g : Ω → ℝ) (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

lemma avg_ite [Nonempty Ω] (A : Ω → Prop) [DecidablePred A] (a b : ℝ) :
    avg (fun x => if A x then a else b) = prob A * a + (1 - prob A) * b := by
  rw [prob_eq_card]
  unfold avg
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ) A
  rw [Finset.card_univ] at hsplit
  have : ((Finset.univ.filter fun x => ¬ A x).card : ℝ) =
      Fintype.card Ω - (Finset.univ.filter A).card := by
    rw [← hsplit]; push_cast; ring
  rw [this]
  field_simp

/-- Gibbs' inequality, on the sample space. -/
lemma gibbs [Nonempty Ω] {Z : Type*} [DecidableEq Z] (φ : Ω → Z) (R : Z → ℝ)
    (hR : ∀ x, 0 < R (φ x)) (hsum : ∑ z ∈ Finset.univ.image φ, R z ≤ 1) :
    avg (fun x => Real.log (R (φ x))) ≤ avg (fun x => Real.log (prob fun y => φ y = φ x)) := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hp : ∀ x, 0 < prob (fun y => φ y = φ x) := fun x => prob_pos _ x rfl
  have hfib : ∀ x, prob (fun y => φ y = φ x) =
      ((Finset.univ.filter fun y => φ y = φ x).card : ℝ) / Fintype.card Ω :=
    fun x => prob_eq_card _
  have key : avg (fun x => R (φ x) / prob (fun y => φ y = φ x)) = ∑ z ∈ Finset.univ.image φ, R z := by
    unfold avg
    have : ∀ x, R (φ x) / prob (fun y => φ y = φ x) / Fintype.card Ω =
        (fun z => R z / ((Finset.univ.filter fun y => φ y = z).card : ℝ)) (φ x) := by
      intro x
      rw [hfib]
      have : (0 : ℝ) < (Finset.univ.filter fun y => φ y = φ x).card := by
        exact_mod_cast Finset.card_pos.2 ⟨x, by simp⟩
      field_simp
    set F : Z → ℝ := fun z => R z / ((Finset.univ.filter fun y => φ y = z).card : ℝ) with hF
    rw [Finset.sum_div, Finset.sum_congr rfl (fun x _ => this x), Finset.sum_comp (f := F) (g := φ)]
    apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    have : (0 : ℝ) < (Finset.univ.filter fun y => φ y = φ x).card := by
      exact_mod_cast Finset.card_pos.2 ⟨x, by simp⟩
    rw [nsmul_eq_mul, hF]
    field_simp
  have h1 : ∀ x, Real.log (R (φ x)) - Real.log (prob fun y => φ y = φ x) ≤
      R (φ x) / prob (fun y => φ y = φ x) - 1 := by
    intro x
    rw [← Real.log_div (hR x).ne' (hp x).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hR x) (hp x))
  have h2 := avg_mono _ _ h1
  have e1 : avg (fun x => Real.log (R (φ x)) - Real.log (prob fun y => φ y = φ x)) =
      avg (fun x => Real.log (R (φ x))) - avg (fun x => Real.log (prob fun y => φ y = φ x)) := by
    rw [show (fun x => Real.log (R (φ x)) - Real.log (prob fun y => φ y = φ x)) =
      fun x => Real.log (R (φ x)) + (-1) * Real.log (prob fun y => φ y = φ x) by
        funext x; ring, avg_add, avg_mul_left]; ring
  have e2 : avg (fun x => R (φ x) / prob (fun y => φ y = φ x) - 1) =
      avg (fun x => R (φ x) / prob (fun y => φ y = φ x)) - 1 := by
    rw [show (fun x => R (φ x) / prob (fun y => φ y = φ x) - 1) =
      fun x => R (φ x) / prob (fun y => φ y = φ x) + (fun _ => (-1 : ℝ)) x by
        funext x; simp; ring, avg_add, avg_const]; ring
  rw [e1, e2, key] at h2
  linarith

end Prob

lemma log_lb (x : ℝ) (hx : |x| < 1) :
    -(∑ i ∈ Finset.range 6, x ^ (i + 1) / (i + 1)) - |x| ^ 7 / (1 - |x|) ≤ Real.log (1 - x) := by
  have := Real.abs_log_sub_add_sum_range_le hx 6
  have h2 := (abs_le.1 this).1
  linarith

lemma hb_bound : -(49 / 50 : ℝ) * Real.log 2 ≤
    59 / 100 * Real.log (59 / 100) + 41 / 100 * Real.log (41 / 100) := by
  have e1 : Real.log (59 / 100) = Real.log (1 - (-(18 / 100))) - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have e2 : Real.log (41 / 100) = Real.log (1 - 18 / 100) - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have l1 := log_lb (-(18 / 100)) (by rw [abs_neg, abs_of_pos (by norm_num)]; norm_num)
  have l2 := log_lb (18 / 100) (by rw [abs_of_pos (by norm_num)]; norm_num)
  rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 18 / 100)] at l1
  rw [abs_of_pos (by norm_num : (0:ℝ) < 18 / 100)] at l2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at l1 l2
  norm_num at l1 l2
  have hl2 := Real.log_two_lt_d9
  rw [e1, e2]
  nlinarith

lemma prob_fst_eq {A B : Type*} [Fintype A] [Fintype B] (a : A) (C : B → Prop) :
    prob (fun y : A × B => y.1 = a ∧ C y.2) = prob C / Fintype.card A := by
  classical
  rw [prob_eq_card, prob_eq_card]
  have : (Finset.univ.filter fun y : A × B => y.1 = a ∧ C y.2) = ({a} : Finset A) ×ˢ (Finset.univ.filter C) := by
    ext ⟨a', b⟩; simp [and_comm, eq_comm]
  rw [this, Finset.card_product, Fintype.card_prod]
  simp only [Finset.card_singleton, one_mul, Nat.cast_mul]
  rw [div_div, mul_comm]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (A : Ω → Prop) : 0 ≤ prob A := by
  classical
  rw [prob_eq_card]; positivity

end MPCRODecAux

open MPCRODecAux

theorem solution {n : ℕ} {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {In Out : Fin n → Type}
    (P : Protocol n X ℓ In Out) (S : Finset (Fin n)) (N : ℕ)
    (y : (Fin N → Bool) → ∀ a, In a)
    (G : Fin N → KAQROM.Oracle X ℓ → (Fin n → Option P.Corr) → Transcript n → Bool)
    (hsd : P.SelfDelimiting)
    (hG : ∀ i, 59 / 100 ≤ prob fun p : (Fin N → Bool) × P.Coins =>
      G i p.2.1 (P.corrOn S (P.corr p.2)) (cut S (P.trans (y p.1) p.2)) = p.1 i) :
    (N : ℝ) / 50 ≤
      avg fun p : (Fin N → Bool) × P.Coins => (cost (cut S (P.trans (y p.1) p.2)) : ℝ) := by
  classical
  let V : P.Coins → KAQROM.Oracle X ℓ × (Fin n → Option P.Corr) :=
    fun ω => (ω.1, P.corrOn S (P.corr ω))
  let T : (Fin N → Bool) × P.Coins → Transcript n := fun p => cut S (P.trans (y p.1) p.2)
  let φ : (Fin N → Bool) × P.Coins →
      (Fin N → Bool) × Transcript n × (KAQROM.Oracle X ℓ × (Fin n → Option P.Corr)) :=
    fun p => (p.1, T p, V p.2)
  let qv : Fin N → Bool → Transcript n → KAQROM.Oracle X ℓ × (Fin n → Option P.Corr) → ℝ :=
    fun i b t v => if G i v.1 v.2 t = b then 59 / 100 else 41 / 100
  let Q : (Fin N → Bool) → Transcript n → KAQROM.Oracle X ℓ × (Fin n → Option P.Corr) → ℝ :=
    fun d t v => ∏ i, qv i (d i) t v
  let pV : KAQROM.Oracle X ℓ × (Fin n → Option P.Corr) → ℝ := fun v => prob fun ω => V ω = v
  let R : (Fin N → Bool) × Transcript n × (KAQROM.Oracle X ℓ × (Fin n → Option P.Corr)) → ℝ :=
    fun z => (1 / 2 : ℝ) ^ cost z.2.1 * Q z.1 z.2.1 z.2.2 * pV z.2.2
  have hqpos : ∀ i b t v, 0 < qv i b t v := by
    intro i b t v; simp only [qv]; split_ifs <;> norm_num
  have hQpos : ∀ d t v, 0 < Q d t v := fun d t v =>
    Finset.prod_pos (fun i _ => hqpos i _ t v)
  have hpV : ∀ ω, 0 < pV (V ω) := fun ω => prob_pos _ ω rfl
  have hRpos : ∀ p, 0 < R (φ p) := fun p =>
    mul_pos (mul_pos (by positivity) (hQpos _ _ _)) (hpV _)
  have hRnn : ∀ z, 0 ≤ R z := fun z =>
    mul_nonneg (mul_nonneg (by positivity) (hQpos _ _ _).le) (prob_nonneg _)
  have hQsum : ∀ t v, ∑ d, Q d t v = 1 := by
    intro t v
    simp only [Q]
    rw [← Fintype.prod_sum (fun i b => qv i b t v)]
    apply Finset.prod_eq_one; intro i _
    simp only [qv, Fintype.sum_bool]
    cases G i v.1 v.2 t <;> norm_num
  have hpVsum : ∑ v ∈ Finset.univ.image V, pV v ≤ 1 := by
    simp only [pV]
    simp_rw [prob_eq_card]
    rw [← Finset.sum_div, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image, Finset.card_univ]
    rw [div_self (by exact_mod_cast Fintype.card_ne_zero)]
  have hsum : ∑ z ∈ Finset.univ.image φ, R z ≤ 1 := by
    set IT := Finset.univ.image T
    set IV := Finset.univ.image V
    calc ∑ z ∈ Finset.univ.image φ, R z ≤ ∑ z ∈ Finset.univ ×ˢ (IT ×ˢ IV), R z := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro z hz
            obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
            simp [φ, IT, IV]
          · intro z _ _; exact hRnn z
      _ = ∑ tv ∈ IT ×ˢ IV, ∑ d, R (d, tv) := by rw [Finset.sum_product, Finset.sum_comm]
      _ = ∑ tv ∈ IT ×ˢ IV, (1 / 2 : ℝ) ^ cost tv.1 * pV tv.2 := by
          apply Finset.sum_congr rfl; intro tv _
          simp only [R]
          rw [← Finset.sum_mul, ← Finset.mul_sum, hQsum, mul_one]
      _ = ∑ t ∈ IT, (1 / 2 : ℝ) ^ cost t * ∑ v ∈ IV, pV v := by
          rw [Finset.sum_product]; simp_rw [Finset.mul_sum]
      _ ≤ ∑ t ∈ IT, (1 / 2 : ℝ) ^ cost t * 1 := by
          apply Finset.sum_le_sum; intro t _
          exact mul_le_mul_of_nonneg_left hpVsum (by positivity)
      _ ≤ 1 := by
          simp only [mul_one]
          exact trans_kraft P S y hsd
  have hg := gibbs φ R hRpos hsum
  have hpb : ∀ x, prob (fun z => φ z = φ x) ≤ pV (V x.2) / 2 ^ N := by
    intro x
    calc prob (fun z => φ z = φ x)
        ≤ prob (fun z : (Fin N → Bool) × P.Coins => z.1 = x.1 ∧ V z.2 = V x.2) :=
          prob_mono _ _ (fun z h => by
            simp only [φ, Prod.mk.injEq] at h; exact ⟨h.1, h.2.2⟩)
      _ = prob (fun ω : P.Coins => V ω = V x.2) / Fintype.card (Fin N → Bool) :=
          prob_fst_eq x.1 (fun ω : P.Coins => V ω = V x.2)
      _ = pV (V x.2) / 2 ^ N := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- log of the joint probability
  have hlogp : ∀ x, Real.log (prob fun z => φ z = φ x) ≤ Real.log (pV (V x.2)) - N * Real.log 2 := by
    intro x
    calc Real.log (prob fun z => φ z = φ x) ≤ Real.log (pV (V x.2) / 2 ^ N) :=
          Real.log_le_log (prob_pos _ x rfl) (hpb x)
      _ = _ := by rw [Real.log_div (hpV _).ne' (by positivity), Real.log_pow]
  -- log of R
  have hlogR : ∀ x, Real.log (R (φ x)) =
      -(cost (T x) : ℝ) * Real.log 2 + Real.log (Q x.1 (T x) (V x.2)) + Real.log (pV (V x.2)) := by
    intro x
    simp only [R, φ]
    rw [Real.log_mul (by positivity) (hpV _).ne', Real.log_mul (by positivity) (hQpos _ _ _).ne',
      Real.log_pow, one_div, Real.log_inv]
    ring
  -- log of Q
  have hlogQ : ∀ x, Real.log (Q x.1 (T x) (V x.2)) = ∑ i, (if G i x.2.1 (P.corrOn S (P.corr x.2)) (T x) = x.1 i
      then Real.log (59 / 100) else Real.log (41 / 100)) := by
    intro x
    simp only [Q]
    rw [Real.log_prod (fun i _ => (hqpos _ _ _ _).ne')]
    apply Finset.sum_congr rfl; intro i _
    simp only [qv]
    split_ifs <;> rfl
  have hQavg : (N : ℝ) * (59 / 100 * Real.log (59 / 100) + 41 / 100 * Real.log (41 / 100)) ≤
      avg (fun x => Real.log (Q x.1 (T x) (V x.2))) := by
    simp_rw [hlogQ]
    rw [avg_sum]
    have hlog : Real.log (41 / 100) ≤ Real.log (59 / 100) :=
      Real.log_le_log (by norm_num) (by norm_num)
    calc (N : ℝ) * (59 / 100 * Real.log (59 / 100) + 41 / 100 * Real.log (41 / 100))
        = ∑ _i : Fin N, (59 / 100 * Real.log (59 / 100) + 41 / 100 * Real.log (41 / 100)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro i _
          rw [avg_ite]
          have := hG i
          nlinarith
  -- combine
  have e1 : avg (fun x => Real.log (R (φ x))) =
      -(Real.log 2) * avg (fun x => (cost (T x) : ℝ)) +
        avg (fun x : (Fin N → Bool) × P.Coins => Real.log (Q x.1 (T x) (V x.2)))
        + avg (fun x : (Fin N → Bool) × P.Coins => Real.log (pV (V x.2))) := by
    simp_rw [hlogR]
    rw [avg_add, avg_add]
    rw [show (fun x : (Fin N → Bool) × P.Coins => -(cost (T x) : ℝ) * Real.log 2) =
      fun x => -(Real.log 2) * (cost (T x) : ℝ) by funext x; ring, avg_mul_left]
  have e2 : avg (fun x : (Fin N → Bool) × P.Coins => Real.log (pV (V x.2)) - N * Real.log 2) =
      avg (fun x : (Fin N → Bool) × P.Coins => Real.log (pV (V x.2))) - N * Real.log 2 := by
    rw [show (fun x : (Fin N → Bool) × P.Coins => Real.log (pV (V x.2)) - N * Real.log 2) =
      fun x : (Fin N → Bool) × P.Coins => Real.log (pV (V x.2)) + (fun _ => -(N * Real.log 2)) x by
        funext x; simp only; ring,
      avg_add, avg_const]; ring
  have h3 := le_trans hg (avg_mono _ _ hlogp)
  rw [e1, e2] at h3
  have hb := hb_bound
  have hcost : (N : ℝ) / 50 * Real.log 2 ≤ Real.log 2 * avg (fun x => (cost (T x) : ℝ)) := by
    nlinarith
  have : (N : ℝ) / 50 ≤ avg (fun x => (cost (T x) : ℝ)) := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  exact this

