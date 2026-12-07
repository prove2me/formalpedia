-- Prove2me | solution 1 for MerkleROM.VerifierLowerBound.certification_invariant
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:19:21.568539+00:00
-- url     : https://prove2.me/submissions/d8aec8a5-ba22-4993-9742-e6298879e7b2

import Definitions.hex_18.hex_29.Def_MerkleROM_VerifierLowerBound_protocol
import Definitions.hex_1a.hex_ee.Def_MerkleROM_VerifierLowerBound_product

set_option autoImplicit false
noncomputable section

namespace CIAux
open MerkleROM.VerifierLowerBound DynOracleConn

lemma transcript_mem {Q A B : Type} : ∀ (a : ProbeTree Q A B) (O : Q → A) (z : Q × A),
    z ∈ a.transcript O → O z.1 = z.2
  | .done _, O, z, h => by simp [ProbeTree.transcript] at h
  | .probe q k, O, z, h => by
    simp only [ProbeTree.transcript, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact transcript_mem _ O z h

lemma transcript_congr {Q A B : Type} : ∀ (a : ProbeTree Q A B) (O O' : Q → A),
    (∀ z ∈ a.transcript O, O' z.1 = z.2) → a.transcript O' = a.transcript O ∧ a.run O' = a.run O
  | .done _, O, O', _ => by simp [ProbeTree.transcript, ProbeTree.run]
  | .probe q k, O, O', h => by
    have h0 : O' q = O q := h (q, O q) (by simp [ProbeTree.transcript])
    have ih := transcript_congr (k (O q)) O O'
      (fun z hz => h z (by simp [ProbeTree.transcript, hz]))
    simp only [ProbeTree.transcript, ProbeTree.run, h0, ih.1, ih.2, and_self]

lemma mem_dom {X Y : Type} (T : Table X Y) (q : X) : q ∈ tableDomain T ↔ q ∈ T.map Prod.fst := by
  classical
  unfold tableDomain
  exact List.mem_toFinset

variable {theta lam n m : ℕ}

lemma lookup_cons {X Y : Type} [BEq X] [LawfulBEq X] (R : X → Y) :
    ∀ (W : List (X × Y)), (∀ z ∈ W, R z.1 = z.2) → ∀ q ∈ W.map Prod.fst, W.lookup q = some (R q)
  | [], _, q, hq => by simp at hq
  | (a, b) :: W, h, q, hq => by
    by_cases hqa : q = a
    · subst hqa
      have := h (q, b) (by simp)
      simp [List.lookup, this]
    · have hq' : q ∈ W.map Prod.fst := by
        simp only [List.map_cons, List.mem_cons] at hq
        rcases hq with h' | h'
        · exact absurd h' hqa
        · exact h'
      simp only [List.lookup, beq_false_of_ne hqa]
      exact lookup_cons R W (fun z hz => h z (by simp [hz])) q hq'

lemma tableOracle_eq (R : Bits theta → Bits lam) (W : Table (Bits theta) (Bits lam))
    (hW : ∀ z ∈ W, R z.1 = z.2) (q : Bits theta) (hq : q ∈ W.map Prod.fst) :
    tableOracle W q = R q := by
  classical
  unfold tableOracle
  rw [lookup_cons R W hW q hq]
  rfl

lemma certified_mono (S : Scheme theta lam n m) (k : ℕ) (c : Bits m)
    (T T' : Table (Bits theta) (Bits lam)) (h : ∀ z ∈ T, z ∈ T') (j : Fin n)
    (hc : Certified S k c T j) : Certified S k c T' j := by
  obtain ⟨b, W, hl, hm, ha⟩ := hc
  exact ⟨b, W, hl, fun z hz => h z (hm z hz), ha⟩

lemma certified_of_cover (S : Scheme theta lam n m) (k : ℕ) (c : Bits m) (j : Fin n) (b : Bool)
    (w : StringBits) (R : Bits theta → Bits lam) (T : Table (Bits theta) (Bits lam))
    (hacc : (S.verify c j b w).run R = true)
    (hlen : ((S.verify c j b w).transcript R).length ≤ k)
    (hT : ∀ z ∈ T, R z.1 = z.2)
    (hdom : tableDomain ((S.verify c j b w).transcript R) ⊆ tableDomain T) :
    Certified S k c T j := by
  set W := (S.verify c j b w).transcript R with hWdef
  have hWR : ∀ z ∈ W, R z.1 = z.2 := fun z hz => transcript_mem _ R z hz
  refine ⟨b, W, hlen, ?_, ?_⟩
  · intro z hz
    have hq : z.1 ∈ tableDomain T := hdom ((mem_dom W z.1).2 (List.mem_map_of_mem hz))
    obtain ⟨z', hz', hz1⟩ := List.mem_map.1 ((mem_dom T z.1).1 hq)
    have : z' = z := Prod.ext hz1 (by rw [← hT z' hz', ← hWR z hz, hz1])
    exact this ▸ hz'
  · refine ⟨⟨R, hWR⟩, w, ?_⟩
    have hc := transcript_congr (S.verify c j b w) R (tableOracle W)
      (fun z hz => by
        rw [tableOracle_eq R W hWR z.1 (List.mem_map_of_mem hz)]
        exact hWR z hz)
    refine ⟨hc.2.trans hacc, ?_⟩
    rw [hc.1]
    exact fun z hz => hz

lemma harden_ext (S : Scheme theta lam n m) (k p : ℕ) (c : Bits m) (R : Bits theta → Bits lam) :
    ∀ fuel (T : Table (Bits theta) (Bits lam)), ∃ L, (hardenSteps S k p c R fuel T).table = T ++ L ∧
      ∀ z ∈ L, R z.1 = z.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro T
    refine ⟨[], ?_, by simp⟩
    unfold hardenSteps
    split_ifs <;> simp
  | succ f ih =>
    intro T
    unfold hardenSteps
    split_ifs with h1 h2
    · exact ⟨[], by simp, by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · have aux : ∀ Y : Table (Bits theta) (Bits lam), (∀ z ∈ Y, R z.1 = z.2) →
          ∃ L, (hardenSteps S k p c R f (T ++ Y)).table = T ++ L ∧ ∀ z ∈ L, R z.1 = z.2 := by
        intro Y hY
        obtain ⟨L, hL, hLR⟩ := ih (T ++ Y)
        refine ⟨Y ++ L, by rw [hL, List.append_assoc], ?_⟩
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact hY z hz
        · exact hLR z hz
      simp only []
      rw [List.append_assoc]
      apply aux
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact transcript_mem _ R z hz
      · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hz; rfl

lemma foldl_prop {α : Type} (f : Finset α → α → Finset α) (P : α → Finset α → Prop)
    (hmono : ∀ c i, c ⊆ f c i) (hstep : ∀ c i, i ∈ f c i ∨ P i c)
    (hP : ∀ i c c', c ⊆ c' → P i c → P i c') :
    ∀ (l : List α) (c : Finset α), c ⊆ l.foldl f c ∧ ∀ j ∈ l, j ∈ l.foldl f c ∨ P j (l.foldl f c)
  | [], c => ⟨Finset.Subset.refl _, by simp⟩
  | i :: l, c => by
    obtain ⟨h1, h2⟩ := foldl_prop f P hmono hstep hP l (f c i)
    refine ⟨(hmono c i).trans h1, ?_⟩
    intro j hj
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hj with rfl | hj
    · rcases hstep c j with h | h
      · exact Or.inl (h1 h)
      · exact Or.inr (hP j c _ ((hmono c j).trans h1) h)
    · exact h2 j hj

lemma greedy_prop (S : Scheme theta lam n m) (k : ℕ) (c : Bits m)
    (W : Fin n → Table (Bits theta) (Bits lam)) (T : Table (Bits theta) (Bits lam)) (j : Fin n) :
    j ∈ greedyDisjoint S k c W T ∨ Certified S k c T j ∨
      ∃ j' ∈ greedyDisjoint S k c W T,
        ¬ Disjoint (MerkleROM.VerifierLowerBound.residual (W j) T)
          (MerkleROM.VerifierLowerBound.residual (W j') T) := by
  classical
  unfold greedyDisjoint
  refine (foldl_prop _ (fun i ch => Certified S k c T i ∨ ∃ j' ∈ ch,
      ¬ Disjoint (MerkleROM.VerifierLowerBound.residual (W i) T)
        (MerkleROM.VerifierLowerBound.residual (W j') T)) ?_ ?_ ?_ _ ∅).2 j (by simp)
  · intro ch i
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  · intro ch i
    split_ifs with h
    · exact Or.inl (Finset.mem_insert_self _ _)
    · right
      rcases not_and_or.1 h with h | h
      · exact Or.inl (not_not.1 h)
      · push Not at h
        exact Or.inr h
  · rintro i ch ch' hsub (h | ⟨j', hj', hd⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j', hsub hj', hd⟩

lemma decode_aux : ∀ (qs : List (Bits theta)) (tail : StringBits) (fuel : ℕ), qs.length < fuel →
    decodeQueries theta fuel (qs.flatMap (fun q => true :: List.ofFn q) ++ false :: tail) = qs
  | _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | [], tail, fuel+1, _ => by simp [decodeQueries]
  | q :: qs, tail, fuel+1, h => by
    simp only [List.flatMap_cons, List.cons_append, List.append_assoc, decodeQueries]
    rw [if_neg (by simp)]
    congr 1
    · funext i
      simp only [bitsFromList]
      rw [List.getElem?_append_left (by simp), List.getElem?_ofFn]
      simp
    · rw [List.drop_left' (by simp)]
      exact decode_aux qs tail fuel (by simp at h; omega)

lemma decoded_encode (qs : List (Bits theta)) (B : ℕ) :
    decodedQueries theta (encodeQueries qs B) = qs := by
  unfold decodedQueries encodeQueries
  simp only [List.append_assoc, List.singleton_append]
  apply decode_aux
  simp only [List.length_append, List.length_flatMap, List.length_cons, List.length_ofFn]
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, List.length_replicate]
  nlinarith

lemma mem_union (W : Fin n → Table (Bits theta) (Bits lam)) (T : Table (Bits theta) (Bits lam))
    (ch : Finset (Fin n)) (q : Bits theta) (j : Fin n) (hj : j ∈ ch)
    (hq : q ∈ MerkleROM.VerifierLowerBound.residual (W j) T) : q ∈ unionResidual W T ch := by
  unfold unionResidual
  exact Finset.mem_biUnion.2 ⟨j, hj, hq⟩

lemma step_claim (S : Scheme theta lam n m) (k : ℕ) (c : Bits m)
    (W : Fin n → Table (Bits theta) (Bits lam)) (R : Bits theta → Bits lam)
    (T0 T : Table (Bits theta) (Bits lam)) (r : ℕ)
    (hcov : ∀ j (T : Table (Bits theta) (Bits lam)), (∀ z ∈ T, R z.1 = z.2) →
      tableDomain (W j) ⊆ tableDomain T → Certified S k c T j)
    (hsub : ∀ z ∈ T0, z ∈ T) (hTR : ∀ z ∈ T, R z.1 = z.2)
    (hprev : ∀ j, Certified S k c T0 j ∨ r - 1 ≤ (tableDomain (W j) ∩ tableDomain T0).card)
    (j : Fin n) :
    Certified S k c (T ++ ((unionResidual W T (greedyDisjoint S k c W T)).toList.map
        fun q => (q, R q))) j ∨
      r ≤ (tableDomain (W j) ∩ tableDomain (T ++ ((unionResidual W T
        (greedyDisjoint S k c W T)).toList.map fun q => (q, R q)))).card := by
  set ch := greedyDisjoint S k c W T with hch
  set T' := T ++ ((unionResidual W T ch).toList.map fun q => (q, R q)) with hT'
  have hT'R : ∀ z ∈ T', R z.1 = z.2 := by
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hTR z hz
    · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hz; rfl
  have hTT' : ∀ z ∈ T, z ∈ T' := fun z hz => List.mem_append_left _ hz
  have hdom : ∀ (A B : Table (Bits theta) (Bits lam)), (∀ z ∈ A, z ∈ B) →
      tableDomain A ⊆ tableDomain B := by
    intro A B h q hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ((mem_dom A q).1 hq)
    exact (mem_dom B _).2 (List.mem_map_of_mem (h z hz))
  have hdomU : ∀ q ∈ unionResidual W T ch, q ∈ tableDomain T' := by
    intro q hq
    refine (mem_dom T' q).2 (List.mem_map.2 ⟨(q, R q), List.mem_append_right _ ?_, rfl⟩)
    exact List.mem_map.2 ⟨q, Finset.mem_toList.2 hq, rfl⟩
  by_cases hcov' : tableDomain (W j) ⊆ tableDomain T'
  · exact Or.inl (hcov j T' hT'R hcov')
  rcases hprev j with hc | hcard
  · exact Or.inl (certified_mono S k c T0 T' (fun z hz => hTT' z (hsub z hz)) j hc)
  rcases greedy_prop S k c W T j with hj | hc | ⟨j', hj', hd⟩
  · exfalso
    apply hcov'
    intro q hq
    by_cases hqT : q ∈ tableDomain T
    · exact hdom T T' hTT' hqT
    · exact hdomU q (mem_union W T ch q j hj (by
        unfold MerkleROM.VerifierLowerBound.residual; exact Finset.mem_sdiff.2 ⟨hq, hqT⟩))
  · exact Or.inl (certified_mono S k c T T' hTT' j hc)
  · right
    obtain ⟨q, hq1, hq2⟩ := Finset.not_disjoint_iff.1 hd
    have hq1' := hq1
    unfold MerkleROM.VerifierLowerBound.residual at hq1'
    obtain ⟨hqW, hqT⟩ := Finset.mem_sdiff.1 hq1'
    have hqT' : q ∈ tableDomain T' := hdomU q (mem_union W T ch q j' hj' hq2)
    have h01 : tableDomain (W j) ∩ tableDomain T0 ⊆ tableDomain (W j) ∩ tableDomain T :=
      Finset.inter_subset_inter (Finset.Subset.refl _) (hdom T0 T hsub)
    have h12 : tableDomain (W j) ∩ tableDomain T ⊂ tableDomain (W j) ∩ tableDomain T' := by
      rw [Finset.ssubset_iff_of_subset
        (Finset.inter_subset_inter (Finset.Subset.refl _) (hdom T T' hTT'))]
      exact ⟨q, Finset.mem_inter.2 ⟨hqW, hqT'⟩, fun h => hqT (Finset.mem_inter.1 h).2⟩
    have := Finset.card_le_card h01
    have := Finset.card_lt_card h12
    omega

def Claim (S : Scheme theta lam n m) (k : ℕ) (c : Bits m)
    (W : Fin n → Table (Bits theta) (Bits lam)) (s : RoundSnapshot theta lam) : Prop :=
  ∀ j, Certified S k c s.table j ∨ s.round ≤ (tableDomain (W j) ∩ tableDomain s.table).card

lemma rounds_inv (S : Scheme theta lam n m) (k p : ℕ) (x : Bits n)
    (o : HonestOutput n m) (W : Fin n → Table (Bits theta) (Bits lam))
    (R : Bits theta → Bits lam)
    (hcov : ∀ j (T : Table (Bits theta) (Bits lam)), (∀ z ∈ T, R z.1 = z.2) →
      tableDomain (W j) ⊆ tableDomain T → Certified S k o.commitment T j) :
    ∀ fuel r (st : ProtocolState theta lam n),
    (∀ z ∈ st.table, R z.1 = z.2) →
    (∀ j, Certified S k o.commitment st.table j ∨
      r - 1 ≤ (tableDomain (W j) ∩ tableDomain st.table).card) →
    (∀ s ∈ st.rounds, Claim S k o.commitment W s) →
    ∀ s ∈ (protocolRounds S k p x o W R fuel r st).rounds, Claim S k o.commitment W s
  | 0, r, st, _, _, hs => by simpa [protocolRounds] using hs
  | fuel+1, r, st, hTR, hprev, hs => by
    obtain ⟨L, hL, hLR⟩ := harden_ext S k p o.commitment R (3*p*n^2*lam) st.table
    have hL' : (harden S k p o.commitment st.table R).table = st.table ++ L := hL
    have hTR' : ∀ z ∈ (harden S k p o.commitment st.table R).table, R z.1 = z.2 := by
      rw [hL']
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hTR z hz
      · exact hLR z hz
    have hsub : ∀ z ∈ st.table, z ∈ (harden S k p o.commitment st.table R).table := by
      rw [hL']; exact fun z hz => List.mem_append_left _ hz
    have hstep := step_claim S k o.commitment W R st.table
      (harden S k p o.commitment st.table R).table r hcov hsub hTR' hprev
    simp only [protocolRounds]
    split
    · exact hs
    · exact hs
    · simp only [decoded_encode] at *
      split_ifs with h1 h2 h3
      · exact hs
      · exact hs
      · exact hs
      · split
        · intro s hs'
          rcases List.mem_append.1 hs' with h | h
          · exact hs s h
          · simp only [List.mem_singleton] at h
            subst h
            exact hstep
        · apply rounds_inv S k p x o W R hcov fuel (r+1)
          · intro z hz
            rcases List.mem_append.1 hz with hz | hz
            · exact hTR' z hz
            · obtain ⟨q, _, rfl⟩ := List.mem_map.1 hz; rfl
          · intro j
            simpa using hstep j
          · intro s hs'
            rcases List.mem_append.1 hs' with h | h
            · exact hs s h
            · simp only [List.mem_singleton] at h
              subst h
              exact hstep

theorem main_ci {theta lam n m : ℕ}
    (S : Scheme theta lam n m) (Q k : ℕ) (hS : QueryBounds S Q k) (x : Bits n)
    (a : Tree (Bits theta) (Bits lam) (HonestOutput n m)) (R : Bits theta → Bits lam)
    (round : RoundSnapshot theta lam)
    (hround : round ∈ (protocolRun S Q k x a R).rounds) :
    ∀ j : Fin n, Certified S k (a.run R).commitment round.table j ∨
      round.round ≤ (tableDomain (honestTables S x (a.run R) R j) ∩
        tableDomain round.table).card := by
  revert hround
  unfold protocolRun
  simp only []
  split_ifs with h
  · simp
  · intro hround
    have hcov : ∀ j (T : Table (Bits theta) (Bits lam)), (∀ z ∈ T, R z.1 = z.2) →
        tableDomain (honestTables S x (a.run R) R j) ⊆ tableDomain T →
        Certified S k (a.run R).commitment T j := by
      intro j T hT hd
      push Not at h
      exact certified_of_cover S k _ j (x j) _ R T (by simpa using h j) (hS.2 _ _ _ _ R) hT hd
    exact rounds_inv S k _ x (a.run R) (honestTables S x (a.run R) R) R hcov k 1 _
      (by simp) (by simp) (by simp) round hround

end CIAux

open MerkleROM.VerifierLowerBound in
theorem solution {theta lam n m : ℕ}
    (S : Scheme theta lam n m) (Q k : ℕ) (hS : QueryBounds S Q k)
    (htheta : 0 < theta) (hlam : 0 < lam) (x : Bits n)
    (a : Tree (Bits theta) (Bits lam) (HonestOutput n m))
    (ha : a ∈ (S.commit x).support) (R : Bits theta → Bits lam)
    (round : RoundSnapshot theta lam)
    (hround : round ∈ (protocolRun S Q k x a R).rounds) :
    ∀ j : Fin n, Certified S k (a.run R).commitment round.table j ∨
      round.round ≤ (tableDomain (honestTables S x (a.run R) R j) ∩ tableDomain round.table).card :=
  CIAux.main_ci S Q k hS x a R round hround

