-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.star_protocol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:43:27.676206+00:00
-- url     : https://prove2.me/submissions/c0ccaae0-be9b-4cbc-970b-91ec105269c2

import Definitions.hex_7e.hex_8e.Def_SpatialHalfspace_FullLabels_Protocol

open MeasureTheory
open scoped ENNReal

namespace StarAux
open SpatialHalfspace.FullLabels

set_option linter.unusedSectionVars false

variable {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U) {Inp Out : Type} [MeasurableSpace Inp]
  (L : ℕ) (msg : U → Inp → (Fin L → Bool)) (dec : (U → Fin L → Bool) → Out)

noncomputable def sendF (v w : Fin S.N) (k : ℕ) (i : Option Inp) : Option Bool := by
  classical
  exact if hk : k < L then
    (if w = S.root then
      (match i with
       | some s => if hv : ∃ u, S.ι u = v then some (msg hv.choose s ⟨k, hk⟩) else none
       | none => none)
     else none)
  else none

noncomputable def proto : Protocol S Inp Out where
  Tape := Unit
  tapeLaw := Measure.dirac ()
  send v w k i _ _ := sendF S L msg v w k i
  halt _ k _ _ _ := decide (L ≤ k)
  State := U → Fin L → Bool
  finish _ _ _ h := fun u j => ((h (S.ι u)).getD j none).getD false
  output q := dec q.2.2

lemma proto_send (v w k i R h) : (proto S L msg dec).send v w k i R h = sendF S L msg v w k i := rfl
lemma proto_halt (v k i R h) : (proto S L msg dec).halt v k i R h = decide (L ≤ k) := rfl
lemma proto_finish (v i R h) (u : U) (j : Fin L) : (proto S L msg dec).finish v i R h u j =
    ((h (S.ι u)).getD j none).getD false := rfl
lemma proto_output (q) : (proto S L msg dec).output q = dec q.2.2 := rfl

/-- the symbol `w → v` in round `j` -/
noncomputable def aF (x : U → Inp) (w v : Fin S.N) (j : ℕ) : Option Bool := by
  classical
  exact if S.graph.Adj w v then sendF S L msg w v j (Protocol.localInput x w) else none

lemma run_eq (x : U → Inp) (R : (proto S L msg dec).Tape) (k : ℕ) (v : Fin S.N) :
    ((proto S L msg dec).run x R k v).1 = decide (L + 1 ≤ k) ∧
    ∀ w, ((proto S L msg dec).run x R k v).2 w = (List.range (min k L)).map (aF S L msg x w v) := by
  induction k generalizing v with
  | zero => simp [Protocol.run]
  | succ k ih =>
    have hst : ∀ v', (((proto S L msg dec).run x R k v').1 ||
        (proto S L msg dec).halt v' k (Protocol.localInput x v') R ((proto S L msg dec).run x R k v').2)
        = decide (L ≤ k) := by
      intro v'
      rw [(ih v').1]; simp only [proto_halt]
      by_cases h : L ≤ k
      · simp [h]
      · simp [h]; omega
    refine ⟨?_, fun w => ?_⟩
    · simp only [Protocol.run]; rw [hst]; simp
    · simp only [Protocol.run]
      simp only [hst v, hst w]
      by_cases h : L ≤ k
      · simp only [h, decide_true, if_true]
        rw [(ih v).2 w, min_eq_right h, min_eq_right (by omega)]
      · simp only [h, decide_false, Bool.false_eq_true, if_false]
        rw [(ih v).2 w, min_eq_left (by omega), min_eq_left (by omega), List.range_succ, List.map_append]
        congr 1
        have hw1 : ((proto S L msg dec).run x R k w).1 = false := by
          rw [(ih w).1]; simp; omega
        simp only [List.map_cons, List.map_nil, aF]
        classical
        by_cases ha : S.graph.Adj w v <;> simp [ha, hw1, proto_send, proto_halt, h]


lemma localInput_ι (x : U → Inp) (u : U) : Protocol.localInput (S := S) x (S.ι u) = some (x u) := by
  classical
  have h : ∃ u', S.ι u' = S.ι u := ⟨u, rfl⟩
  have hc : h.choose = u := S.ι_injective h.choose_spec
  unfold Protocol.localInput; simp only [dif_pos h]; rw [hc]

lemma localInput_none (x : U → Inp) (v : Fin S.N) (hv : ¬ ∃ u, S.ι u = v) :
    Protocol.localInput (S := S) x v = none := by
  classical
  unfold Protocol.localInput; simp only [dif_neg hv]

/-- the symbol `w → v` in round `j`, as a function of the reports -/
noncomputable def aM (m : U → Fin L → Bool) (w v : Fin S.N) (j : ℕ) : Option Bool := by
  classical
  exact if S.graph.Adj w v ∧ v = S.root then
    (if hj : j < L then (if hw : ∃ u, S.ι u = w then some (m hw.choose ⟨j, hj⟩) else none) else none)
  else none

lemma aF_eq (x : U → Inp) (w v : Fin S.N) (j : ℕ) :
    aF S L msg x w v j = aM S L (fun u => msg u (x u)) w v j := by
  classical
  unfold aF aM sendF
  by_cases hw : ∃ u, S.ι u = w
  · obtain ⟨u, rfl⟩ := hw
    have h : ∃ u', S.ι u' = S.ι u := ⟨u, rfl⟩
    have hc : h.choose = u := S.ι_injective h.choose_spec
    rw [localInput_ι]
    by_cases ha : S.graph.Adj (S.ι u) v <;> by_cases hv : v = S.root <;> by_cases hj : j < L <;>
      simp [ha, hv, hj, hc]
  · rw [localInput_none S x w hw]
    by_cases ha : S.graph.Adj w v <;> by_cases hv : v = S.root <;> by_cases hj : j < L <;>
      simp [ha, hv, hj, hw]

lemma sym_eq (x : U → Inp) (R : (proto S L msg dec).Tape) (w v : Fin S.N) (k : ℕ) :
    (proto S L msg dec).sym x R w v k = aM S L (fun u => msg u (x u)) w v k := by
  classical
  rw [← aF_eq]
  unfold Protocol.sym
  have hst : (((proto S L msg dec).run x R k w).1 ||
      (proto S L msg dec).halt w k (Protocol.localInput x w) R ((proto S L msg dec).run x R k w).2)
      = decide (L ≤ k) := by
    rw [(run_eq S L msg dec x R k w).1]; simp only [proto_halt]
    by_cases h : L ≤ k
    · simp [h]
    · simp [h]; omega
  simp only [hst, proto_send, aF]
  by_cases h : L ≤ k
  · have : sendF S L msg w v k (Protocol.localInput x w) = none := by
      unfold sendF; simp [show ¬ k < L by omega]
    simp [this]
  · by_cases ha : S.graph.Adj w v <;> simp [ha, h]

/-- the bits on edge `e` in rounds `< k`, as a function of the reports -/
noncomputable def bM (m : U → Fin L → Bool) (e : S.Edge) (k : ℕ) : List Bool :=
  ((List.range k).flatMap fun j => [aM S L m e.1.1 e.1.2 j, aM S L m e.1.2 e.1.1 j]).reduceOption

lemma bitsUpTo_eq (x : U → Inp) (R : (proto S L msg dec).Tape) (e : S.Edge) (k : ℕ) :
    (proto S L msg dec).bitsUpTo x R e k = bM S L (fun u => msg u (x u)) e k := by
  unfold Protocol.bitsUpTo bM; simp only [sym_eq]

lemma aM_ge (m : U → Fin L → Bool) (w v : Fin S.N) (j : ℕ) (hj : L ≤ j) : aM S L m w v j = none := by
  classical
  unfold aM; simp [show ¬ j < L by omega]

lemma bM_succ (m : U → Fin L → Bool) (e : S.Edge) (k : ℕ) :
    bM S L m e (k + 1) = bM S L m e k ++ [aM S L m e.1.1 e.1.2 k, aM S L m e.1.2 e.1.1 k].reduceOption := by
  unfold bM; rw [List.range_succ, List.flatMap_append, List.reduceOption_append]; simp

lemma bM_ge (m : U → Fin L → Bool) (e : S.Edge) (k : ℕ) (hk : L ≤ k) : bM S L m e k = bM S L m e L := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [bM_succ, ih, aM_ge S L m _ _ k hk, aM_ge S L m _ _ k hk]; simp

lemma transcript_eq (x : U → Inp) (R : (proto S L msg dec).Tape) (e : S.Edge) :
    (proto S L msg dec).transcript x R e = Transcript.fin (bM S L (fun u => msg u (x u)) e L) := by
  classical
  have hex : ∃ K, ∀ k, K ≤ k → (proto S L msg dec).bitsUpTo x R e k = (proto S L msg dec).bitsUpTo x R e K :=
    ⟨L, fun k hk => by rw [bitsUpTo_eq, bitsUpTo_eq, bM_ge S L _ e k hk]⟩
  unfold Protocol.transcript
  rw [dif_pos hex]
  congr 1
  have hs := Nat.find_spec hex (max (Nat.find hex) L) (le_max_left _ _)
  rw [← hs, bitsUpTo_eq, bM_ge S L _ e _ (le_max_right _ _)]


lemma terminates (x : U → Inp) (R : (proto S L msg dec).Tape) : (proto S L msg dec).Terminates x R :=
  fun v => ⟨L + 1, by rw [(run_eq S L msg dec x R (L + 1) v).1]; simp⟩

lemma haltHistory_eq (x : U → Inp) (R : (proto S L msg dec).Tape) (v : Fin S.N) :
    (proto S L msg dec).haltHistory x R v = fun w => (List.range L).map (aF S L msg x w v) := by
  classical
  have hex : ∃ k, ((proto S L msg dec).run x R k v).1 = true := terminates S L msg dec x R v
  unfold Protocol.haltHistory
  rw [dif_pos hex]
  have hf : Nat.find hex = L + 1 := by
    apply le_antisymm
    · exact Nat.find_min' hex (by rw [(run_eq S L msg dec x R (L + 1) v).1]; simp)
    · have := Nat.find_spec hex
      rw [(run_eq S L msg dec x R _ v).1] at this
      simpa using this
  funext w
  rw [(run_eq S L msg dec x R _ v).2 w, hf, min_eq_right (by omega)]

lemma aM_root (m : U → Fin L → Bool) (hadj : ∀ u, S.graph.Adj (S.ι u) S.root) (u : U) (j : Fin L) :
    aM S L m (S.ι u) S.root j = some (m u j) := by
  classical
  have h : ∃ u', S.ι u' = S.ι u := ⟨u, rfl⟩
  have hc : h.choose = u := S.ι_injective h.choose_spec
  unfold aM; simp [hadj u, j.isLt, hc]

lemma aM_notroot (m : U → Fin L → Bool) (w v : Fin S.N) (hv : v ≠ S.root) (j : ℕ) :
    aM S L m w v j = none := by
  classical
  unfold aM; simp [hv]

lemma finalState_root (hadj : ∀ u, S.graph.Adj (S.ι u) S.root) (x : U → Inp)
    (R : (proto S L msg dec).Tape) :
    (proto S L msg dec).finalState x R S.root = fun u => msg u (x u) := by
  funext u j
  unfold Protocol.finalState
  rw [proto_finish, haltHistory_eq]
  simp only
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, aF_eq, aM_root S L _ hadj]
  rfl

lemma finalState_notroot (x : U → Inp) (R : (proto S L msg dec).Tape) (v : Fin S.N) (hv : v ≠ S.root) :
    (proto S L msg dec).finalState x R v = fun _ _ => false := by
  funext u j
  unfold Protocol.finalState
  rw [proto_finish, haltHistory_eq]
  simp only
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, aF_eq,
    aM_notroot S L _ _ _ hv]
  rfl

lemma rootOutput_eq (hadj : ∀ u, S.graph.Adj (S.ι u) S.root) (x : U → Inp)
    (R : (proto S L msg dec).Tape) :
    (proto S L msg dec).rootOutput x R = dec fun u => msg u (x u) := by
  unfold Protocol.rootOutput Protocol.finalView
  rw [proto_output]; simp only
  rw [finalState_root S L msg dec hadj]

lemma pair_len (m : U → Fin L → Bool) (e : S.Edge) (j : ℕ) :
    ([aM S L m e.1.1 e.1.2 j, aM S L m e.1.2 e.1.1 j].reduceOption).length ≤ 1 := by
  by_cases h2 : e.1.2 = S.root
  · have h1 : e.1.1 ≠ S.root := fun h => by have := e.2.1; rw [h, h2] at this; exact lt_irrefl _ this
    rw [aM_notroot S L m _ _ h1]
    rcases aM S L m e.1.1 e.1.2 j with _ | b <;> simp
  · rw [aM_notroot S L m _ _ h2]
    rcases aM S L m e.1.2 e.1.1 j with _ | b <;> simp

lemma bM_len (m : U → Fin L → Bool) (e : S.Edge) (k : ℕ) : (bM S L m e k).length ≤ k := by
  induction k with
  | zero => simp [bM]
  | succ k ih => rw [bM_succ, List.length_append]; have := pair_len S L m e k; omega

lemma isSome_aM (m m' : U → Fin L → Bool) (w v : Fin S.N) (j : ℕ) :
    (aM S L m w v j).isSome = (aM S L m' w v j).isSome := by
  classical
  unfold aM
  by_cases ha : S.graph.Adj w v ∧ v = S.root
  · rw [if_pos ha, if_pos ha]
    by_cases hj : j < L
    · rw [dif_pos hj, dif_pos hj]
      by_cases hw : ∃ u, S.ι u = w
      · rw [dif_pos hw, dif_pos hw]; rfl
      · rw [dif_neg hw, dif_neg hw]
    · rw [dif_neg hj, dif_neg hj]
  · rw [if_neg ha, if_neg ha]

lemma pair_len_eq (m m' : U → Fin L → Bool) (e : S.Edge) (j : ℕ) :
    ([aM S L m e.1.1 e.1.2 j, aM S L m e.1.2 e.1.1 j].reduceOption).length =
      ([aM S L m' e.1.1 e.1.2 j, aM S L m' e.1.2 e.1.1 j].reduceOption).length := by
  have h1 := isSome_aM S L m m' e.1.1 e.1.2 j
  have h2 := isSome_aM S L m m' e.1.2 e.1.1 j
  rcases ha : aM S L m e.1.1 e.1.2 j with _ | a <;> rcases hb : aM S L m e.1.2 e.1.1 j with _ | b <;>
    rcases ha' : aM S L m' e.1.1 e.1.2 j with _ | a' <;> rcases hb' : aM S L m' e.1.2 e.1.1 j with _ | b' <;>
    simp_all

lemma bM_len_eq (m m' : U → Fin L → Bool) (e : S.Edge) (k : ℕ) :
    (bM S L m e k).length = (bM S L m' e k).length := by
  induction k with
  | zero => simp [bM]
  | succ k ih => rw [bM_succ, bM_succ, List.length_append, List.length_append, ih, pair_len_eq S L m m' e k]


/-- the link between terminal `u` and the root -/
noncomputable def edgeOf (hroot : ∀ u, S.ι u ≠ S.root) (hadj : ∀ u, S.graph.Adj (S.ι u) S.root)
    (u : U) : S.Edge :=
  if h : S.ι u < S.root then ⟨(S.ι u, S.root), h, hadj u⟩
  else ⟨(S.root, S.ι u), lt_of_le_of_ne (not_lt.mp h) (hroot u).symm, (hadj u).symm⟩

lemma bM_edgeOf (hroot : ∀ u, S.ι u ≠ S.root) (hadj : ∀ u, S.graph.Adj (S.ι u) S.root)
    (m : U → Fin L → Bool) (u : U) (k : ℕ) (hk : k ≤ L) :
    bM S L m (edgeOf S hroot hadj u) k =
      (List.range k).map (fun j => if hj : j < L then m u ⟨j, hj⟩ else false) := by
  induction k with
  | zero => simp [bM]
  | succ k ih =>
    rw [bM_succ, ih (by omega), List.range_succ, List.map_append]
    congr 1
    have hkL : k < L := by omega
    have e1 := aM_root S L m hadj u ⟨k, hkL⟩
    have e2 := aM_notroot S L m S.root (S.ι u) (hroot u) k
    simp only at e1
    by_cases h : S.ι u < S.root
    · have he : edgeOf S hroot hadj u = ⟨(S.ι u, S.root), h, hadj u⟩ := dif_pos h
      rw [he]; simp [e1, e2, hkL]
    · have he : edgeOf S hroot hadj u =
          ⟨(S.root, S.ι u), lt_of_le_of_ne (not_lt.mp h) (hroot u).symm, (hadj u).symm⟩ := dif_neg h
      rw [he]; simp [e1, e2, hkL]

lemma edgeOf_mem (hroot : ∀ u, S.ι u ≠ S.root) (hadj : ∀ u, S.graph.Adj (S.ι u) S.root)
    (W : Set (Fin S.N)) (hr : S.root ∈ W) (u : U) (hu : S.ι u ∉ W) :
    edgeOf S hroot hadj u ∈ S.boundary W := by
  by_cases h : S.ι u < S.root
  · have he : edgeOf S hroot hadj u = ⟨(S.ι u, S.root), h, hadj u⟩ := dif_pos h
    rw [he]; exact Or.inr ⟨hu, hr⟩
  · have he : edgeOf S hroot hadj u =
        ⟨(S.root, S.ι u), lt_of_le_of_ne (not_lt.mp h) (hroot u).symm, (hadj u).symm⟩ := dif_neg h
    rw [he]; exact Or.inl ⟨hr, hu⟩

end StarAux

open SpatialHalfspace.FullLabels StarAux in
theorem solution {p : ℕ} {U : Type} [Fintype U] (S : Substrate p U)
    (hroot : ∀ u, S.ι u ≠ S.root) (hadj : ∀ u, S.graph.Adj (S.ι u) S.root)
    {Inp Out : Type} [MeasurableSpace Inp] (L : ℕ) (msg : U → Inp → (Fin L → Bool))
    (dec : (U → Fin L → Bool) → Out) :
    ∃ Pr : Protocol S Inp Out,
      (∀ x R, Pr.rootOutput x R = dec fun u => msg u (x u)) ∧
      (∀ ν : Measure (U → Inp), Pr.Legal ν) ∧
      ((∀ u, Measurable (msg u)) → Pr.MeasurableTranscripts) ∧
      (∀ ν : Measure (U → Inp), IsProbabilityMeasure ν →
        Pr.BM ν ≤ (L : ℝ≥0∞) * ∑ e, ENNReal.ofReal (S.edgeLength e)) ∧
      (∀ x x' R, (∀ u, msg u (x u) = msg u (x' u)) →
        ∀ w v k, Pr.sym x R w v k = Pr.sym x' R w v k) ∧
      (∀ v w k R hist i i', (∀ u, msg u i = msg u i') →
        Pr.send v w k (some i) R hist = Pr.send v w k (some i') R hist) ∧
      (∀ v k R hist i i', Pr.halt v k i R hist = Pr.halt v k i' R hist) ∧
      (∀ v R hist i i', Pr.finish v i R hist = Pr.finish v i' R hist) ∧
      (∀ R st i i', Pr.output (i, R, st) = Pr.output (i', R, st)) := by
  classical
  refine ⟨proto S L msg dec, fun x R => rootOutput_eq S L msg dec hadj x R, fun ν => ?_, ?_, ?_,
    ?_, ?_, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · -- legality
    refine ⟨Filter.Eventually.of_forall fun xR => terminates S L msg dec xR.1 xR.2, ?_, ?_⟩
    · intro R e x x' s s' _ _ h1 h2 hpre
      rw [transcript_eq] at h1 h2
      have h1' : bM S L (fun u => msg u (x u)) e L = s := Option.some.inj h1
      have h2' : bM S L (fun u => msg u (x' u)) e L = s' := Option.some.inj h2
      apply hpre.eq_of_length
      rw [← h1', ← h2', bM_len_eq]
    · intro W R x x' _ _ hin htr v hv
      unfold Protocol.finalView
      have hloc : Protocol.localInput (S := S) x v = Protocol.localInput (S := S) x' v := by
        by_cases h : ∃ u, S.ι u = v
        · obtain ⟨u, rfl⟩ := h
          rw [localInput_ι, localInput_ι, hin u hv]
        · rw [localInput_none S x v h, localInput_none S x' v h]
      have hst : (proto S L msg dec).finalState x R v = (proto S L msg dec).finalState x' R v := by
        by_cases hvr : v = S.root
        · subst hvr
          rw [finalState_root S L msg dec hadj, finalState_root S L msg dec hadj]
          funext u
          by_cases hu : S.ι u ∈ W
          · rw [hin u hu]
          · have ht := htr _ (edgeOf_mem S hroot hadj W hv u hu)
            rw [transcript_eq, transcript_eq] at ht
            have hb := Option.some.inj ht
            rw [bM_edgeOf S L hroot hadj _ u L le_rfl, bM_edgeOf S L hroot hadj _ u L le_rfl] at hb
            funext j
            have := congrArg (fun l => l.getD j false) hb
            rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp)] at this
            simpa using this
        · rw [finalState_notroot S L msg dec x R v hvr, finalState_notroot S L msg dec x' R v hvr]
      rw [hloc, hst]
  · -- measurable transcripts
    intro hmsg e
    have hM : Measurable fun xR : (U → Inp) × (proto S L msg dec).Tape => fun u => msg u (xR.1 u) :=
      measurable_pi_lambda _ fun u => (hmsg u).comp ((measurable_pi_apply u).comp measurable_fst)
    have : (fun xR : (U → Inp) × (proto S L msg dec).Tape => (proto S L msg dec).transcript xR.1 xR.2 e) =
        (fun m => Transcript.fin (bM S L m e L)) ∘ (fun xR => fun u => msg u (xR.1 u)) := by
      funext xR; simp only [Function.comp, transcript_eq]
    rw [this]
    exact (measurable_of_countable _).comp hM
  · -- bit-meter cost
    intro ν hν
    haveI := hν
    have hexp : ∀ e, (proto S L msg dec).expLen ν e ≤ L := by
      intro e
      unfold Protocol.expLen
      calc ∫⁻ xR, ((proto S L msg dec).transcript xR.1 xR.2 e).len ∂(ν.prod (proto S L msg dec).tapeLaw)
          ≤ ∫⁻ _, (L : ℝ≥0∞) ∂(ν.prod (proto S L msg dec).tapeLaw) := by
            apply lintegral_mono
            intro xR
            show (((proto S L msg dec).transcript xR.1 xR.2 e).len : ℝ≥0∞) ≤ L
            rw [transcript_eq]
            simp only [Transcript.fin, Transcript.len]
            exact_mod_cast bM_len S L _ e L
        _ = L := by simp
    unfold Protocol.BM
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [mul_comm]
    gcongr
    exact hexp e
  · -- symbols
    intro x x' R h w v k
    rw [sym_eq, sym_eq]
    have : (fun u => msg u (x u)) = (fun u => msg u (x' u)) := funext h
    rw [this]
  · -- send
    intro v w k R hist i i' h
    rw [proto_send, proto_send]
    unfold sendF
    by_cases hk : k < L
    · by_cases hw : w = S.root
      · by_cases hv : ∃ u, S.ι u = v
        · simp [hk, hw, hv, h]
        · simp [hk, hw, hv]
      · simp [hk, hw]
    · simp [hk]
