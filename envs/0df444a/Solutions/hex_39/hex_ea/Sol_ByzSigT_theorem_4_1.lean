-- Prove2me | solution 1 for ByzSigT.theorem_4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:24:52.311483+00:00
-- url     : https://prove2.me/submissions/a262782f-6452-4ee1-882b-99be16154578
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_04.hex_2b.Def_ByzSigT_kSigT
import Theorems.hex_c8.hex_ab.Thm_ByzSigT_claim_4_15
import Theorems.hex_b3.hex_d7.Thm_ByzSigT_claim_4_25
import Theorems.hex_44.hex_5c.Thm_ByzSigT_claim_4_26
import Definitions.hex_e6.hex_e6.Def_ByzSigT_Secure

section
namespace ByzSigT.Dev.WF

open ByzSigT
open Classical

variable {n k : ℕ}

abbrev Der (p : Fin n) (K : Set (Term n k)) (t : Term n k) : Prop := Derivable {p} ∅ K t

theorem der_mono {S T : Finset (Fin n)} {K K' : Set (Term n k)} (h : K ⊆ K') {t : Term n k}
    (ht : Derivable S T K t) : Derivable S T K' t := by
  induction ht with
  | mem hm => exact Derivable.mem (h hm)
  | nat c => exact Derivable.nat c
  | list _ ih => exact Derivable.list ih
  | sub _ hs ih => exact Derivable.sub ih hs
  | sig hq _ ih => exact Derivable.sig hq ih
  | tok i hq _ ih => exact Derivable.tok i hq ih

theorem der_bval (p : Fin n) (K : Set (Term n k)) (a : Bool) : Der p K (bval a : Term n k) := by
  unfold bval; exact Derivable.nat _

theorem der_of_holds {p : Fin n} {K : Set (Term n k)} {st : KState n k}
    (hlog : ∀ t ∈ st.log, Der p K t) {m : Term n k} (h : Holds st m) : Der p K m := by
  obtain ⟨t, ht, hs⟩ := h
  exact Derivable.sub (hlog t ht) hs

theorem sub_list {s : Term n k} {ts : List (Term n k)} (h : s ∈ ts) : Term.Subterm s (.list ts) :=
  Relation.ReflTransGen.single (Term.Child.list h)

theorem sub_sig (q : Fin n) {s t : Term n k} (h : Term.Subterm s t) : Term.Subterm s (.sig q t) :=
  Relation.ReflTransGen.tail h (Term.Child.sig q t)



section Msgs
variable {p : Fin n} {K : Set (Term n k)}

theorem der_nat (c : ℕ) : Der p K (Term.nat c : Term n k) := Derivable.nat c

theorem der_signed {m : Msg n k} (h : Der p K m.body) : Der p K (m.signed p) :=
  Derivable.sig (by simp) h

theorem der_suggest (ℓ v : ℕ) {L J : Term n k} (hL : Der p K L) (hJ : Der p K J) :
    Der p K ((Msg.suggest ℓ L v J).signed p) := by
  apply der_signed; apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> first | exact der_nat _ | assumption

theorem der_propose (ℓ v : ℕ) (a : Bool) {L J : Term n k} (hL : Der p K L) (hJ : Der p K J) :
    Der p K ((Msg.propose ℓ a L v J).signed p) := by
  apply der_signed; apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact der_nat _ | exact der_bval _ _ _ | assumption

theorem der_vote1 (ℓ v : ℕ) (a : Bool) {P J : Term n k} (hP : Der p K P) (hJ : Der p K J) :
    Der p K ((Msg.vote1 ℓ a v P J).signed p) := by
  apply der_signed; apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact der_nat _ | exact der_bval _ _ _ | assumption

theorem der_vote2 (ℓ v : ℕ) (a : Bool) {σ J : Term n k} (hσ : Der p K σ) (hJ : Der p K J) :
    Der p K ((Msg.vote2 ℓ σ a v J).signed p) := by
  apply der_signed; apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact der_nat _ | exact der_bval _ _ _ | assumption

theorem der_vote3 (ℓ v : ℕ) (a : Bool) {σ J : Term n k} (hσ : Der p K σ) (hJ : Der p K J) :
    Der p K ((Msg.vote3 ℓ σ a v J).signed p) := by
  apply der_signed; apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact der_nat _ | exact der_bval _ _ _ | assumption

theorem der_decided (a : Bool) : Der p K ((Msg.decided a : Msg n k).signed p) := by
  apply der_signed; apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> first | exact der_nat _ | exact der_bval _ _ _

theorem der_viewchange (ℓ v : ℕ) {J : Term n k} (hJ : Der p K J) :
    Der p K ((Msg.viewchange ℓ v J).signed p) := by
  apply der_signed; apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact der_nat _ | assumption

theorem der_equiv (ℓ : ℕ) {s σa σb J : Term n k} (hs : Der p K s) (ha : Der p K σa)
    (hb : Der p K σb) (hJ : Der p K J) : Der p K ((Msg.equiv ℓ s σa σb J).signed p) := by
  apply der_signed; apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact der_nat _ | assumption

theorem der_allgood (ℓ : ℕ) (a : Bool) {s σ J : Term n k} (hs : Der p K s) (hσ : Der p K σ)
    (hJ : Der p K J) : Der p K ((Msg.allgood ℓ a s σ J).signed p) := by
  apply der_signed; apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact der_nat _ | exact der_bval _ _ _ | assumption

theorem der_valueBody (a : Bool) {σ J : Term n k} (hσ : Der p K σ) (hJ : Der p K J) :
    Der p K (valueBody a σ J) := by
  apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact der_nat _ | exact der_bval _ _ _ | assumption

theorem der_equivBody {σa σb J : Term n k} (ha : Der p K σa) (hb : Der p K σb) (hJ : Der p K J) :
    Der p K (equivBody σa σb J) := by
  apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> first | exact der_nat _ | assumption

theorem der_lockTerm (a : Bool) (c : ℕ) {ev : Term n k} (h : Der p K ev) :
    Der p K (lockTerm a c ev) := by
  apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> first | exact der_nat _ | exact der_bval _ _ _ | assumption

theorem der_justTerm (j : ℕ) (a : Bool) (ty : JType) {own bl extra : Term n k} {ms : List (Term n k)}
    (ho : Der p K own) (hb : Der p K bl) (hms : ∀ m ∈ ms, Der p K m) (he : Der p K extra) :
    Der p K (justTerm j a ty own bl ms extra) := by
  apply Derivable.list
  intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact der_nat _ | exact der_bval _ _ _ | assumption | exact Derivable.list hms

end Msgs



section Inv
variable (p : Fin n) (K : Set (Term n k))

def PendOK : Pending n k → Prop
  | .valueSigT => True
  | .equiv σa σb => Der p K σa ∧ Der p K σb
  | .allgood _ σ => Der p K σ

structure Inv (st : KState n k) : Prop where
  log : ∀ t ∈ st.log, Der p K t
  J : Der p K st.J
  lockEv : Der p K st.lockEv
  ownTok : ∀ t, st.ownTok = some t → Der p K t
  ownAgEq : ∀ t, st.ownAgEq = some t → Der p K t
  aw : ∀ pd, st.awaiting = some pd → PendOK p K pd

def Good (D : ℝ) (r : KState n k × List (Action n k)) : Prop :=
  Inv p K r.1 ∧ (∀ a ∈ r.2, ∀ t ∈ a.terms, Der p K t) ∧
    ∀ a ∈ r.2, ∀ id d, a = Action.setTimer id d → D ≤ d

def RuleOK (D : ℝ) (r : KState n k → KState n k × List (Action n k)) : Prop :=
  ∀ st, Inv p K st → Good p K D (r st)

variable {p K} {D : ℝ}

theorem Inv.mono {K' : Set (Term n k)} (h : K ⊆ K') {st : KState n k} (hi : Inv p K st) :
    Inv p K' st where
  log t ht := der_mono h (hi.log t ht)
  J := der_mono h hi.J
  lockEv := der_mono h hi.lockEv
  ownTok t ht := der_mono h (hi.ownTok t ht)
  ownAgEq t ht := der_mono h (hi.ownAgEq t ht)
  aw pd hpd := by
    cases pd with
    | valueSigT => trivial
    | equiv σa σb => exact ⟨der_mono h (hi.aw _ hpd).1, der_mono h (hi.aw _ hpd).2⟩
    | allgood a σ => exact der_mono h (hi.aw _ hpd)

theorem good_noop {st : KState n k} (h : Inv p K st) : Good p K D (st, []) :=
  ⟨h, by simp, by simp⟩

theorem inv_log {st : KState n k} (h : Inv p K st) {t : Term n k} (ht : Der p K t) :
    Inv p K { st with log := st.log ++ [t] } where
  log s hs := by
    simp only [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact h.log s hs
    · exact ht
  J := h.J
  lockEv := h.lockEv
  ownTok := h.ownTok
  ownAgEq := h.ownAgEq
  aw := h.aw

theorem good_mcast {st : KState n k} (h : Inv p K st) {t : Term n k} (ht : Der p K t) :
    Good p K D (mcast st t) := by
  refine ⟨inv_log h ht, ?_, ?_⟩
  · intro a ha t' ht'
    simp only [mcast, List.mem_map] at ha
    obtain ⟨q, _, rfl⟩ := ha
    simp [Action.terms] at ht'
    subst ht'; exact ht
  · intro a ha id d had
    simp only [mcast, List.mem_map] at ha
    obtain ⟨q, _, rfl⟩ := ha
    simp at had

theorem good_seqR {r₁ r₂ : KState n k → KState n k × List (Action n k)}
    (h1 : RuleOK p K D r₁) (h2 : RuleOK p K D r₂) : RuleOK p K D (seqR r₁ r₂) := by
  intro st hst
  obtain ⟨i1, a1, b1⟩ := h1 st hst
  obtain ⟨i2, a2, b2⟩ := h2 _ i1
  refine ⟨i2, ?_, ?_⟩
  · intro a ha t ht
    simp only [seqR, List.mem_append] at ha
    rcases ha with ha | ha
    · exact a1 a ha t ht
    · exact a2 a ha t ht
  · intro a ha id d had
    simp only [seqR, List.mem_append] at ha
    rcases ha with ha | ha
    · exact b1 a ha id d had
    · exact b2 a ha id d had

end Inv



section Prims
variable {p : Fin n} {K : Set (Term n k)} {D : ℝ}

theorem der_lockOf {st : KState n k} (h : Inv p K st) : Der p K (lockOf st) :=
  der_lockTerm _ _ h.lockEv

theorem good_enterView (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) {st : KState n k} (h : Inv p K st)
    (v : ℕ) : Good p K D (enterView Δ p st v) := by
  have hs : Der p K ((Msg.suggest st.layer (lockOf st) v st.J).signed p) :=
    der_suggest _ _ (der_lockOf h) h.J
  refine ⟨?_, ?_, ?_⟩
  · have := inv_log h hs
    exact { log := this.log, J := this.J, lockEv := this.lockEv, ownTok := this.ownTok,
            ownAgEq := this.ownAgEq, aw := this.aw }
  · intro a ha t ht
    simp only [enterView, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha
    · rcases ha with rfl | rfl
      · simp [Action.terms] at ht
      · simp [Action.terms] at ht; subst ht; exact hs
    · split_ifs at ha <;> simp at ha
      subst ha; simp [Action.terms] at ht
  · intro a ha id d had
    simp only [enterView, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha
    · rcases ha with rfl | rfl
      · simp at had; obtain ⟨-, rfl⟩ := had; linarith
      · simp at had
    · split_ifs at ha <;> simp at ha
      subst ha; simp at had; obtain ⟨-, rfl⟩ := had; linarith

theorem good_enterLayer (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) {st : KState n k} (h : Inv p K st) (ℓ : ℕ) (a : Bool)
    {J : Term n k} (hJ : Der p K J) : Good p K D (enterLayer Δ p st ℓ a J) := by
  unfold enterLayer
  apply good_enterView Δ hΔ hD
  exact { log := h.log, J := hJ, lockEv := hJ, ownTok := by simp, ownAgEq := by simp,
          aw := by simp }

theorem good_request {st : KState n k} (h : Inv p K st) {c : Term n k} (hc : Der p K c)
    (s : SigTUse) {pd : Pending n k} (hpd : PendOK p K pd) :
    Good p K D (request st c s pd) := by
  unfold request
  split
  · refine ⟨?_, ?_, ?_⟩
    · exact { log := h.log, J := h.J, lockEv := h.lockEv, ownTok := h.ownTok,
              ownAgEq := h.ownAgEq, aw := by intro pd' h'; simp at h'; subst h'; exact hpd }
    · intro a ha t ht; simp at ha; subst ha; simp [Action.terms] at ht; subst ht; exact hc
    · intro a ha id d had; simp at ha; subst ha; simp at had
  · exact good_noop h

theorem good_sendAgEq {st : KState n k} (h : Inv p K st) {m : Term n k} (hm : Der p K m) :
    Good p K D (sendAgEq st m) := by
  unfold sendAgEq
  have := good_mcast (D := D) (st := { st with agEqSent := true, ownAgEq := some m }) (t := m)
    { log := h.log, J := h.J, lockEv := h.lockEv, ownTok := h.ownTok,
      ownAgEq := by intro t ht; simp at ht; subst ht; exact hm, aw := h.aw } hm
  exact this

end Prims



section Rules
variable {p : Fin n} {K : Set (Term n k)} {D : ℝ}

theorem pick_some {α : Type} {P : α → Prop} {x : α} (h : pick P = some x) : P x := by
  unfold pick at h
  split_ifs at h with hh
  cases h
  exact Classical.choose_spec hh

theorem Inv.cong {st st' : KState n k} (h : Inv p K st) (hl : st'.log = st.log)
    (hJ : st'.J = st.J) (hle : st'.lockEv = st.lockEv) (ht : st'.ownTok = st.ownTok)
    (ha : st'.ownAgEq = st.ownAgEq) (hw : st'.awaiting = st.awaiting) : Inv p K st' where
  log := hl ▸ h.log
  J := hJ ▸ h.J
  lockEv := hle ▸ h.lockEv
  ownTok := ht ▸ h.ownTok
  ownAgEq := ha ▸ h.ownAgEq
  aw := hw ▸ h.aw

theorem der_sub_holds {st : KState n k} (h : Inv p K st) {m s : Term n k} (hh : Holds st m)
    (hs : Term.Subterm s m) : Der p K s :=
  Derivable.sub (der_of_holds h.log hh) hs

theorem rule5_ok (f : ℕ) : RuleOK p K D (rule5 (n := n) (k := k) f) := by
  intro st h
  unfold rule5
  by_cases hc : st.terminated = false ∧ ∃ a, f + 1 ≤ (decidedSigners st a).card
  · rw [if_pos hc]
    exact ⟨h.cong rfl rfl rfl rfl rfl rfl, by intro a ha t ht; simp at ha; subst ha; simp [Action.terms] at ht,
      by intro a ha id d had; simp at ha; subst ha; simp at had⟩
  · rw [if_neg hc]; exact good_noop h

theorem rule7_ok (f : ℕ) : RuleOK p K D (rule7 (n := n) (k := k) f p) := by
  intro st h
  unfold rule7
  by_cases hc : Active st ∧ ∃ v, waitTimerId st.layer v ∈ st.fired ∧ v ∉ st.proposed
  · rw [dif_pos hc]
    have h1 : Inv p K { st with proposed := insert (Nat.find hc.2) st.proposed } :=
      h.cong rfl rfl rfl rfl rfl rfl
    dsimp only
    split_ifs with hcard
    · rcases hp : pick (fun x : Fin n × Term n k × Term n k =>
          HeldSuggest f st (Nat.find hc.2) x.1 x.2.1 x.2.2 ∧
          ∀ q L J, HeldSuggest f st (Nat.find hc.2) q L J → lockCodeOf L ≤ lockCodeOf x.2.1) with _ | x
      · simp only [hp]; exact good_noop h1
      · simp only [hp]
        have hx := (pick_some hp).1
        obtain ⟨hh, -⟩ := hx
        have hL : Der p K x.2.1 := by
          refine der_sub_holds h hh ?_
          apply sub_sig
          apply sub_list
          simp [Msg.body]
        exact good_mcast h1 (der_propose _ _ _ hL h.J)
    · exact good_noop h1
  · rw [dif_neg hc]; exact good_noop h

theorem rule10_ok (f : ℕ) : RuleOK p K D (rule10 (n := n) (k := k) f p) := by
  intro st h
  unfold rule10
  by_cases hc : Active st ∧ st.view ∉ st.vote1Done
  · rw [if_pos hc]
    have h1 : Inv p K { st with vote1Done := insert st.view st.vote1Done } :=
      h.cong rfl rfl rfl rfl rfl rfl
    split
    · rename_i P hf
      have hPmem : P ∈ st.log := List.mem_of_find?_eq_some hf
      have hP : Der p K P := h.log P hPmem
      split
      · split_ifs with hl
        · exact good_mcast h1 (der_vote1 _ _ _ hP h.J)
        · exact good_noop h1
      · exact good_noop h1
    · exact good_noop h
  · rw [if_neg hc]; exact good_noop h

theorem der_assembled {st : KState n k} (h : Inv p K st) {σ : Term n k} (hσ : Assembled st σ) :
    Der p K σ := by
  obtain ⟨ms, rfl, hm⟩ := hσ
  exact Derivable.list (fun m hm' => der_of_holds h.log (hm m hm'))

theorem der_hasCert {st : KState n k} (h : Inv p K st) {f ℓ : ℕ} {κ : CertKind} {a : Bool}
    {σ : Term n k} (hc : HasCert f st κ ℓ a σ) : Der p K σ := der_assembled h hc.2

theorem good_then {r : KState n k × List (Action n k)} {g : KState n k → KState n k × List (Action n k)}
    (hr : Good p K D r) (hg : RuleOK p K D g) : Good p K D ((g r.1).1, r.2 ++ (g r.1).2) := by
  obtain ⟨i, a, b⟩ := hr
  obtain ⟨i2, a2, b2⟩ := hg _ i
  refine ⟨i2, ?_, ?_⟩
  · intro x hx t ht
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact a x hx t ht
    · exact a2 x hx t ht
  · intro x hx id d hxd
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact b x hx id d hxd
    · exact b2 x hx id d hxd

theorem good_enter_after (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) {r : KState n k × List (Action n k)} (hr : Good p K D r) (v : ℕ) :
    Good p K D ((enterView Δ p r.1 v).1, r.2 ++ (enterView Δ p r.1 v).2) :=
  good_then (g := fun st => enterView Δ p st v) hr (fun _ h' => good_enterView Δ hΔ hD h' v)

theorem rule14_ok (f : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) : RuleOK p K D (rule14 (n := n) (k := k) f Δ p) := by
  intro st h
  unfold rule14
  split
  · rename_i x hx
    have hxs := pick_some hx
    have hcert : Der p K x.2 := der_hasCert h hxs.2
    dsimp only
    apply good_enter_after Δ hΔ hD
    have hl : Inv p K { st with lockVal := x.1, lockEv := x.2, lockCode := st.view + 1 } :=
      { log := h.log, J := h.J, lockEv := hcert, ownTok := h.ownTok, ownAgEq := h.ownAgEq, aw := h.aw }
    split_ifs
    all_goals first
      | exact good_noop h
      | (refine good_mcast ?_ (der_vote2 _ _ _ hcert h.J); exact h.cong rfl rfl rfl rfl rfl rfl)
      | (refine good_mcast ?_ (der_vote2 _ _ _ hcert h.J); exact hl.cong rfl rfl rfl rfl rfl rfl)
      | (refine ⟨?_, by simp, by simp⟩; exact hl.cong rfl rfl rfl rfl rfl rfl)
  · exact good_noop h

theorem der_ownTok {st : KState n k} (h : Inv p K st) : Der p K (st.ownTok.getD (Term.nat 0)) := by
  cases hh : st.ownTok with
  | none => exact der_nat _
  | some t => exact h.ownTok t hh

theorem der_ownAgEq {st : KState n k} (h : Inv p K st) : Der p K (st.ownAgEq.getD (Term.nat 0)) := by
  cases hh : st.ownAgEq with
  | none => exact der_nat _
  | some t => exact h.ownAgEq t hh

theorem rule20_ok (f : ℕ) : RuleOK p K D (rule20 (n := n) (k := k) f p) := by
  intro st h
  unfold rule20
  split
  · rename_i x hx
    have hxs := pick_some hx
    have hcert : Der p K x.2.2 := der_hasCert h hxs.2.2.1
    refine good_mcast ?_ (der_vote3 _ _ _ hcert h.J)
    exact h.cong rfl rfl rfl rfl rfl rfl
  · exact good_noop h

theorem rule25_ok (f : ℕ) : RuleOK p K D (rule25 (n := n) (k := k) f p) := by
  intro st h
  unfold rule25
  split
  · refine good_mcast ?_ (der_decided _)
    exact h.cong rfl rfl rfl rfl rfl rfl
  · exact good_noop h

theorem rule27_ok (f : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) : RuleOK p K D (rule27 (n := n) (k := k) f Δ p) := by
  intro st h
  unfold rule27
  split_ifs
  · exact good_enterView Δ hΔ hD h _
  · exact good_noop h

theorem rule29_ok : RuleOK p K D (rule29 (n := n) (k := k) p) := by
  intro st h
  unfold rule29
  by_cases hc : Active st ∧ ∃ v, viewTimerId st.layer v ∈ st.fired ∧ v ∉ st.vcSent
  · rw [dif_pos hc]
    refine good_mcast ?_ (der_viewchange _ _ h.J)
    exact h.cong rfl rfl rfl rfl rfl rfl
  · rw [dif_neg hc]; exact good_noop h

theorem rule31_ok (f : ℕ) : RuleOK p K D (rule31 (n := n) (k := k) f p) := by
  intro st h
  unfold rule31
  split
  · rename_i x hx
    have hxs := pick_some hx
    have hcert : Der p K x.2.2 := der_hasCert h hxs.2.2.1
    exact good_request h (der_valueBody _ hcert h.J) _ trivial
  · exact good_noop h

theorem der_conflict {st : KState n k} (h : Inv p K st) {f ℓ : ℕ} {σa σb : Term n k}
    (hc : HasConflict f st ℓ σa σb) : Der p K σa ∧ Der p K σb :=
  ⟨der_assembled h hc.2.1, der_assembled h hc.2.2⟩

theorem rule36_ok (f : ℕ) : RuleOK p K D (rule36 (n := n) (k := k) f p) := by
  intro st h
  unfold rule36
  split
  · rename_i x hx
    have hxs := pick_some hx
    obtain ⟨ha, hb⟩ := der_conflict h hxs.2.2.2
    split
    · exact good_request h (der_equivBody ha hb h.J) _ ⟨ha, hb⟩
    · exact good_sendAgEq h (der_equiv _ (der_ownTok h) ha hb h.J)
  · exact good_noop h

theorem rule41_ok (f : ℕ) : RuleOK p K D (rule41 (n := n) (k := k) f p) := by
  intro st h
  unfold rule41
  split
  · rename_i x hx
    have hxs := pick_some hx
    have hcert : Der p K x.2 := der_hasCert h hxs.2.2.2.1
    split
    · exact good_request h (der_valueBody _ hcert h.J) _ hcert
    · exact good_sendAgEq h (der_allgood _ _ (der_ownTok h) hcert h.J)
  · exact good_noop h

theorem outputOf_extra (f : ℕ) {st : KState n k} (h : Inv p K st) (ms : List (Term n k)) :
    Der p K (outputOf f p st ms).2.2.1 := by
  have hown := der_ownAgEq h
  have hl1 : ∀ {t : Term n k}, Der p K t → Der p K (Term.list [t]) := fun ht =>
    Derivable.list (by intro s hs; simp at hs; subst hs; exact ht)
  have hl2 : ∀ {t u : Term n k}, Der p K t → Der p K u → Der p K (Term.list [t, u]) := fun ht hu =>
    Derivable.list (by intro s hs; simp at hs; rcases hs with rfl | rfl; exact ht; exact hu)
  unfold outputOf
  dsimp only
  by_cases c1 : ¬ ∃ q s, Holds st s ∧ ValidMsg f s ∧ IsEquivOf q st.layer s
  · rw [if_pos c1]; exact Derivable.list (by simp)
  rw [if_neg c1]
  by_cases c2 : ∃ q a s, Holds st s ∧ ValidMsg f s ∧ IsAllgoodOf q st.layer a s
  · rw [if_pos c2]
    by_cases c3 : ∃ a, IsAllgoodOf p st.layer a (st.ownAgEq.getD (Term.nat 0))
    · rw [if_pos c3]
      split
      · rename_i eq heq
        exact hl2 hown (der_of_holds h.log (pick_some heq).1)
      · exact hl1 hown
    · rw [if_neg c3]
      split
      · rename_i ag heq
        exact hl2 (der_of_holds h.log (pick_some heq).1) hown
      · exact hl1 hown
  · rw [if_neg c2]
    split
    · rename_i x heq
      exact hl2 (der_nat _) (der_hasCert h (pick_some heq).2.2)
    · by_cases c4 : {c : Bool | ∃ q s, Holds st s ∧ ValidMsg f s ∧ IsValueSigTOf q st.layer c s} = ∅
      · rw [if_pos c4]; exact hl1 (der_nat _)
      · rw [if_neg c4]
        by_cases c5 : {c : Bool | ∃ q s, Holds st s ∧ ValidMsg f s ∧ IsValueSigTOf q st.layer c s} = {true} ∨
            {c : Bool | ∃ q s, Holds st s ∧ ValidMsg f s ∧ IsValueSigTOf q st.layer c s} = {false}
        · rw [if_pos c5]
          split
          · rename_i vs heq
            exact hl2 (der_nat _) (der_of_holds h.log (pick_some heq).1)
          · exact hl1 (der_nat _)
        · rw [if_neg c5]
          split
          · rename_i x₀ x₁ h0 h1
            have p0 := pick_some h0
            have p1 := pick_some h1
            refine Derivable.list ?_
            intro t ht; simp at ht
            rcases ht with rfl | rfl | rfl | rfl | rfl
            · exact der_nat _
            · exact der_of_holds h.log p0.1
            · exact Derivable.sub (der_of_holds h.log p0.1) p0.2.2.2.1
            · exact der_of_holds h.log p1.1
            · exact Derivable.sub (der_of_holds h.log p1.1) p1.2.2.2.1
          · exact hl1 (der_nat _)

theorem good_layer_after (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) {r : KState n k × List (Action n k)} (hr : Good p K D r) (ℓ : ℕ)
    (a : Bool) {J : Term n k} (hJ : Der p K J) :
    Good p K D ((enterLayer Δ p r.1 ℓ a J).1, r.2 ++ (enterLayer Δ p r.1 ℓ a J).2) :=
  good_then (g := fun st => enterLayer Δ p st ℓ a J) hr (fun _ h' => good_enterLayer Δ hΔ hD h' ℓ a hJ)

theorem der_blameTerm {st : KState n k} (h : Inv p K st) : Der p K (blameTerm st) := by
  unfold blameTerm
  refine Derivable.list ?_
  intro t ht
  simp only [List.mem_cons] at ht
  rcases ht with rfl | ht
  · exact h.J
  · exact h.log t ht

theorem rule46_ok (f : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) : RuleOK p K D (rule46 (n := n) (k := k) f Δ p) := by
  intro st h
  unfold rule46
  split
  · rename_i ms hms
    have hs := pick_some hms
    have hmsD : ∀ m ∈ ms, Der p K m := by
      intro m hm
      obtain ⟨q, _, _, hh⟩ := hs.2.2.2.2.2 m hm
      exact der_of_holds h.log hh.1
    dsimp only
    refine good_layer_after Δ hΔ hD ?_ _ _ ?_
    · split_ifs
      · refine good_mcast ?_ (der_decided _)
        exact h.cong rfl rfl rfl rfl rfl rfl
      · exact ⟨h.cong rfl rfl rfl rfl rfl rfl, by simp, by simp⟩
    · exact der_justTerm _ _ _ (der_ownAgEq h) (der_blameTerm h) hmsD (outputOf_extra f h ms)
  · exact good_noop h

theorem pass_ok (f : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) :
    RuleOK p K D (pass (n := n) (k := k) f Δ p) := by
  unfold pass
  refine good_seqR (rule5_ok f) (good_seqR (rule7_ok f) (good_seqR (rule10_ok f)
    (good_seqR (rule14_ok f Δ hΔ hD) (good_seqR (rule20_ok f) (good_seqR (rule25_ok f)
    (good_seqR (rule27_ok f Δ hΔ hD) (good_seqR rule29_ok (good_seqR (rule31_ok f)
    (good_seqR (rule36_ok f) (good_seqR (rule41_ok f) (rule46_ok f Δ hΔ hD)))))))))))

theorem passIter_ok (f : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) (m : ℕ) :
    RuleOK p K D (passIter (n := n) (k := k) f Δ p m) := by
  induction m with
  | zero => intro st h; exact good_noop h
  | succ m ih =>
    intro st h
    exact good_then (g := passIter f Δ p m) (pass_ok f Δ hΔ hD st h) ih

theorem runRules_ok (f : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) :
    RuleOK p K D (runRules (n := n) (k := k) f Δ p) := by
  intro st h
  unfold runRules
  split_ifs
  · exact passIter_ok f Δ hΔ hD _ st h
  · exact good_noop h

def EvOK (K : Set (Term n k)) : LocalEvent n k → Prop
  | .recv _ t => t ∈ K
  | .sigtReply _ t => t ∈ K
  | _ => True

theorem complete_ok {st : KState n k} (h : Inv p K st) (pd : Pending n k) (hpd : PendOK p K pd)
    {t : Term n k} (ht : Der p K t) : Good p K D (complete p st pd t) := by
  have h1 : Inv p K { st with ownTok := some t, awaiting := none } :=
    { log := h.log, J := h.J, lockEv := h.lockEv, ownTok := by intro s hs; simp at hs; subst hs; exact ht,
      ownAgEq := h.ownAgEq, aw := by simp }
  unfold complete
  cases pd with
  | valueSigT => exact good_mcast h1 ht
  | equiv σa σb =>
    exact good_sendAgEq h1 (der_equiv _ ht hpd.1 hpd.2 h.J)
  | allgood a σ =>
    exact good_sendAgEq h1 (der_allgood _ _ ht hpd h.J)

theorem kStep_ok (f : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (hD : D ≤ 2 * Δ) {st : KState n k}
    (h : Inv p K st) {e : LocalEvent n k} (he : EvOK K e) :
    Good p K D (kStep f Δ p st e) := by
  unfold kStep
  by_cases hterm : st.terminated = true
  · rw [if_pos hterm]; exact good_noop h
  rw [if_neg hterm]
  dsimp only
  refine good_then (g := runRules f Δ p) ?_ (fun st' h' => runRules_ok f Δ hΔ hD st' h')
  · cases e with
    | start =>
      dsimp only
      split_ifs
      · exact good_enterLayer Δ hΔ hD h 1 st.u (Derivable.list (by simp))
      · exact good_noop h
    | recv src t =>
      dsimp only
      have ht : Der p K t := Derivable.mem he
      have hl := inv_log h ht
      split_ifs
      · exact ⟨hl.cong rfl rfl rfl rfl rfl rfl, by simp, by simp⟩
      · refine ⟨hl.cong rfl rfl rfl rfl rfl rfl, ?_, ?_⟩
        · intro a ha t' ht'
          simp only [List.mem_map] at ha
          obtain ⟨q, _, rfl⟩ := ha
          simp [Action.terms] at ht'; subst ht'; exact ht
        · intro a ha id d had
          simp only [List.mem_map] at ha
          obtain ⟨q, _, rfl⟩ := ha
          simp at had
    | timer id =>
      exact ⟨h.cong rfl rfl rfl rfl rfl rfl, by simp, by simp⟩
    | sigtReply i t =>
      dsimp only
      have ht : Der p K t := Derivable.mem he
      split
      · rename_i pd i' hpd hi'
        split_ifs
        · exact complete_ok h pd (h.aw pd hpd) ht
        · exact good_noop h
      · exact good_noop h

end Rules

section Final

theorem knowledge_mono (h : List (LocalEvent n k)) (e : LocalEvent n k) :
    Protocol.knowledge h ⊆ Protocol.knowledge (h ++ [e]) := by
  intro t ht
  unfold Protocol.knowledge at *
  rcases ht with ⟨src, hs⟩ | ⟨i, hi⟩
  · left; exact ⟨src, by simp [hs]⟩
  · right; exact ⟨i, by simp [hi]⟩

theorem evOK_knowledge (h : List (LocalEvent n k)) (e : LocalEvent n k) :
    EvOK (Protocol.knowledge (h ++ [e])) e := by
  cases e with
  | start => trivial
  | timer id => trivial
  | recv src t => left; exact ⟨src, by simp⟩
  | sigtReply i t => right; exact ⟨i, by simp⟩

theorem run_inv (f : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (p : Fin n) (u : Bool) (h : List (LocalEvent n k)) :
    Inv p (Protocol.knowledge h) ((kSigT n f k Δ).run p u h) := by
  induction h using List.reverseRecOn with
  | nil =>
    exact { log := by simp [Protocol.run, kSigT, KState.init], J := Derivable.list (by simp [kSigT, Protocol.run, KState.init, botJust]),
            lockEv := Derivable.list (by simp [kSigT, Protocol.run, KState.init, botJust]),
            ownTok := by simp [Protocol.run, kSigT, KState.init],
            ownAgEq := by simp [Protocol.run, kSigT, KState.init],
            aw := by simp [Protocol.run, kSigT, KState.init] }
  | append_singleton h e ih =>
    have hr : (kSigT n f k Δ).run p u (h ++ [e]) = (kStep f Δ p ((kSigT n f k Δ).run p u h) e).1 := by
      simp [Protocol.run, kSigT, List.foldl_append]
    rw [hr]
    exact (kStep_ok (D := 2 * Δ) f Δ hΔ le_rfl (ih.mono (knowledge_mono h e)) (evOK_knowledge h e)).1

theorem kSigT_wellFormed (f : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) : (kSigT n f k Δ).WellFormed := by
  have key : ∀ (p : Fin n) (u : Bool) (h : List (LocalEvent n k)) (e : LocalEvent n k),
      Good p (Protocol.knowledge (h ++ [e])) (2 * Δ) ((kSigT n f k Δ).step p ((kSigT n f k Δ).run p u h) e) :=
    fun p u h e => kStep_ok (D := 2 * Δ) f Δ hΔ.le le_rfl
      ((run_inv f Δ hΔ.le p u h).mono (knowledge_mono h e)) (evOK_knowledge h e)
  refine ⟨?_, 2 * Δ, by linarith, ?_⟩
  · intro p u h e a ha t ht
    exact (key p u h e).2.1 a ha t ht
  · intro p u h e id d hd
    exact (key p u h e).2.2 _ hd id d rfl

end Final

end ByzSigT.Dev.WF
end

section
namespace ByzSigT

theorem chk_theorem_4_1 (k : ℕ) (hk : 1 ≤ k) (n f : ℕ)
    (hf : (2 ^ (k + 2) - 1) * f < (2 ^ (k + 1) - 1) * n) (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ P : Protocol n k, P.WellFormed ∧ Secure P f Δ :=
  ⟨kSigT n f k Δ, Dev.WF.kSigT_wellFormed f hΔ, fun F hF u GST hGST E hE =>
    ⟨claim_4_15 hk hf hΔ hF hGST hE, claim_4_25 hk hf hΔ hF hGST hE,
      claim_4_26 hk hf hΔ hF hGST hE⟩⟩

end ByzSigT
end

theorem solution : type_of% @ByzSigT.chk_theorem_4_1 := @ByzSigT.chk_theorem_4_1
