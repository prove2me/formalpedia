-- Prove2me | Definitions.hex_a7.hex_a6.Def_ShiAuthentication_BA_PolyB
-- name    : ShiAuthentication_BA_PolyB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:23:01.611636+00:00
-- url     : https://prove2.me/theorems/a7a63e6f-59e3-5470-8473-4db77a2dc833
-- title:
--   Polynomial-time parsing, Confirm output and sends of $\Pi_{\mathrm{BA}}$
-- statement:
--   Polynomial-time Complexitylib implementations, each proved equal to the specification of the mission's protocol:
--
--   1. the bounded direct-record parser `parseDirect`;
--   2. the forwarded-packet parser `parseForward`, including overflow rejection and validation of the vector and table;
--   3. the output of one $\Pi_{\mathrm{Confirm}}$ call: support set, conflict graph $\Gamma_p$, and the rule $|\mathrm{Supp}_p|-\mathrm{fracMM}(\Gamma_p)\ge n-t$;
--   4. the evaluated outgoing message codes of a Confirm step (signed direct message, or forwarding vector plus key table).
--
--   Items 2 and 3 take the scanner and the matching evaluator as hypotheses.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, Theorem 4.6 (p. 21), proof p. 22 ("Checking signatures, constructing Γp, and finding a maximum matching require polynomial computation")

import Definitions.hex_c5.hex_5b.Def_ShiAuthentication_BA_PolyA

set_option autoImplicit false



namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA
open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBool encBits frame)

theorem pd_encNat (k : ℕ) : ShiAuthentication.BA.encNat k = frame (Nat.bits k) := rfl

theorem pd_encMsg_append_inj : ∀ (a b : Msg) (r r' : List Bool),
    encMsg a ++ r = encMsg b ++ r' → a = b ∧ r = r' := by
  intro a
  induction a with
  | num k =>
    intro b r r' h
    cases b <;> simp [encMsg, pd_encNat, List.append_assoc] at h ⊢
    obtain ⟨h1, h2⟩ := Turing.MultiTapeTM.frame_append_inj h
    exact ⟨Turing.MultiTapeTM.encNat.injective h1, h2⟩
  | key k =>
    intro b r r' h
    cases b <;> simp [encMsg, pd_encNat, List.append_assoc] at h ⊢
    obtain ⟨h1, h2⟩ := Turing.MultiTapeTM.frame_append_inj h
    exact ⟨Turing.MultiTapeTM.encNat.injective h1, h2⟩
  | sig k m ih =>
    intro b r r' h
    cases b <;> simp [encMsg, pd_encNat, List.append_assoc] at h ⊢
    rename_i k' m'
    obtain ⟨h1, h2⟩ := Turing.MultiTapeTM.frame_append_inj h
    obtain ⟨h3, h4⟩ := ih m' r r' h2
    exact ⟨⟨Turing.MultiTapeTM.encNat.injective h1, h3⟩, h4⟩
  | nil =>
    intro b r r' h
    cases b <;> simp [encMsg, List.append_assoc] at h ⊢
    exact h
  | cons a b iha ihb =>
    intro c r r' h
    cases c <;> simp [encMsg, List.append_assoc] at h ⊢
    rename_i a' b'
    obtain ⟨h1, h2⟩ := iha a' _ _ h
    subst h1
    obtain ⟨h3, h4⟩ := ihb b' _ _ h2
    exact ⟨⟨rfl, h3⟩, h4⟩

theorem pd_encMsg_inj {a b : Msg} (h : encMsg a = encMsg b) : a = b :=
  (pd_encMsg_append_inj a b [] [] (by simpa using h)).1

def pdC : List Bool := [true, false, false]

def pdN (b : List Bool) : List Bool := [false, false, false] ++ frame b

def pdK (b : List Bool) : List Bool := [false, false, true] ++ frame b

def pdNil : List Bool := [false, true, true]

def pdPre (xb : List Bool) : List Bool := pdC ++ pdN xb ++ pdC ++ [false, false, true]

def pdSuf (cc xb kb nb : List Bool) : List Bool :=
  pdC ++ pdN nb ++ (pdC ++ ([false, true, false] ++ frame kb ++
    (pdC ++ cc ++ (pdC ++ pdN [] ++ (pdC ++ pdN xb ++ (pdC ++ pdK kb ++ (pdC ++ pdN nb ++ pdNil))))))
    ++ pdNil)

def pdCode (cc xb kb nb : List Bool) : List Bool := pdPre xb ++ (frame kb ++ pdSuf cc xb kb nb)

theorem pd_code_eq (ctx : Msg) (x k : ℕ) (bb : Bool) :
    encMsg (directMsg ctx x k bb) =
      pdCode (encMsg ctx) (Nat.bits x) (Nat.bits k) (Nat.bits (bitNum bb)) := by
  simp [directMsg, payload, listMsg, encMsg, pdCode, pdPre, pdSuf, pdC, pdN, pdK, pdNil, pd_encNat,
    List.append_assoc]

theorem pd_parse_direct (ctx : Msg) (x k : ℕ) (bb : Bool) :
    parseDirectRaw ctx x (directMsg ctx x k bb) = some (k, bb) := by
  cases bb <;> simp [directMsg, listMsg, parseDirectRaw, bitNum, verify]

theorem pd_parse_inv (ctx : Msg) (x k : ℕ) (bb : Bool) (m : Msg)
    (h : parseDirectRaw ctx x m = some (k, bb)) : m = directMsg ctx x k bb := by
  unfold parseDirectRaw at h
  split at h
  · rename_i x' k' b σ
    split_ifs at h with hc
    obtain ⟨hx, hb, hv⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [verify] at hv
    subst hx; subst hv
    have : bitNum (decide (b = 1)) = b := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with rfl | rfl <;> rfl
    simp [directMsg, listMsg, this]
  · simp at h

def pdKey (w : List Bool) (x : ℕ) : ℕ :=
  Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.unframe (w.drop (13 + 2 * (Nat.bits x).length)))

def pdF (p : ℕ × List Bool × ℕ × List Bool) : Option (ℕ × Bool) :=
  if p.2.2.2.length ≤ p.1 then
    (if p.2.2.2 = pdCode p.2.1 (Nat.bits p.2.2.1) (Nat.bits (pdKey p.2.2.2 p.2.2.1)) [] then
       some (pdKey p.2.2.2 p.2.2.1, false)
     else if p.2.2.2 = pdCode p.2.1 (Nat.bits p.2.2.1) (Nat.bits (pdKey p.2.2.2 p.2.2.1)) [true] then
       some (pdKey p.2.2.2 p.2.2.1, true)
     else none)
  else none

theorem pd_code_ne (cc xb kb : List Bool) : pdCode cc xb kb [true] ≠ pdCode cc xb kb [] := by
  simp [pdCode, pdPre, pdSuf, pdC, pdN, pdK, pdNil, Turing.MultiTapeTM.frame]

theorem pd_ofBits_bits (k : ℕ) : Turing.MultiTapeTM.ofBits (Nat.bits k) = k := Nat.foldr_bit_bits k

theorem pd_key_code (cc kb nb : List Bool) (x : ℕ) :
    pdKey (pdCode cc (Nat.bits x) kb nb) x = Turing.MultiTapeTM.ofBits kb := by
  unfold pdKey pdCode
  rw [List.drop_left' (by simp [pdPre, pdC, pdN, Turing.MultiTapeTM.length_frame]; omega),
    Turing.MultiTapeTM.unframe_frame_append]

theorem pd_spec : ParseDirectSpec pdF := by
  intro lim ctx x m K hK
  unfold parseDirect pdF
  simp only
  by_cases hw : ((encMsg m).take K).length ≤ lim
  · have hlt : (encMsg m).length < K := by
      by_contra hc
      rw [List.length_take, Nat.min_eq_left (by omega)] at hw; omega
    rw [List.take_of_length_le (by omega)] at hw ⊢
    rw [if_pos hw, if_pos hw]
    cases hp : parseDirectRaw ctx x m with
    | some kb =>
      obtain ⟨k0, b0⟩ := kb
      have hm := pd_parse_inv ctx x k0 b0 m hp
      subst hm
      rw [pd_code_eq, pd_key_code, pd_ofBits_bits]
      cases b0
      · simp [bitNum]
      · have h1 : Nat.bits 1 = [true] := rfl
        simp [bitNum, h1, pd_code_ne]
    | none =>
      have hno : ∀ k bb, encMsg m ≠ encMsg (directMsg ctx x k bb) := by
        intro k bb h
        have := pd_encMsg_inj h
        subst this
        rw [pd_parse_direct] at hp; simp at hp
      have e0 := hno (pdKey (encMsg m) x) false
      have e1 := hno (pdKey (encMsg m) x) true
      rw [pd_code_eq] at e0 e1
      have e0' : encMsg m ≠ pdCode (encMsg ctx) (Nat.bits x) (Nat.bits (pdKey (encMsg m) x)) [] := by
        simpa [bitNum] using e0
      have e1' : encMsg m ≠ pdCode (encMsg ctx) (Nat.bits x) (Nat.bits (pdKey (encMsg m) x)) [true] := by
        simpa [bitNum] using e1
      rw [if_neg e0', if_neg e1']
  · rw [if_neg hw]
    have : ¬ (encMsg m).length ≤ lim := by
      intro h; apply hw; rw [List.length_take]; omega
    rw [if_neg this]

section PT
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem pd_frame_pt' {w : γ → List Bool} (hw : ComputableTidilyInPolyTime w encIn encBits) :
    ComputableTidilyInPolyTime (fun a => frame (w a)) encIn encBits :=
  (bitsFrame encBits).comp hw

theorem pd_code_pt : ComputableTidilyInPolyTime
    (fun p : List Bool × List Bool × List Bool × List Bool => pdCode p.1 p.2.1 p.2.2.1 p.2.2.2)
    (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair encBits encBits))) encBits := by
  unfold pdCode pdPre pdSuf pdC pdN pdK pdNil
  fun_prop

attribute [local irreducible] pdCode in
@[fun_prop] theorem pd_code_pt' {a b c d : γ → List Bool}
    (ha : ComputableTidilyInPolyTime a encIn encBits) (hb : ComputableTidilyInPolyTime b encIn encBits)
    (hc : ComputableTidilyInPolyTime c encIn encBits) (hd : ComputableTidilyInPolyTime d encIn encBits) :
    ComputableTidilyInPolyTime (fun x => pdCode (a x) (b x) (c x) (d x)) encIn encBits :=
  by
  have h := pd_code_pt.comp' (ha.prod (hb.prod (hc.prod hd)))
  exact h

theorem pd_key_pt : ComputableTidilyInPolyTime (fun p : List Bool × ℕ => pdKey p.1 p.2)
    (Turing.MultiTapeTM.encPair encBits Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encNat := by
  unfold pdKey
  have hx : ComputableTidilyInPolyTime (fun p : List Bool × ℕ => Nat.bits p.2)
      (Turing.MultiTapeTM.encPair encBits Turing.MultiTapeTM.encUnary) encBits := natBits.comp (unary_to_binary.comp (snd _ _))
  have hl : ComputableTidilyInPolyTime (fun p : List Bool × ℕ => 13 + 2 * (Nat.bits p.2).length)
      (Turing.MultiTapeTM.encPair encBits Turing.MultiTapeTM.encUnary) Turing.MultiTapeTM.encUnary := by fun_prop
  exact ComputableTidilyInPolyTime.bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp (bitsDropWithInput (fst _ _) hl))

attribute [local irreducible] pdKey in
@[fun_prop] theorem pd_key_pt' {w : γ → List Bool} {x : γ → ℕ}
    (hw : ComputableTidilyInPolyTime w encIn encBits)
    (hx : ComputableTidilyInPolyTime x encIn Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => pdKey (w a) (x a)) encIn Turing.MultiTapeTM.encNat := by
  have h := pd_key_pt.comp' (hw.prod hx)
  exact h

@[fun_prop] theorem pd_bitsU_pt' {x : γ → ℕ}
    (hx : ComputableTidilyInPolyTime x encIn Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => Nat.bits (x a)) encIn encBits :=
  natBits.comp (unary_to_binary.comp hx)

@[fun_prop] theorem pd_bitsB_pt' {x : γ → ℕ}
    (hx : ComputableTidilyInPolyTime x encIn Turing.MultiTapeTM.encNat) :
    ComputableTidilyInPolyTime (fun a => Nat.bits (x a)) encIn encBits :=
  natBits.comp hx

theorem pd_pt : ComputableTidilyInPolyTime pdF encPDIn encPDOut := by
  unfold pdF
  fun_prop

end PT

theorem pd_exists : ∃ pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool), ParseDirectSpec pd ∧
    ComputableTidilyInPolyTime pd encPDIn encPDOut :=
  ⟨pdF, pd_spec, pd_pt⟩

end ShiAuthentication.BA.Poly



namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA
open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBits)
open Turing.MultiTapeTM.ComputableTidilyInPolyTime

def pf_consTag : List Bool := [true, false, false]
def pf_nilCode : List Bool := [false, true, true]

def pf_split (sc : List Bool → ℕ) (w : List Bool) : List Bool × List Bool :=
  ((w.drop 3).take (sc (w.drop 3)), (w.drop 3).drop (sc (w.drop 3)))

def pf_lstep (sc : List Bool → ℕ) (s : List Bool × List (List Bool)) : List Bool × List (List Bool) :=
  if s.1.take 3 = pf_consTag then ((pf_split sc s.1).2, s.2 ++ [(pf_split sc s.1).1]) else s

def pf_entryOk (e : List Bool) : Bool :=
  (e.take 6 == [true, false, false, false, false, false]) &&
    ((Turing.MultiTapeTM.dropFrame (e.drop 6)).take 3 == [false, false, true])

def pf_entryVal (e : List Bool) : ℕ × ℕ :=
  (Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.unframe (e.drop 6)),
    Turing.MultiTapeTM.ofBits (Turing.MultiTapeTM.unframe ((Turing.MultiTapeTM.dropFrame (e.drop 6)).drop 3)))

def pf_list (sc : List Bool → ℕ) (w : List Bool) : List Bool × List (List Bool) := (pf_lstep sc)^[w.length] (w, [])

abbrev PFIn := ℕ × ℕ × ℕ × List Bool × ℕ × List Bool

def pf_vs (sc : List Bool → ℕ) (p : PFIn) : List Bool × List (List Bool) := pf_list sc (pf_split sc p.2.2.2.2.2).1
def pf_ts (sc : List Bool → ℕ) (p : PFIn) : List Bool × List (List Bool) := pf_list sc (pf_split sc p.2.2.2.2.2).2

def pf_tbl (sc : List Bool → ℕ) (p : PFIn) : List (ℕ × ℕ) := (pf_ts sc p).2.map pf_entryVal

def pf_cond (sc : List Bool → ℕ) (p : PFIn) : Bool :=
  decide (p.2.2.2.2.2.length ≤ p.2.2.1) && (p.2.2.2.2.2.take 3 == pf_consTag) &&
    ((pf_vs sc p).1 == pf_nilCode) && ((pf_ts sc p).1 == pf_nilCode) &&
    decide ((pf_vs sc p).2.length = p.1) && (pf_ts sc p).2.all pf_entryOk &&
    (pf_tbl sc p).all (fun e => decide (e.1 < p.1) && decide (e.1 ≠ p.2.2.2.2.1)) &&
    decide ((pf_tbl sc p).map Prod.fst).Nodup

def pf_impl (sc : List Bool → ℕ) (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (p : PFIn) :
    Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)) :=
  if pf_cond sc p = true then
    some ((List.range p.1).map (fun x => pd (p.2.1, p.2.2.2.1, x, (pf_vs sc p).2.getD x pf_nilCode)),
      pf_tbl sc p)
  else none

def pf_spine : Msg → List Msg × Msg
  | .cons a b => (a :: (pf_spine b).1, (pf_spine b).2)
  | m => ([], m)

theorem pf_toList_eq (m : Msg) :
    Msg.toList? m = if (pf_spine m).2 = .nil then some (pf_spine m).1 else none := by
  induction m with
  | cons a b _ ihb =>
    simp only [Msg.toList?, pf_spine, ihb]
    split_ifs <;> simp_all
  | nil => simp [Msg.toList?, pf_spine]
  | num k => simp [Msg.toList?, pf_spine]
  | key k => simp [Msg.toList?, pf_spine]
  | sig k m _ => simp [Msg.toList?, pf_spine]

theorem pf_take3_cons (a b : Msg) : (encMsg (.cons a b)).take 3 = pf_consTag := by
  simp [encMsg, pf_consTag]

theorem pf_take3_ncons (m : Msg) (h : ∀ a b, m ≠ .cons a b) : (encMsg m).take 3 ≠ pf_consTag := by
  cases m with
  | cons a b => exact absurd rfl (h a b)
  | _ => simp [encMsg, pf_consTag]

theorem pf_encMsg_len (m : Msg) : 3 ≤ (encMsg m).length := by
  cases m <;> simp [encMsg]

theorem pf_nil_iff (m : Msg) : encMsg m = pf_nilCode ↔ m = .nil := by
  cases m with
  | nil => simp [encMsg, pf_nilCode]
  | _ => simp [encMsg, pf_nilCode]

theorem pf_split_cons (sc : List Bool → ℕ) (hsc : ScanSpec sc) (a b : Msg) :
    pf_split sc (encMsg (.cons a b)) = (encMsg a, encMsg b) := by
  have h : (encMsg (.cons a b)).drop 3 = encMsg a ++ encMsg b := by simp [encMsg]
  simp only [pf_split, h, hsc.1 a (encMsg b)]
  simp

theorem pf_lstep_ncons (sc : List Bool → ℕ) (m : Msg) (h : ∀ a b, m ≠ .cons a b)
    (acc : List (List Bool)) : pf_lstep sc (encMsg m, acc) = (encMsg m, acc) := by
  simp [pf_lstep, pf_take3_ncons m h]

theorem pf_iter (sc : List Bool → ℕ) (hsc : ScanSpec sc) (m : Msg) :
    ∀ (k : ℕ) (acc : List (List Bool)), (pf_spine m).1.length ≤ k →
      (pf_lstep sc)^[k] (encMsg m, acc) = (encMsg (pf_spine m).2, acc ++ (pf_spine m).1.map encMsg) := by
  induction m with
  | cons a b _ ihb =>
    intro k acc hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp [pf_spine] at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have : pf_lstep sc (encMsg (.cons a b), acc) = (encMsg b, acc ++ [encMsg a]) := by
      simp only [pf_lstep, pf_take3_cons, if_true, pf_split_cons sc hsc]
    rw [this, ihb k _ (by simp [pf_spine] at hk; omega)]
    simp [pf_spine]
  | nil => intro k acc _; simp [pf_spine, Function.iterate_fixed (pf_lstep_ncons sc .nil (by simp) acc)]
  | num x => intro k acc _; simp [pf_spine, Function.iterate_fixed (pf_lstep_ncons sc (.num x) (by simp) acc)]
  | key x => intro k acc _; simp [pf_spine, Function.iterate_fixed (pf_lstep_ncons sc (.key x) (by simp) acc)]
  | sig x c _ => intro k acc _; simp [pf_spine, Function.iterate_fixed (pf_lstep_ncons sc (.sig x c) (by simp) acc)]

theorem pf_spine_len (m : Msg) : (pf_spine m).1.length ≤ (encMsg m).length := by
  induction m with
  | cons a b _ ihb => simp only [pf_spine, List.length_cons, encMsg, List.length_append]; have := pf_encMsg_len a; simp; omega
  | _ => simp [pf_spine]

theorem pf_list_eq (sc : List Bool → ℕ) (hsc : ScanSpec sc) (m : Msg) :
    pf_list sc (encMsg m) = (encMsg (pf_spine m).2, (pf_spine m).1.map encMsg) := by
  simpa [pf_list] using pf_iter sc hsc m _ [] (pf_spine_len m)

theorem pf_encNat_frame (k : ℕ) : ShiAuthentication.BA.encNat k = Turing.MultiTapeTM.frame (Nat.bits k) := rfl

theorem pf_ofBits_bits (k : ℕ) : Turing.MultiTapeTM.ofBits (Nat.bits k) = k := Nat.foldr_bit_bits k

theorem pf_entry (m : Msg) :
    pf_entryOk (encMsg m) = (parseEntry m).isSome ∧
      ∀ e, parseEntry m = some e → pf_entryVal (encMsg m) = e := by
  cases m with
  | cons a b =>
    cases a with
    | num x =>
      cases b with
      | key k =>
        refine ⟨?_, ?_⟩
        · simp [pf_entryOk, encMsg, parseEntry, pf_encNat_frame]
        · intro e he
          simp only [parseEntry, Option.some.injEq] at he
          subst he
          simp [pf_entryVal, encMsg, pf_encNat_frame, pf_ofBits_bits]
      | _ => simp [pf_entryOk, encMsg, parseEntry, pf_encNat_frame]
    | _ => simp [pf_entryOk, encMsg, parseEntry]
  | _ => simp [pf_entryOk, encMsg, parseEntry]

theorem pf_all_ok (ts : List Msg) :
    (ts.map encMsg).all pf_entryOk = (ts.map parseEntry).all Option.isSome := by
  simp only [List.all_map]
  congr 1
  funext e
  simp [(pf_entry e).1]

theorem pf_tbl_eq (ts : List Msg) (hall : ∀ e ∈ ts, (parseEntry e).isSome) :
    (ts.map parseEntry).filterMap id = ts.map (fun e => pf_entryVal (encMsg e)) := by
  induction ts with
  | nil => rfl
  | cons e ts ih =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hall e (by simp))
    have ih' := ih (fun e' he' => hall e' (by simp [he']))
    simp only [List.map_cons, List.filterMap_cons, hv, id] at ih' ⊢
    rw [(pf_entry e).2 v hv, ih']

theorem pf_out_eq (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (hpd : ParseDirectSpec pd)
    (n dl : ℕ) (ctx : Msg) (vs : List Msg) :
    (List.range n).map (fun x => pd (dl, encMsg ctx, x, (vs.map encMsg).getD x pf_nilCode)) =
      (List.range n).map (fun x => parseDirect dl ctx x (vs.getD x .nil)) := by
  apply List.map_congr_left
  intro x _
  have h1 : (vs.map encMsg).getD x pf_nilCode = encMsg (vs.getD x .nil) := by
    rw [show pf_nilCode = encMsg .nil from rfl, List.getD_map]
  rw [h1]
  have h2 := hpd dl ctx x (vs.getD x .nil) ((encMsg (vs.getD x .nil)).length + dl + 1) (by omega)
  rwa [List.take_of_length_le (by omega)] at h2

theorem pf_spec (sc : List Bool → ℕ) (hsc : ScanSpec sc)
    (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (hpd : ParseDirectSpec pd) :
    ParseForwardSpec (pf_impl sc pd) := by
  intro n dl fl ctx j m _
  by_cases hlen : (encMsg m).length ≤ fl
  · have hw : (encMsg m).take (fl + 1) = encMsg m := List.take_of_length_le (by omega)
    rw [if_pos hlen]
    cases m with
    | cons vec tab =>
      have hvs : pf_vs sc (n, dl, fl, encMsg ctx, j, encMsg (Msg.cons vec tab)) =
          (encMsg (pf_spine vec).2, (pf_spine vec).1.map encMsg) := by
        simp only [pf_vs, pf_split_cons sc hsc, pf_list_eq sc hsc]
      have hts : pf_ts sc (n, dl, fl, encMsg ctx, j, encMsg (Msg.cons vec tab)) =
          (encMsg (pf_spine tab).2, (pf_spine tab).1.map encMsg) := by
        simp only [pf_ts, pf_split_cons sc hsc, pf_list_eq sc hsc]
      have htbl : pf_tbl sc (n, dl, fl, encMsg ctx, j, encMsg (Msg.cons vec tab)) =
          (pf_spine tab).1.map (fun e => pf_entryVal (encMsg e)) := by
        simp only [pf_tbl, hts, List.map_map]; rfl
      rw [hw]
      simp only [pf_impl, pf_cond, hvs, hts, htbl, pf_take3_cons, parseForwardRaw, pf_toList_eq]
      by_cases hv : (pf_spine vec).2 = .nil
      · by_cases ht : (pf_spine tab).2 = .nil
        · simp only [hv, ht, if_true, pf_all_ok]
          by_cases hall : ∀ e ∈ (pf_spine tab).1, (parseEntry e).isSome
          · rw [pf_tbl_eq _ hall, pf_out_eq pd hpd]
            have hn : encMsg Msg.nil = pf_nilCode := rfl
            simp [hlen, Bool.decide_and, hn, and_assoc]
          · have : ((pf_spine tab).1.map parseEntry).all Option.isSome = false := by
              simpa [List.all_eq_true] using hall
            simp [this]
        · have : encMsg (pf_spine tab).2 ≠ pf_nilCode := fun h => ht ((pf_nil_iff _).1 h)
          simp [ht, this]
      · have : encMsg (pf_spine vec).2 ≠ pf_nilCode := fun h => hv ((pf_nil_iff _).1 h)
        simp [hv, this]
    | _ =>
      simp [pf_impl, pf_cond, encMsg, pf_consTag, parseForwardRaw]
  · rw [if_neg hlen]
    have : ((encMsg m).take (fl + 1)).length = fl + 1 := by simp; omega
    simp [pf_impl, pf_cond, this]

theorem pf_entryOk_pt : ComputableTidilyInPolyTime pf_entryOk encBits Turing.MultiTapeTM.encBool := by
  unfold pf_entryOk; fun_prop

theorem pf_entryVal_pt : ComputableTidilyInPolyTime pf_entryVal encBits encNN := by
  unfold pf_entryVal; fun_prop

section
variable (sc : List Bool → ℕ) (hscp : ComputableTidilyInPolyTime sc encBits Turing.MultiTapeTM.encUnary)
include hscp

theorem pf_split1_pt : ComputableTidilyInPolyTime (fun w => (pf_split sc w).1) encBits encBits := by
  unfold pf_split; fun_prop

theorem pf_split2_pt : ComputableTidilyInPolyTime (fun w => (pf_split sc w).2) encBits encBits := by
  unfold pf_split; fun_prop

theorem pf_lstep_pt : ComputableTidilyInPolyTime (pf_lstep sc)
    (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encList encBits)) (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encList encBits)) := by
  have h1 := pf_split1_pt sc hscp
  have h2 := pf_split2_pt sc hscp
  unfold pf_lstep
  fun_prop

omit hscp in
theorem pf_encList_append (a : List (List Bool)) (x : List Bool) :
    (Turing.MultiTapeTM.encList encBits (a ++ [x])).length =
      (Turing.MultiTapeTM.encList encBits a).length + (2 * x.length + 1) := by
  induction a with
  | nil => simp [Turing.MultiTapeTM.encList_cons]
  | cons y a ih => simp only [List.cons_append, Turing.MultiTapeTM.encList_cons, List.length_append] at ih ⊢; omega

omit hscp in
theorem pf_lstep_growth (st : List Bool × List (List Bool)) :
    (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encList encBits) (pf_lstep sc st)).length ≤
      (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encList encBits) st).length + 0 := by
  unfold pf_lstep
  split_ifs with h
  · have h3 : 3 ≤ st.1.length := by
      have := congrArg List.length h
      simp [pf_consTag] at this
      omega
    simp only [Turing.MultiTapeTM.encPair_apply, List.length_append, Turing.MultiTapeTM.length_frame,
      pf_split, pf_encList_append]
    simp only [encBits, Function.Embedding.refl_apply, List.length_drop, List.length_take]
    have : min (sc (List.drop 3 st.1)) (st.1.length - 3) ≤ st.1.length - 3 := min_le_right _ _
    omega
  · simp

theorem pf_list_pt : ComputableTidilyInPolyTime (pf_list sc) encBits
    (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encList encBits)) := by
  have := pf_lstep_pt sc hscp
  unfold pf_list
  exact iterate_of_bounded_growth (by fun_prop) (by fun_prop) this (pf_lstep_growth sc)

theorem pf_vs_pt : ComputableTidilyInPolyTime (pf_vs sc) encPFIn
    (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encList encBits)) := by
  have h1 := pf_split1_pt sc hscp
  have h2 := pf_list_pt sc hscp
  unfold pf_vs; fun_prop

theorem pf_ts_pt : ComputableTidilyInPolyTime (pf_ts sc) encPFIn
    (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encList encBits)) := by
  have h1 := pf_split2_pt sc hscp
  have h2 := pf_list_pt sc hscp
  unfold pf_ts; fun_prop

theorem pf_tbl_pt : ComputableTidilyInPolyTime (pf_tbl sc) encPFIn (Turing.MultiTapeTM.encList encNN) := by
  have h1 := pf_ts_pt sc hscp
  have h2 := pf_entryVal_pt
  unfold pf_tbl; fun_prop

theorem pf_cond_pt : ComputableTidilyInPolyTime (pf_cond sc) encPFIn Turing.MultiTapeTM.encBool := by
  have h1 := pf_ts_pt sc hscp
  have h2 := pf_vs_pt sc hscp
  have h3 := pf_tbl_pt sc hscp
  have h4 := pf_entryOk_pt
  have h5 : ComputableTidilyInPolyTime (fun p => decide ((pf_tbl sc p).map Prod.fst).Nodup) encPFIn
      Turing.MultiTapeTM.encBool :=
    (Turing.MultiTapeTM.ComputableInPolyTime.decide_nodup (by
      exact (show ComputableTidilyInPolyTime (fun p => (pf_tbl sc p).map Prod.fst) encPFIn
        (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) by fun_prop).computableInPolyTime)).tidy
  unfold pf_cond
  fun_prop

theorem pf_impl_pt (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool))
    (hpdp : ComputableTidilyInPolyTime pd encPDIn encPDOut) :
    ComputableTidilyInPolyTime (pf_impl sc pd) encPFIn encPFOut := by
  have h1 := pf_cond_pt sc hscp
  have h2 := pf_vs_pt sc hscp
  have h3 := pf_tbl_pt sc hscp
  unfold pf_impl
  refine ComputableTidilyInPolyTime.cond h1 ?_ (const none)
  fun_prop

end

theorem pf_exists (sc : List Bool → ℕ) (hsc : ScanSpec sc)
    (hscp : ComputableTidilyInPolyTime sc encBits Turing.MultiTapeTM.encUnary)
    (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (hpd : ParseDirectSpec pd)
    (hpdp : ComputableTidilyInPolyTime pd encPDIn encPDOut) :
    ∃ pf : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool →
        Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)),
      ParseForwardSpec pf ∧ ComputableTidilyInPolyTime pf encPFIn encPFOut := by
  exact ⟨pf_impl sc pd, pf_spec sc hsc pd hpd, pf_impl_pt sc hscp pd hpdp⟩

end ShiAuthentication.BA.Poly



namespace ShiAuthentication.BA.Poly

open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBool encBits)

def conf_eqb (x s : ℕ) : Bool := decide (x = s)

@[fun_prop] theorem conf_eqb_pt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn Turing.MultiTapeTM.encUnary)
    (hg : ComputableTidilyInPolyTime g encIn Turing.MultiTapeTM.encNat) :
    ComputableTidilyInPolyTime (fun a => conf_eqb (f a) (g a)) encIn encBool :=
  (Turing.MultiTapeTM.ComputableTidilyInPolyTime.decide_eq Turing.MultiTapeTM.encNat).comp
    ((Turing.MultiTapeTM.ComputableTidilyInPolyTime.unary_to_binary.comp hf).prod hg)

abbrev conf_St := ℕ × ℕ × ℕ × List (ℕ × ℕ) × Bool × List (Option (ℕ × Bool)) ×
  List (Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)))

abbrev conf_encSt : conf_St ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encNN)
      (Turing.MultiTapeTM.encPair encBool (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encPDOut)
        (Turing.MultiTapeTM.encList encPFOut))))))

def conf_fwd (s : conf_St) : List (List (Option (ℕ × Bool))) :=
  s.2.2.2.2.2.2.flatMap (fun o => o.elim [] (fun q => [q.1]))

theorem conf_fwd_pt : ComputableTidilyInPolyTime conf_fwd conf_encSt
    (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList encPDOut)) := by
  unfold conf_fwd
  fun_prop

@[fun_prop] theorem conf_fwd_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → conf_St}
    (hf : ComputableTidilyInPolyTime f encIn conf_encSt) :
    ComputableTidilyInPolyTime (fun a => conf_fwd (f a)) encIn
      (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList encPDOut)) := conf_fwd_pt.comp hf

def conf_suppS (s : conf_St) : List ℕ :=
  (List.range s.1).filter (fun x => (s.2.2.2.2.2.1.getD x none).elim false
    (fun kb => decide (kb.2 = s.2.2.2.2.1) && (s.2.2.2.2.2.1 :: conf_fwd s).all
      (fun vec => decide (vec.getD x none ≠ some (kb.1, !s.2.2.2.2.1)))))

theorem conf_suppS_pt : ComputableTidilyInPolyTime conf_suppS conf_encSt
    (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := by
  unfold conf_suppS
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine filterWithInput (encA := Turing.MultiTapeTM.encUnary) (by fun_prop) ?_
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine optionElimWithInput (encB := Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat encBool)
    (by fun_prop) (by fun_prop) ?_
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine bool_and' (by fun_prop) ?_
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine allWithInput (encA := Turing.MultiTapeTM.encList encPDOut) (by fun_prop) ?_
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine decide_ne (encB := encPDOut) (by fun_prop) (by fun_prop)

@[fun_prop] theorem conf_suppS_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → conf_St}
    (hf : ComputableTidilyInPolyTime f encIn conf_encSt) :
    ComputableTidilyInPolyTime (fun a => conf_suppS (f a)) encIn
      (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encUnary) := conf_suppS_pt.comp hf

abbrev conf_encTab : ℕ × List (ℕ × ℕ) ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList encNN)

def conf_tabs (s : conf_St) : List (ℕ × List (ℕ × ℕ)) :=
  (List.range s.1).flatMap (fun x => if conf_eqb x s.2.2.1 then [(x, s.2.2.2.1)] else []) ++
  (List.range s.1).flatMap (fun j => (s.2.2.2.2.2.2.getD j none).elim [] (fun q => [(j, q.2)]))

theorem conf_tabs_pt : ComputableTidilyInPolyTime conf_tabs conf_encSt
    (Turing.MultiTapeTM.encList conf_encTab) := by
  unfold conf_tabs
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine listAppend' (encA := conf_encTab) ?_ ?_
  · open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
    refine flatMapWithInput (encA := Turing.MultiTapeTM.encUnary) (by fun_prop) ?_
    fun_prop
  · open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
    refine flatMapWithInput (encA := Turing.MultiTapeTM.encUnary) (by fun_prop) ?_
    open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
    refine optionElimWithInput (encB := Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encPDOut)
      (Turing.MultiTapeTM.encList encNN)) (by fun_prop) (by fun_prop) ?_
    fun_prop

@[fun_prop] theorem conf_tabs_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → conf_St}
    (hf : ComputableTidilyInPolyTime f encIn conf_encSt) :
    ComputableTidilyInPolyTime (fun a => conf_tabs (f a)) encIn
      (Turing.MultiTapeTM.encList conf_encTab) := conf_tabs_pt.comp hf

def conf_etest (s : conf_St) (j : ℕ) (e : ℕ × ℕ) (x : ℕ) : Bool :=
  conf_eqb x e.1 && decide (x ∈ conf_suppS s) && decide (j ∈ conf_suppS s) && decide (x ≠ j) &&
    (s.2.2.2.2.2.1.getD x none).elim false (fun kb => decide (e.2 ≠ kb.1))

theorem conf_etest_pt : ComputableTidilyInPolyTime
    (fun q : ((conf_St × ℕ) × (ℕ × ℕ)) × ℕ => conf_etest q.1.1.1 q.1.1.2 q.1.2 q.2)
    (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair conf_encSt
      Turing.MultiTapeTM.encUnary) encNN) Turing.MultiTapeTM.encUnary) encBool := by
  unfold conf_etest
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine bool_and' (by fun_prop) ?_
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine optionElimWithInput (encB := Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat encBool)
    (by fun_prop) (by fun_prop) ?_
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact decide_ne (encB := Turing.MultiTapeTM.encNat) (by fun_prop) (by fun_prop)

def conf_edges (s : conf_St) : List (ℕ × ℕ) :=
  (conf_tabs s).flatMap (fun jt => jt.2.flatMap (fun e => (List.range s.1).flatMap (fun x =>
    if conf_etest s jt.1 e x then [(min x jt.1, max x jt.1)] else [])))

abbrev conf_encUU : ℕ × ℕ ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary

theorem conf_edges_pt : ComputableTidilyInPolyTime conf_edges conf_encSt
    (Turing.MultiTapeTM.encList conf_encUU) := by
  unfold conf_edges
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine flatMapWithInput (encA := conf_encTab) (by fun_prop) ?_
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine flatMapWithInput (encA := encNN) (by fun_prop) ?_
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine flatMapWithInput (encA := Turing.MultiTapeTM.encUnary) (by fun_prop) ?_
  have ht : ComputableTidilyInPolyTime
      (fun q : ((conf_St × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => conf_etest q.1.1.1 q.1.1.2.1 q.1.2 q.2)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair conf_encSt
        conf_encTab) encNN) Turing.MultiTapeTM.encUnary) encBool :=
    by
      have hm : ComputableTidilyInPolyTime
          (fun q : ((conf_St × ℕ × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => (((q.1.1.1, q.1.1.2.1), q.1.2), q.2))
          (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair conf_encSt
            conf_encTab) encNN) Turing.MultiTapeTM.encUnary)
          (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair conf_encSt
            Turing.MultiTapeTM.encUnary) encNN) Turing.MultiTapeTM.encUnary) := by fun_prop
      exact conf_etest_pt.comp hm
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine cond ht ?_ (by fun_prop)
  fun_prop

@[fun_prop] theorem conf_edges_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → conf_St}
    (hf : ComputableTidilyInPolyTime f encIn conf_encSt) :
    ComputableTidilyInPolyTime (fun a => conf_edges (f a)) encIn
      (Turing.MultiTapeTM.encList conf_encUU) := conf_edges_pt.comp hf

abbrev conf_CIn := LT × ℕ × ℕ × ℕ × Bool × Row × Row

@[fun_prop] theorem conf_ctx_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → LT} {a b c : γ → ℕ}
    (hf : ComputableTidilyInPolyTime f encIn encLT)
    (ha : ComputableTidilyInPolyTime a encIn Turing.MultiTapeTM.encUnary)
    (hb : ComputableTidilyInPolyTime b encIn Turing.MultiTapeTM.encUnary)
    (hc : ComputableTidilyInPolyTime c encIn Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun x => ctxCodeT (f x, a x, b x, c x)) encIn encBits :=
  ctxCodeT_poly.comp (hf.prod (ha.prod (hb.prod hc)))

@[fun_prop] theorem conf_dl_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → LT}
    (hf : ComputableTidilyInPolyTime f encIn encLT) :
    ComputableTidilyInPolyTime (fun x => dlT (f x)) encIn Turing.MultiTapeTM.encUnary :=
  dlT_poly.comp hf

@[fun_prop] theorem conf_fl_pt' {γ : Type} {encIn : γ ↪ List Bool} {f : γ → LT}
    (hf : ComputableTidilyInPolyTime f encIn encLT) :
    ComputableTidilyInPolyTime (fun x => flT (f x)) encIn Turing.MultiTapeTM.encUnary :=
  flT_poly.comp hf

def conf_cc (p : conf_CIn) : List Bool := ctxCodeT (p.1, p.2.1, p.2.2.1, p.2.2.2.1)

def conf_pdArgs (p : conf_CIn) : List (ℕ × List Bool × ℕ × List Bool) :=
  (List.range p.1.1).map (fun x => (dlT p.1, conf_cc p, x, (p.2.2.2.2.2.1.getD x none).getD []))

def conf_pfArgs (p : conf_CIn) : List (ℕ × ℕ × ℕ × List Bool × ℕ × List Bool) :=
  (List.range p.1.1).map (fun j => (p.1.1, dlT p.1, flT p.1, conf_cc p, j,
    (p.2.2.2.2.2.2.getD j none).getD []))

theorem conf_pdArgs_pt : ComputableTidilyInPolyTime conf_pdArgs encCFIn
    (Turing.MultiTapeTM.encList encPDIn) := by
  unfold conf_pdArgs conf_cc
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine mapWithInput (encA := Turing.MultiTapeTM.encUnary) (by fun_prop) ?_
  fun_prop

theorem conf_pfArgs_pt : ComputableTidilyInPolyTime conf_pfArgs encCFIn
    (Turing.MultiTapeTM.encList encPFIn) := by
  unfold conf_pfArgs conf_cc
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine mapWithInput (encA := Turing.MultiTapeTM.encUnary) (by fun_prop) ?_
  fun_prop

def conf_has (c : Row) (x : ℕ) : Bool := (c.getD x none).isSome

@[fun_prop] theorem conf_has_pt' {γ : Type} {encIn : γ ↪ List Bool} {c : γ → Row} {x : γ → ℕ}
    (hc : ComputableTidilyInPolyTime c encIn encRow)
    (hx : ComputableTidilyInPolyTime x encIn Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => conf_has (c a) (x a)) encIn encBool := by
  unfold conf_has
  exact Turing.MultiTapeTM.ComputableTidilyInPolyTime.optionIsSome (encB := encBits) (by fun_prop)

def conf_drL (p : conf_CIn) (outs : List (Option (ℕ × Bool))) : List (Option (ℕ × Bool)) :=
  (List.range p.1.1).map (fun x => if conf_eqb x p.1.2.2.2.2.1 then some (p.1.2.2.2.2.2.1, p.2.2.2.2.1)
    else if conf_has p.2.2.2.2.2.1 x then outs.getD x none else none)

def conf_fwL (p : conf_CIn) (outs : List (Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)))) :
    List (Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ))) :=
  (List.range p.1.1).map (fun j => if conf_eqb j p.1.2.2.2.2.1 then none
    else if conf_has p.2.2.2.2.2.2 j then outs.getD j none else none)

theorem conf_drL_pt : ComputableTidilyInPolyTime (fun q : conf_CIn × List (Option (ℕ × Bool)) => conf_drL q.1 q.2)
    (Turing.MultiTapeTM.encPair encCFIn (Turing.MultiTapeTM.encList encPDOut))
    (Turing.MultiTapeTM.encList encPDOut) := by
  unfold conf_drL
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine mapWithInput (encA := Turing.MultiTapeTM.encUnary) (by fun_prop) ?_
  fun_prop

theorem conf_fwL_pt : ComputableTidilyInPolyTime
    (fun q : conf_CIn × List (Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ))) => conf_fwL q.1 q.2)
    (Turing.MultiTapeTM.encPair encCFIn (Turing.MultiTapeTM.encList encPFOut))
    (Turing.MultiTapeTM.encList encPFOut) := by
  unfold conf_fwL
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine mapWithInput (encA := Turing.MultiTapeTM.encUnary) (by fun_prop) ?_
  fun_prop

section
variable (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool))
  (pf : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool → Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)))
  (mmL : ℕ × List (ℕ × ℕ) → ℕ)

def conf_st (p : conf_CIn) : conf_St :=
  (p.1.1, p.1.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.2.1, p.2.2.2.2.1,
    conf_drL p ((conf_pdArgs p).map pd), conf_fwL p ((conf_pfArgs p).map pf))

def conf_cf (p : conf_CIn) : Option Bool :=
  if (conf_st pd pf p).1 + mmL ((conf_st pd pf p).1, conf_edges (conf_st pd pf p)) ≤
      (conf_suppS (conf_st pd pf p)).length + (conf_st pd pf p).2.1
  then some (conf_st pd pf p).2.2.2.2.1 else none

end

theorem conf_st_pt (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool))
    (hpdp : ComputableTidilyInPolyTime pd encPDIn encPDOut)
    (pf : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool → Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)))
    (hpfp : ComputableTidilyInPolyTime pf encPFIn encPFOut) :
    ComputableTidilyInPolyTime (conf_st pd pf) encCFIn conf_encSt := by
  have h1 : ComputableTidilyInPolyTime (fun p : conf_CIn => conf_drL p ((conf_pdArgs p).map pd))
      encCFIn (Turing.MultiTapeTM.encList encPDOut) :=
    conf_drL_pt.comp (Turing.MultiTapeTM.ComputableTidilyInPolyTime.id'.prod
      ((Turing.MultiTapeTM.ComputableTidilyInPolyTime.map hpdp).comp conf_pdArgs_pt))
  have h2 : ComputableTidilyInPolyTime (fun p : conf_CIn => conf_fwL p ((conf_pfArgs p).map pf))
      encCFIn (Turing.MultiTapeTM.encList encPFOut) :=
    conf_fwL_pt.comp (Turing.MultiTapeTM.ComputableTidilyInPolyTime.id'.prod
      ((Turing.MultiTapeTM.ComputableTidilyInPolyTime.map hpfp).comp conf_pfArgs_pt))
  unfold conf_st
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine prod (by fun_prop) (prod (by fun_prop) (prod (by fun_prop) (prod (by fun_prop)
    (prod (by fun_prop) (prod h1 h2)))))

theorem conf_cf_pt (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool))
    (hpdp : ComputableTidilyInPolyTime pd encPDIn encPDOut)
    (pf : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool → Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)))
    (hpfp : ComputableTidilyInPolyTime pf encPFIn encPFOut)
    (mmL : ℕ × List (ℕ × ℕ) → ℕ)
    (hmmp : ComputableTidilyInPolyTime mmL encMMIn Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (conf_cf pd pf mmL) encCFIn (Turing.MultiTapeTM.encOption encBool) := by
  have hst := conf_st_pt pd hpdp pf hpfp
  have hn : ComputableTidilyInPolyTime (fun p : conf_CIn => (conf_st pd pf p).1) encCFIn
      Turing.MultiTapeTM.encUnary := Turing.MultiTapeTM.ComputableTidilyInPolyTime.fst'  hst
  have hm : ComputableTidilyInPolyTime (fun p : conf_CIn => mmL ((conf_st pd pf p).1, conf_edges (conf_st pd pf p)))
      encCFIn Turing.MultiTapeTM.encUnary := hmmp.comp (hn.prod (conf_edges_pt.comp hst))
  have hs : ComputableTidilyInPolyTime (fun p : conf_CIn => (conf_suppS (conf_st pd pf p)).length) encCFIn
      Turing.MultiTapeTM.encUnary :=
    (Turing.MultiTapeTM.ComputableTidilyInPolyTime.length_list Turing.MultiTapeTM.encUnary).comp
      (conf_suppS_pt.comp hst)
  have ht : ComputableTidilyInPolyTime (fun p : conf_CIn => (conf_st pd pf p).2.1) encCFIn
      Turing.MultiTapeTM.encUnary := by
    have := Turing.MultiTapeTM.ComputableTidilyInPolyTime.snd' hst
    exact Turing.MultiTapeTM.ComputableTidilyInPolyTime.fst' this
  have hb : ComputableTidilyInPolyTime (fun p : conf_CIn => (conf_st pd pf p).2.2.2.2.1) encCFIn encBool := by
    fun_prop
  unfold conf_cf
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  refine ite_decide ?_ (optionSome encBool |>.comp hb) (const none)
  open Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact unary_le' (unary_add.comp (hn.prod hm)) (unary_add.comp (hs.prod ht))

theorem conf_dl_le_fl (I : LocalInit) : directLimit I ≤ forwardLimit I := by
  unfold forwardLimit
  calc directLimit I ≤ directLimit I + 64 * (I.κ + 1) := Nat.le_add_right _ _
    _ ≤ (I.n + 1) * (directLimit I + 64 * (I.κ + 1)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem conf_getD_map_range {α : Type} (f : ℕ → Option α) (n x : ℕ) (hx : x < n) :
    ((List.range n).map f).getD x none = f x := by
  simp [List.getD_eq_getElem?_getD, hx]

theorem conf_dr (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (hpd : ParseDirectSpec pd)
    (I : LocalInit) (proto phase call : ℕ) (b : Bool) (c0 c1 : Row) (r0 : List (Option Msg))
    (h0 : RowRel I c0 r0) (x : ℕ) (hx : x < I.n) :
    (conf_drL (liT I, proto, phase, call, b, c0, c1)
        ((conf_pdArgs (liT I, proto, phase, call, b, c0, c1)).map pd)).getD x none =
      directRec I (callCtx I proto phase call) b r0 x := by
  unfold conf_drL
  simp only [liT]
  rw [conf_getD_map_range _ _ _ hx]
  unfold directRec
  by_cases hs : x = I.self
  · simp [conf_eqb, hs]
  · have hs' : conf_eqb x I.self = false := by simp [conf_eqb, hs]
    simp only [hs', hs, Bool.false_eq_true, if_false]
    have hc := h0 x hx
    unfold conf_has
    rw [hc]
    cases hr : r0.getD x none with
    | none => simp
    | some m =>
      simp only [Option.map_some, Option.isSome_some, if_true]
      unfold conf_pdArgs
      rw [List.map_map, conf_getD_map_range _ _ _ hx]
      simp only [Function.comp_apply, hc, hr, Option.map_some, Option.getD_some, packetPrefix]
      exact hpd _ _ _ _ _ (Nat.lt_succ_of_le (conf_dl_le_fl I))

theorem conf_fw (pf : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool → Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)))
    (hpf : ParseForwardSpec pf)
    (I : LocalInit) (proto phase call : ℕ) (b : Bool) (c0 c1 : Row) (r1 : List (Option Msg))
    (h1 : RowRel I c1 r1) (j : ℕ) (hj : j < I.n) :
    (conf_fwL (liT I, proto, phase, call, b, c0, c1)
        ((conf_pfArgs (liT I, proto, phase, call, b, c0, c1)).map pf)).getD j none =
      if j = I.self then none else
        match r1.getD j none with
        | some m => parseForward I (callCtx I proto phase call) j m
        | none => none := by
  unfold conf_fwL
  simp only [liT]
  rw [conf_getD_map_range _ _ _ hj]
  by_cases hs : j = I.self
  · simp [conf_eqb, hs]
  · have hs' : conf_eqb j I.self = false := by simp [conf_eqb, hs]
    simp only [hs', hs, Bool.false_eq_true, if_false]
    have hc := h1 j hj
    unfold conf_has
    rw [hc]
    cases hr : r1.getD j none with
    | none => simp
    | some m =>
      simp only [Option.map_some, Option.isSome_some, if_true]
      unfold conf_pfArgs
      rw [List.map_map, conf_getD_map_range _ _ _ hj]
      simp only [Function.comp_apply, hc, hr, Option.map_some, Option.getD_some, packetPrefix]
      exact hpf I.n (directLimit I) (forwardLimit I) (callCtx I proto phase call) j m (conf_dl_le_fl I)

theorem conf_flatMap_elim {α β γ : Type} (g : α → Option (β × γ)) (l : List α) :
    (l.map g).flatMap (fun o => o.elim [] (fun q => [q.1])) = l.filterMap (fun a => (g a).map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.flatMap_cons, List.filterMap_cons, ih]
    cases g a <;> rfl

theorem conf_list_ext {α : Type} (l : List (Option α)) (n : ℕ) (f : ℕ → Option α) (hl : l.length = n)
    (h : ∀ x < n, l.getD x none = f x) : l = (List.range n).map f := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have := h i (by omega)
  rw [List.getD_eq_getElem _ _ h1] at this
  simp [this]

section
variable (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (hpd : ParseDirectSpec pd)
  (pf : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool → Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)))
  (hpf : ParseForwardSpec pf)
  (I : LocalInit) (proto phase call : ℕ) (b : Bool) (c0 c1 : Row) (r0 r1 : List (Option Msg))
  (h0 : RowRel I c0 r0) (h1 : RowRel I c1 r1)
include hpd h0 in
theorem conf_drL_eq :
    (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).2.2.2.2.2.1 =
      (List.range I.n).map (directRec I (callCtx I proto phase call) b r0) :=
  conf_list_ext _ _ _ (by simp [conf_st, conf_drL, liT])
    (fun x hx => conf_dr pd hpd I proto phase call b c0 c1 r0 h0 x hx)

include hpf h1 in
theorem conf_fwd_eq :
    conf_fwd (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)) =
      (List.range I.n).filterMap fun j => if j = I.self then none else
        match r1.getD j none with
        | some m => (parseForward I (callCtx I proto phase call) j m).map Prod.fst
        | none => none := by
  have hfw : (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).2.2.2.2.2.2 =
      (List.range I.n).map (fun j => if j = I.self then none else
        match r1.getD j none with
        | some m => parseForward I (callCtx I proto phase call) j m
        | none => none) :=
    conf_list_ext _ _ _ (by simp [conf_st, conf_fwL, liT])
      (fun j hj => conf_fw pf hpf I proto phase call b c0 c1 r1 h1 j hj)
  unfold conf_fwd
  rw [hfw, conf_flatMap_elim]
  congr 1
  funext j
  split_ifs
  · rfl
  · cases r1.getD j none <;> rfl

include hpd hpf h0 h1 in
theorem conf_supp_eq :
    confirmSupp I (callCtx I proto phase call) b r0 r1 =
      (conf_suppS (conf_st pd pf (liT I, proto, phase, call, b, c0, c1))).toFinset := by
  have hdr := conf_drL_eq pd hpd pf I proto phase call b c0 c1 r0 h0
  have hfwd := conf_fwd_eq pd pf hpf I proto phase call b c0 c1 r1 h1
  have hb : (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).2.2.2.2.1 = b := rfl
  have hn : (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).1 = I.n := rfl
  unfold confirmSupp conf_suppS
  rw [hfwd, hdr, hb, hn]
  ext y
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter, List.mem_range]
  refine and_congr_right (fun hy => ?_)
  rw [conf_getD_map_range _ _ _ hy]
  rcases directRec I (callCtx I proto phase call) b r0 y with _ | ⟨k, b'⟩ <;> rfl

include hpd hpf h0 h1 in
theorem conf_supp_len :
    (conf_suppS (conf_st pd pf (liT I, proto, phase, call, b, c0, c1))).length =
      (confirmSupp I (callCtx I proto phase call) b r0 r1).card := by
  rw [conf_supp_eq pd hpd pf hpf I proto phase call b c0 c1 r0 r1 h0 h1]
  unfold conf_suppS
  exact (List.toFinset_card_of_nodup ((List.nodup_range).filter _)).symm

include hpd hpf h0 h1 in
theorem conf_edges_eq :
    (conf_edges (conf_st pd pf (liT I, proto, phase, call, b, c0, c1))).toFinset =
      confirmConflicts I (callCtx I proto phase call) b r0 r1 := by
  have hS : ∀ y, y ∈ conf_suppS (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)) ↔
      y ∈ confirmSupp I (callCtx I proto phase call) b r0 r1 := by
    intro y
    rw [conf_supp_eq pd hpd pf hpf I proto phase call b c0 c1 r0 r1 h0 h1, List.mem_toFinset]
  have hSn : ∀ y ∈ confirmSupp I (callCtx I proto phase call) b r0 r1, y < I.n := by
    intro y hy
    unfold confirmSupp at hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy
    exact hy.1
  unfold confirmConflicts conf_edges conf_tabs
  ext e'
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_filterMap, List.mem_append, List.mem_cons]
  have hn : (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).1 = I.n := rfl
  have hself : (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).2.2.1 = I.self := rfl
  have htab : (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).2.2.2.1 = I.table := rfl
  have hfw : ∀ j < I.n, (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).2.2.2.2.2.2.getD j none =
      if j = I.self then none else
        match r1.getD j none with
        | some m => parseForward I (callCtx I proto phase call) j m
        | none => none :=
    fun j hj => conf_fw pf hpf I proto phase call b c0 c1 r1 h1 j hj
  have hdr : ∀ x < I.n, (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).2.2.2.2.2.1.getD x none =
      directRec I (callCtx I proto phase call) b r0 x :=
    fun x hx => conf_dr pd hpd I proto phase call b c0 c1 r0 h0 x hx
  have het : ∀ j e x, conf_etest (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)) j e x = true ↔
      x = e.1 ∧ x ∈ confirmSupp I (callCtx I proto phase call) b r0 r1 ∧
        j ∈ confirmSupp I (callCtx I proto phase call) b r0 r1 ∧ x ≠ j ∧
        ((conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).2.2.2.2.2.1.getD x none).elim false
          (fun kb => decide (e.2 ≠ kb.1)) = true := by
    intro j e x
    simp only [conf_etest, conf_eqb, Bool.and_eq_true, decide_eq_true_eq, ← hS]
    tauto
  simp only [hn, hself, htab]
  constructor
  · rintro ⟨jt, hjt, e, he, x, hx, hmem⟩
    split at hmem
    · rename_i hxt
      rw [List.mem_singleton] at hmem
      obtain ⟨hxe, hxS, hjS, hne, hk⟩ := (het _ _ _).1 hxt
      subst hxe
      refine ⟨jt, ?_, e, he, ?_⟩
      · rcases hjt with ⟨x0, hx0, hj0⟩ | ⟨j, hj, hj0⟩
        · left
          split at hj0
          · rename_i hx0s
            rw [List.mem_singleton] at hj0
            simp only [conf_eqb, decide_eq_true_eq] at hx0s
            rw [hj0, hx0s]
          · simp at hj0
        · right
          refine ⟨j, hj, ?_⟩
          rw [hfw j (List.mem_range.1 hj)] at hj0
          by_cases hs : j = I.self
          · simp [hs] at hj0
          · simp only [hs, if_false] at hj0 ⊢
            cases hr : r1.getD j none with
            | none =>
              have hr' : r1[j]?.getD none = none := by rw [← List.getD_eq_getElem?_getD]; exact hr
              simp [hr, hr'] at hj0
            | some m =>
              have hr' : r1[j]?.getD none = some m := by rw [← List.getD_eq_getElem?_getD]; exact hr
              simp only [hr, hr'] at hj0 ⊢
              cases hq : parseForward I (callCtx I proto phase call) j m with
              | none => simp [hq] at hj0
              | some q =>
                simp only [hq, Option.elim, List.mem_singleton] at hj0
                simp [hj0]
      · rw [if_pos, hmem]
        refine ⟨hxS, hjS, hne, ?_⟩
        rw [← hdr e.1 (List.mem_range.1 hx)]
        generalize (conf_st pd pf (liT I, proto, phase, call, b, c0, c1)).2.2.2.2.2.1.getD e.1 none = o at hk ⊢
        rcases o with _ | ⟨k, b'⟩
        · simp at hk
        · exact hk
    · simp at hmem
  · rintro ⟨jt, hjt, e, he, hif⟩
    split_ifs at hif with hc
    · obtain ⟨heS, hjS, hne, hk⟩ := hc
      simp only [Option.some.injEq] at hif
      have he1 : e.1 < I.n := hSn _ heS
      refine ⟨jt, ?_, e, he, e.1, List.mem_range.2 he1, ?_⟩
      · rcases hjt with rfl | ⟨j, hj, hj0⟩
        · left
          refine ⟨I.self, List.mem_range.2 (hSn _ hjS), ?_⟩
          simp [conf_eqb]
        · right
          refine ⟨j, hj, ?_⟩
          rw [hfw j (List.mem_range.1 hj)]
          by_cases hs : j = I.self
          · simp [hs] at hj0
          · simp only [hs, if_false] at hj0 ⊢
            cases hr : r1.getD j none with
            | none =>
              have hr' : r1[j]?.getD none = none := by rw [← List.getD_eq_getElem?_getD]; exact hr
              simp [hr, hr'] at hj0
            | some m =>
              have hr' : r1[j]?.getD none = some m := by rw [← List.getD_eq_getElem?_getD]; exact hr
              simp only [hr, hr'] at hj0 ⊢
              cases hq : parseForward I (callCtx I proto phase call) j m with
              | none => simp [hq] at hj0
              | some q =>
                simp only [hq, Option.map_some, Option.some.injEq] at hj0
                simp [← hj0]
      · rw [if_pos ((het _ _ _).2 ⟨rfl, heS, hjS, hne, ?_⟩), hif]
        · exact List.mem_singleton_self _
        · rw [hdr e.1 he1]
          generalize directRec I (callCtx I proto phase call) b r0 e.1 = o at hk ⊢
          rcases o with _ | ⟨k, b'⟩
          · simp at hk
          · exact hk

end

theorem conf_edges_lt (s : conf_St) : ∀ e ∈ conf_edges s, e.1 < s.1 ∧ e.2 < s.1 := by
  intro e he
  unfold conf_edges at he
  simp only [List.mem_flatMap] at he
  obtain ⟨jt, _, e0, _, x, hx, hm⟩ := he
  split at hm
  · rename_i ht
    rw [List.mem_singleton] at hm
    subst hm
    have hj : jt.1 ∈ conf_suppS s := by
      simp only [conf_etest, Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ht.1.1.2
    unfold conf_suppS at hj
    have hj' := List.mem_range.1 (List.mem_filter.1 hj).1
    have hx' := List.mem_range.1 hx
    constructor
    · exact lt_of_le_of_lt (min_le_left _ _) hx'
    · exact max_lt hx' hj'
  · simp at hm

theorem conf_spec (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (hpd : ParseDirectSpec pd)
    (pf : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool → Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)))
    (hpf : ParseForwardSpec pf) (mmL : ℕ × List (ℕ × ℕ) → ℕ) (hmm : MMSpec mmL) :
    ConfirmSpec (conf_cf pd pf mmL) := by
  intro I proto phase call b c0 c1 r0 r1 h0 h1
  unfold conf_cf Gen.confirmResult
  rw [hmm _ _ (conf_edges_lt _), conf_edges_eq pd hpd pf hpf I proto phase call b c0 c1 r0 r1 h0 h1,
    conf_supp_len pd hpd pf hpf I proto phase call b c0 c1 r0 r1 h0 h1]
  rfl

theorem cf_exists
    (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (hpd : ParseDirectSpec pd)
    (hpdp : ComputableTidilyInPolyTime pd encPDIn encPDOut)
    (pf : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool → Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)))
    (hpf : ParseForwardSpec pf) (hpfp : ComputableTidilyInPolyTime pf encPFIn encPFOut)
    (mmL : ℕ × List (ℕ × ℕ) → ℕ) (hmm : MMSpec mmL)
    (hmmp : ComputableTidilyInPolyTime mmL encMMIn Turing.MultiTapeTM.encUnary) :
    ∃ cf : LT × ℕ × ℕ × ℕ × Bool × Row × Row → Option Bool, ConfirmSpec cf ∧
      ComputableTidilyInPolyTime cf encCFIn (Turing.MultiTapeTM.encOption encBool) :=
  ⟨conf_cf pd pf mmL, conf_spec pd hpd pf hpf mmL hmm, conf_cf_pt pd hpdp pf hpfp mmL hmmp⟩

end ShiAuthentication.BA.Poly



namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA
open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBool encBits frame)

def sendC : List Bool := [true, false, false]
def sendNil : List Bool := [false, true, true]
def sendListCode (l : List (List Bool)) : List Bool := l.flatMap (fun a => sendC ++ a) ++ sendNil

theorem send_encNat (k : ℕ) : ShiAuthentication.BA.encNat k = frame (Nat.bits k) := rfl

theorem send_enc_listMsg (l : List Msg) : encMsg (listMsg l) = sendListCode (l.map encMsg) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listMsg, List.foldr_cons] at ih ⊢
    rw [encMsg, ih]; simp [sendListCode, sendC, List.append_assoc]

theorem send_eval_listExpr (own : ℕ) (v : View) (l : List Expr) :
    Expr.eval own v (listExpr l) = listMsg (l.map (Expr.eval own v)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [listExpr, listMsg, List.foldr_cons, List.map_cons] at ih ⊢
    rw [Expr.eval, ih]

def sendSF : Msg → Prop
  | .num _ => True
  | .key _ => True
  | .nil => True
  | .sig _ _ => False
  | .cons a b => sendSF a ∧ sendSF b

theorem send_eval_ofPlain (own : ℕ) (v : View) : ∀ m : Msg, sendSF m →
    Expr.eval own v (Expr.ofPlain m) = m
  | .num _, _ => rfl
  | .key _, _ => rfl
  | .nil, _ => rfl
  | .sig _ _, h => h.elim
  | .cons a b, h => by
    simp only [Expr.ofPlain, Expr.eval]
    rw [send_eval_ofPlain own v a h.1, send_eval_ofPlain own v b h.2]

theorem send_sf_listMsg (l : List Msg) (h : ∀ m ∈ l, sendSF m) : sendSF (listMsg l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    simp only [listMsg, List.foldr_cons] at ih ⊢
    exact ⟨h a (by simp), ih (fun m hm => h m (by simp [hm]))⟩

theorem send_sf_graph (g : Option (List (ℕ × ℕ))) : sendSF (graphMsg g) := by
  cases g with
  | none => trivial
  | some es =>
    refine ⟨trivial, send_sf_listMsg _ ?_⟩
    intro m hm
    simp only [List.mem_map] at hm
    obtain ⟨e, -, rfl⟩ := hm
    exact ⟨trivial, trivial⟩

theorem send_sf_ctx (I : LocalInit) (proto phase call : ℕ) : sendSF (callCtx I proto phase call) := by
  unfold callCtx
  apply send_sf_listMsg
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · trivial
  · cases I.sender <;> simp [sendSF]
  · trivial
  · trivial
  · exact send_sf_graph _

theorem send_sf_payload (ctx : Msg) (hc : sendSF ctx) (x k : ℕ) (b : Bool) :
    sendSF (payload ctx x k b) := by
  unfold payload
  apply send_sf_listMsg
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> first | exact hc | trivial

theorem send_eval_direct (I : LocalInit) (v : View) (proto phase call : ℕ) (b : Bool) :
    Expr.eval I.ownKey v (directExpr (callCtx I proto phase call) I.self I.ownKey b) =
      directMsg (callCtx I proto phase call) I.self I.ownKey b := by
  unfold directExpr directMsg
  rw [send_eval_listExpr]
  simp only [List.map_cons, List.map_nil, Expr.eval]
  rw [send_eval_ofPlain _ _ _ (send_sf_payload _ (send_sf_ctx I proto phase call) _ _ _)]

abbrev SDIn := LT × ℕ × ℕ × ℕ × Bool × Row × ℕ

def sendEntry (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (a : SDIn) (x : ℕ) :
    List Bool :=
  if x = a.1.2.2.2.2.1 then directCodeT (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1)
  else (a.2.2.2.2.2.1.getD x none).elim sendNil (fun w =>
    if (pd (dlT a.1, ctxCodeT (a.1, a.2.1, a.2.2.1, a.2.2.2.1), x, w)).isSome then w else sendNil)

def sendTabEntry (e : ℕ × ℕ) : List Bool :=
  sendC ++ ([false, false, false] ++ frame (Nat.bits e.1)) ++ ([false, false, true] ++ frame (Nat.bits e.2))

def sendFwd (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (a : SDIn) : List Bool :=
  sendC ++ sendListCode ((List.range a.1.1).map (sendEntry pd a)) ++
    sendListCode (a.1.2.2.2.2.2.2.1.map sendTabEntry)

def sdF (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (a : SDIn) :
    List (Option (List Bool)) :=
  if a.2.2.2.2.2.2 = 0 then
    List.replicate a.1.1 (some (directCodeT (a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1)))
  else List.replicate a.1.1 (some (sendFwd pd a))

theorem send_dl_le_fl (I : LocalInit) : directLimit I ≤ forwardLimit I := by
  unfold forwardLimit
  calc directLimit I ≤ directLimit I + 64 * (I.κ + 1) := Nat.le_add_right _ _
    _ ≤ (I.n + 1) * (directLimit I + 64 * (I.κ + 1)) := Nat.le_mul_of_pos_left _ (by omega)

theorem send_entry_eq (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool))
    (hpd : ParseDirectSpec pd) (I : LocalInit) (proto phase call : ℕ) (b : Bool) (c0 : Row)
    (v : View) (r0 s : ℕ) (hrel : RowRel I c0 (v.getD r0 [])) (x : ℕ) (hx : x < I.n) :
    encMsg (Expr.eval I.ownKey v
      (if x = I.self then directExpr (callCtx I proto phase call) I.self I.ownKey b
       else if (directRec I (callCtx I proto phase call) b (v.getD r0 []) x).isSome then
         Expr.recv r0 x else Expr.nil)) =
    sendEntry pd (liT I, proto, phase, call, b, c0, s) x := by
  unfold sendEntry
  by_cases hs : x = I.self
  · rw [if_pos hs, if_pos (show x = (liT I).2.2.2.2.1 from hs), send_eval_direct]; rfl
  · rw [if_neg hs, if_neg (show ¬ x = (liT I).2.2.2.2.1 from hs)]
    simp only
    rw [hrel x hx]
    unfold directRec
    rw [if_neg hs]
    cases hm : (v.getD r0 []).getD x none with
    | none => rfl
    | some m =>
      simp only [Option.map_some, Option.elim_some]
      have hpd' := hpd (directLimit I) (callCtx I proto phase call) x m (forwardLimit I + 1)
        (by have := send_dl_le_fl I; omega)
      have e1 : dlT (liT I) = directLimit I := rfl
      have e2 : ctxCodeT (liT I, proto, phase, call) = encMsg (callCtx I proto phase call) := rfl
      rw [e1, e2, show packetPrefix I m = (encMsg m).take (forwardLimit I + 1) from rfl, hpd']
      by_cases hp : (parseDirect (directLimit I) (callCtx I proto phase call) x m).isSome
      · rw [if_pos hp, if_pos hp]
        have hsz : (encMsg m).length ≤ directLimit I := by
          unfold parseDirect at hp
          by_contra hc; rw [if_neg hc] at hp; simp at hp
        simp only [Expr.eval, hm, Option.getD_some]
        rw [List.take_of_length_le (by have := send_dl_le_fl I; omega)]
      · rw [if_neg hp, if_neg hp]; rfl

theorem send_spec (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool))
    (hpd : ParseDirectSpec pd) : SendSpec (sdF pd) := by
  intro I proto phase call b c0 v r0 s hs hrel
  unfold sdF confirmSend
  by_cases h0 : s = 0
  · rw [if_pos h0, if_pos h0]
    simp only [List.map_replicate, Option.map_some]
    rw [send_eval_direct]; rfl
  · rw [if_neg h0, if_neg h0]
    simp only [List.map_replicate, Option.map_some]
    congr 2
    unfold sendFwd
    simp only [Expr.eval]
    rw [encMsg, send_eval_listExpr, send_eval_listExpr, send_enc_listMsg, send_enc_listMsg]
    simp only [List.map_map, List.append_assoc]
    congr 2
    · show sendListCode _ = sendListCode _
      congr 1
      apply List.map_congr_left
      intro x hx
      exact (send_entry_eq pd hpd I proto phase call b c0 v r0 s hrel x (List.mem_range.1 hx)).symm

section PT
open Turing.MultiTapeTM.ComputableTidilyInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

@[fun_prop] theorem send_frame_pt' {w : γ → List Bool} (hw : ComputableTidilyInPolyTime w encIn encBits) :
    ComputableTidilyInPolyTime (fun a => frame (w a)) encIn encBits :=
  (bitsFrame encBits).comp hw

@[fun_prop] theorem send_bitsB_pt' {x : γ → ℕ}
    (hx : ComputableTidilyInPolyTime x encIn Turing.MultiTapeTM.encNat) :
    ComputableTidilyInPolyTime (fun a => Nat.bits (x a)) encIn encBits :=
  natBits.comp hx

attribute [local irreducible] directCodeT in
@[fun_prop] theorem send_dc_pt' {lt : γ → LT} {p1 p2 p3 : γ → ℕ} {b : γ → Bool}
    (hlt : ComputableTidilyInPolyTime lt encIn encLT)
    (h1 : ComputableTidilyInPolyTime p1 encIn Turing.MultiTapeTM.encUnary)
    (h2 : ComputableTidilyInPolyTime p2 encIn Turing.MultiTapeTM.encUnary)
    (h3 : ComputableTidilyInPolyTime p3 encIn Turing.MultiTapeTM.encUnary)
    (hb : ComputableTidilyInPolyTime b encIn encBool) :
    ComputableTidilyInPolyTime (fun a => directCodeT (lt a, p1 a, p2 a, p3 a, b a)) encIn encBits := by
  have h := directCodeT_poly.comp' (hlt.prod (h1.prod (h2.prod (h3.prod hb))))
  exact h

attribute [local irreducible] ctxCodeT in
@[fun_prop] theorem send_cc_pt' {lt : γ → LT} {p1 p2 p3 : γ → ℕ}
    (hlt : ComputableTidilyInPolyTime lt encIn encLT)
    (h1 : ComputableTidilyInPolyTime p1 encIn Turing.MultiTapeTM.encUnary)
    (h2 : ComputableTidilyInPolyTime p2 encIn Turing.MultiTapeTM.encUnary)
    (h3 : ComputableTidilyInPolyTime p3 encIn Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => ctxCodeT (lt a, p1 a, p2 a, p3 a)) encIn encBits := by
  have h := ctxCodeT_poly.comp' (hlt.prod (h1.prod (h2.prod h3)))
  exact h

attribute [local irreducible] dlT in
@[fun_prop] theorem send_dl_pt' {lt : γ → LT} (hlt : ComputableTidilyInPolyTime lt encIn encLT) :
    ComputableTidilyInPolyTime (fun a => dlT (lt a)) encIn Turing.MultiTapeTM.encUnary := by
  have h := dlT_poly.comp' hlt
  exact h

theorem send_listCode_pt {l : γ → List (List Bool)}
    (hl : ComputableTidilyInPolyTime l encIn (Turing.MultiTapeTM.encList encBits)) :
    ComputableTidilyInPolyTime (fun a => sendListCode (l a)) encIn encBits := by
  unfold sendListCode sendC sendNil
  have h := flatMapToBitsWithInput (f := fun (_ : γ) (w : List Bool) => [true, false, false] ++ w)
    hl (by fun_prop)
  fun_prop

theorem send_tabEntry_pt : ComputableTidilyInPolyTime sendTabEntry encNN encBits := by
  unfold sendTabEntry sendC
  fun_prop

theorem send_entry_pt (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool))
    (hpdp : ComputableTidilyInPolyTime pd encPDIn encPDOut) :
    ComputableTidilyInPolyTime (fun q : SDIn × ℕ => sendEntry pd q.1 q.2)
      (Turing.MultiTapeTM.encPair encSDIn Turing.MultiTapeTM.encUnary) encBits := by
  unfold sendEntry sendNil
  have hpd' : ComputableTidilyInPolyTime
      (fun q : SDIn × ℕ × List Bool => pd (dlT q.1.1, ctxCodeT (q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2.1), q.2.1, q.2.2))
      (Turing.MultiTapeTM.encPair encSDIn (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBits)) encPDOut := by
    refine hpdp.comp' ?_
    fun_prop
  have hcond : ComputableTidilyInPolyTime (fun q : SDIn × ℕ => decide (q.2 = q.1.1.2.2.2.2.1))
      (Turing.MultiTapeTM.encPair encSDIn Turing.MultiTapeTM.encUnary) encBool :=
    decide_eq' (unary_to_binary.comp (snd _ _)) (by fun_prop)
  refine ite_decide hcond (by fun_prop) ?_
  refine optionElimWithInput (encB := encBits) (by fun_prop) (by fun_prop) ?_
  have hc2 : ComputableTidilyInPolyTime
      (fun p : (SDIn × ℕ) × List Bool => (pd (dlT p.1.1.1, ctxCodeT (p.1.1.1, p.1.1.2.1, p.1.1.2.2.1, p.1.1.2.2.2.1), p.1.2, p.2)).isSome)
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encSDIn Turing.MultiTapeTM.encUnary) encBits) encBool := by
    have hg : ComputableTidilyInPolyTime (fun p : (SDIn × ℕ) × List Bool => (p.1.1, p.1.2, p.2))
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encPair encSDIn Turing.MultiTapeTM.encUnary) encBits)
        (Turing.MultiTapeTM.encPair encSDIn (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBits)) := by
      fun_prop
    exact optionIsSome (hpd'.comp' hg)
  exact cond hc2 (by fun_prop) (by fun_prop)

theorem send_fwd_pt (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool))
    (hpdp : ComputableTidilyInPolyTime pd encPDIn encPDOut) :
    ComputableTidilyInPolyTime (sendFwd pd) encSDIn encBits := by
  unfold sendFwd sendC
  have h1 : ComputableTidilyInPolyTime (fun a : SDIn => (List.range a.1.1).map (sendEntry pd a))
      encSDIn (Turing.MultiTapeTM.encList encBits) :=
    mapWithInput (range.comp (by fun_prop)) (send_entry_pt pd hpdp)
  have h2 : ComputableTidilyInPolyTime (fun a : SDIn => a.1.2.2.2.2.2.2.1.map sendTabEntry)
      encSDIn (Turing.MultiTapeTM.encList encBits) :=
    mapWithInput (f := fun _ e => sendTabEntry e) (by fun_prop) (send_tabEntry_pt.comp' (snd _ _))
  have h3 := send_listCode_pt h1
  have h4 := send_listCode_pt h2
  fun_prop

theorem send_pt (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool))
    (hpdp : ComputableTidilyInPolyTime pd encPDIn encPDOut) :
    ComputableTidilyInPolyTime (sdF pd) encSDIn encSends := by
  unfold sdF
  have hf := send_fwd_pt pd hpdp
  have hc : ComputableTidilyInPolyTime (fun a : SDIn => decide (a.2.2.2.2.2.2 = 0)) encSDIn encBool :=
    decide_eq' (by fun_prop) (const 0)
  refine ite_decide hc ?_ ?_
  · exact replicate (by fun_prop) ((optionSome encBits).comp' (by fun_prop))
  · exact replicate (by fun_prop) ((optionSome encBits).comp' hf)

end PT

theorem sd_exists
    (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) (hpd : ParseDirectSpec pd)
    (hpdp : ComputableTidilyInPolyTime pd encPDIn encPDOut) :
    ∃ sd : LT × ℕ × ℕ × ℕ × Bool × Row × ℕ → List (Option (List Bool)), SendSpec sd ∧
      ComputableTidilyInPolyTime sd encSDIn encSends :=
  ⟨sdF pd, send_spec pd hpd, send_pt pd hpdp⟩

end ShiAuthentication.BA.Poly


