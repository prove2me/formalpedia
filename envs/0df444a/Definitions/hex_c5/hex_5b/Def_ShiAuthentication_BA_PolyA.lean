-- Prove2me | Definitions.hex_c5.hex_5b.Def_ShiAuthentication_BA_PolyA
-- name    : ShiAuthentication_BA_PolyA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:15:32.056504+00:00
-- url     : https://prove2.me/theorems/c55ba74a-e093-5653-9893-bac8a9d2c1bf
-- title:
--   Polynomial local computation of $\Pi_{\mathrm{BA}}$, part A: interface and message codes
-- statement:
--   Shared interface for the proof that the phase-king protocol $\Pi_{\mathrm{BA}}$ (with the fractional matching functional) has polynomial local computation.
--
--   It fixes Complexitylib encodings for a party's initial data (with $n$, $t$, $\kappa$ in unary and identifiers and keys in binary), the decoded form of the bounded-prefix input word `encLocalInput`, and a relation between rows of packet prefixes and rows of received messages. It also gives specifications for the pieces of the local computation: scanning a message code, parsing direct and forwarded records, the matching functional, the output of a $\Pi_{\mathrm{Confirm}}$ call, and the outgoing messages of one step.
--
--   It further defines the bit strings of the call context and of a direct message $(x,vk_x,b,\sigma)$ together with the limits `directLimit` and `forwardLimit`, and proves that these are polynomial-time computable.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, Theorem 4.6 (p. 21), proof p. 22 ("Checking signatures, constructing Γp, and finding a maximum matching require polynomial computation")

import Definitions.hex_2c.hex_42.Def_ShiAuthentication_BA_FracMatch
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_32.hex_31.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Fold
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_5f.hex_13.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Div
import Definitions.hex_95.hex_82.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_EraseDupsBy

set_option autoImplicit false



namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA
open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBool encBits)

abbrev LT := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ) × Option Bool × Option ℕ ×
  Option (List (ℕ × ℕ))

def liT (I : LocalInit) : LT :=
  (I.n, I.t, I.κ, I.session, I.self, I.ownKey, I.table, I.input, I.sender, I.graph)

def ofLT (lt : LT) : LocalInit :=
  { n := lt.1, t := lt.2.1, κ := lt.2.2.1, session := lt.2.2.2.1, self := lt.2.2.2.2.1,
    ownKey := lt.2.2.2.2.2.1, table := lt.2.2.2.2.2.2.1, input := lt.2.2.2.2.2.2.2.1,
    sender := lt.2.2.2.2.2.2.2.2.1, graph := lt.2.2.2.2.2.2.2.2.2 }

theorem ofLT_liT (I : LocalInit) : ofLT (liT I) = I := rfl

abbrev encNN : ℕ × ℕ ↪ List Bool := Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat

abbrev encLT : LT ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
    (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat
      (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList encNN) (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encOption encBool)
        (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encOption Turing.MultiTapeTM.encNat)
          (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encList encNN))))))))))

abbrev Row := List (Option (List Bool))

abbrev encRow : Row ↪ List Bool := Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encOption encBits)

abbrev Rows := List Row

abbrev encRows : Rows ↪ List Bool := Turing.MultiTapeTM.encList encRow

def toD (x : LocalInit × View) : LT × Rows :=
  (liT x.1, (x.2.take (resourceHorizon x.1)).map (fun row =>
    (List.range (resourceChannels x.1)).map (fun j => (row.getD j none).map (packetPrefix x.1))))

abbrev encD : LT × Rows ↪ List Bool := Turing.MultiTapeTM.encPair encLT encRows

def RowRel (I : LocalInit) (c : Row) (r : List (Option Msg)) : Prop :=
  ∀ j < I.n, c.getD j none = (r.getD j none).map (packetPrefix I)

def ScanSpec (sc : List Bool → ℕ) : Prop :=
  (∀ (m : Msg) (rest : List Bool), sc (encMsg m ++ rest) = (encMsg m).length) ∧
  (∀ w : List Bool, sc w ≤ w.length → ∃ m : Msg, w.take (sc w) = encMsg m)

def ParseDirectSpec (pd : ℕ × List Bool × ℕ × List Bool → Option (ℕ × Bool)) : Prop :=
  ∀ (lim : ℕ) (ctx : Msg) (x : ℕ) (m : Msg) (K : ℕ), lim < K →
    pd (lim, encMsg ctx, x, (encMsg m).take K) = parseDirect lim ctx x m

abbrev encPDIn : ℕ × List Bool × ℕ × List Bool ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBits))

abbrev encPDOut : Option (ℕ × Bool) ↪ List Bool :=
  Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat encBool)

def ParseForwardSpec
    (pf : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool → Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ))) :
    Prop :=
  ∀ (n dl fl : ℕ) (ctx : Msg) (j : ℕ) (m : Msg), dl ≤ fl →
    pf (n, dl, fl, encMsg ctx, j, (encMsg m).take (fl + 1)) =
      if (encMsg m).length ≤ fl then parseForwardRaw dl ctx n j m else none

abbrev encPFIn : ℕ × ℕ × ℕ × List Bool × ℕ × List Bool ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair encBits (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBits))))

abbrev encPFOut : Option (List (Option (ℕ × Bool)) × List (ℕ × ℕ)) ↪ List Bool :=
  Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encNat encBool)))
    (Turing.MultiTapeTM.encList encNN))

def MMSpec (mmL : ℕ × List (ℕ × ℕ) → ℕ) : Prop :=
  ∀ (N : ℕ) (l : List (ℕ × ℕ)), (∀ e ∈ l, e.1 < N ∧ e.2 < N) → mmL (N, l) = FracMatch.fracMM l.toFinset

abbrev encMMIn : ℕ × List (ℕ × ℕ) ↪ List Bool :=
  Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))

def ConfirmSpec (cf : LT × ℕ × ℕ × ℕ × Bool × Row × Row → Option Bool) : Prop :=
  ∀ (I : LocalInit) (proto phase call : ℕ) (b : Bool) (c0 c1 : Row) (r0 r1 : List (Option Msg)),
    RowRel I c0 r0 → RowRel I c1 r1 →
    cf (liT I, proto, phase, call, b, c0, c1) =
      Gen.confirmResult FracMatch.fracMM I (callCtx I proto phase call) b r0 r1

abbrev encCFIn : LT × ℕ × ℕ × ℕ × Bool × Row × Row ↪ List Bool :=
  Turing.MultiTapeTM.encPair encLT (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair encBool
    (Turing.MultiTapeTM.encPair encRow encRow)))))

def SendSpec (sd : LT × ℕ × ℕ × ℕ × Bool × Row × ℕ → List (Option (List Bool))) : Prop :=
  ∀ (I : LocalInit) (proto phase call : ℕ) (b : Bool) (c0 : Row) (v : View) (r0 s : ℕ),
    s < 2 → RowRel I c0 (v.getD r0 []) →
    sd (liT I, proto, phase, call, b, c0, s) =
      (confirmSend I (callCtx I proto phase call) b v r0 s).map
        (Option.map (fun e => encMsg (Expr.eval I.ownKey v e)))

abbrev encSDIn : LT × ℕ × ℕ × ℕ × Bool × Row × ℕ ↪ List Bool :=
  Turing.MultiTapeTM.encPair encLT (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary (Turing.MultiTapeTM.encPair encBool
    (Turing.MultiTapeTM.encPair encRow Turing.MultiTapeTM.encUnary)))))

abbrev encSends : List (Option (List Bool)) ↪ List Bool := Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encOption encBits)

end ShiAuthentication.BA.Poly



namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA
open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBool encBits)

def ctxCodeT (p : LT × ℕ × ℕ × ℕ) : List Bool :=
  encMsg (callCtx (ofLT p.1) p.2.1 p.2.2.1 p.2.2.2)

def directCodeT (p : LT × ℕ × ℕ × ℕ × Bool) : List Bool :=
  encMsg (directMsg (callCtx (ofLT p.1) p.2.1 p.2.2.1 p.2.2.2.1) (ofLT p.1).self (ofLT p.1).ownKey
    p.2.2.2.2)

def dlT (lt : LT) : ℕ := directLimit (ofLT lt)

def flT (lt : LT) : ℕ := forwardLimit (ofLT lt)

end ShiAuthentication.BA.Poly

namespace P3Codes

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableTidilyInPolyTime
open ShiAuthentication.BA (Msg)

def codes_F (k : ℕ) : List Bool := frame (Nat.bits k)

theorem codes_encNat (k : ℕ) : ShiAuthentication.BA.encNat k = codes_F k := rfl

theorem codes_F_pt : ComputableTidilyInPolyTime codes_F Turing.MultiTapeTM.encNat encBits := by
  have h : ComputableTidilyInPolyTime (fun a : ℕ => frame (Nat.bits a)) Turing.MultiTapeTM.encNat
      encBits := by simpa using bitsFrame Turing.MultiTapeTM.encNat
  exact h

@[fun_prop]
theorem codes_F_comp {α : Type} {input : α ↪ List Bool} {g : α → ℕ}
    (hg : ComputableTidilyInPolyTime g input Turing.MultiTapeTM.encNat) :
    ComputableTidilyInPolyTime (fun a => codes_F (g a)) input encBits :=
  codes_F_pt.comp hg

@[fun_prop]
theorem codes_F_compU {α : Type} {input : α ↪ List Bool} {g : α → ℕ}
    (hg : ComputableTidilyInPolyTime g input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => codes_F (g a)) input encBits :=
  codes_F_pt.comp (unary_to_binary.comp hg)

def codes_C : List Bool := [true, false, false]
def codes_N : List Bool := [false, true, true]
def codes_n0 : List Bool := [false, false, false]
def codes_k0 : List Bool := [false, false, true]
def codes_s0 : List Bool := [false, true, false]

theorem codes_listMsg (l : List Msg) :
    ShiAuthentication.BA.encMsg (ShiAuthentication.BA.listMsg l) =
      l.flatMap (fun m => codes_C ++ ShiAuthentication.BA.encMsg m) ++ codes_N := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [ShiAuthentication.BA.listMsg, List.foldr_cons] at ih ⊢
    rw [ShiAuthentication.BA.encMsg, ih]
    simp [codes_C]

def codes_senderE (o : Option ℕ) : List Bool :=
  o.elim codes_N (fun x => codes_C ++ (codes_n0 ++ codes_F x) ++ codes_N)

def codes_edgeE (e : ℕ × ℕ) : List Bool :=
  codes_C ++ (codes_C ++ (codes_n0 ++ codes_F e.1) ++ (codes_n0 ++ codes_F e.2))

def codes_graphE (o : Option (List (ℕ × ℕ))) : List Bool :=
  o.elim codes_N (fun es => codes_C ++ (codes_n0 ++ codes_F 1) ++
    (es.flatMap codes_edgeE ++ codes_N))

theorem codes_sender_eq (o : Option ℕ) :
    ShiAuthentication.BA.encMsg (match o with | none => .nil | some x => .cons (.num x) .nil) =
      codes_senderE o := by
  cases o <;> simp [codes_senderE, ShiAuthentication.BA.encMsg, codes_C, codes_N, codes_n0,
    codes_encNat]

theorem codes_graph_eq (o : Option (List (ℕ × ℕ))) :
    ShiAuthentication.BA.encMsg (ShiAuthentication.BA.graphMsg o) = codes_graphE o := by
  cases o with
  | none => rfl
  | some es =>
    simp only [ShiAuthentication.BA.graphMsg, codes_graphE, Option.elim]
    rw [ShiAuthentication.BA.encMsg, codes_listMsg]
    simp [ShiAuthentication.BA.encMsg, codes_encNat, codes_C, codes_N, codes_n0, List.flatMap_map]
    rfl

theorem codes_senderE_pt :
    ComputableTidilyInPolyTime codes_senderE (encOption Turing.MultiTapeTM.encNat) encBits := by
  unfold codes_senderE
  exact optionElimWithInput (value := fun o => o) id' (const _) (by fun_prop)

theorem codes_edgeE_pt : ComputableTidilyInPolyTime codes_edgeE
    (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat) encBits := by
  unfold codes_edgeE; fun_prop

theorem codes_graphE_pt : ComputableTidilyInPolyTime codes_graphE
    (encOption (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) encBits := by
  unfold codes_graphE
  refine optionElimWithInput (value := fun o => o) id' (const _) ?_
  have hfl : ComputableTidilyInPolyTime
      (fun p : Option (List (ℕ × ℕ)) × List (ℕ × ℕ) => p.2.flatMap codes_edgeE)
      (encPair (encOption (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))
        (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat))) encBits :=
    flatMapToBitsWithInput (f := fun _ e => codes_edgeE e) (snd _ _)
      (codes_edgeE_pt.comp (snd _ _))
  fun_prop

@[fun_prop]
theorem codes_senderE_comp {α : Type} {input : α ↪ List Bool} {g : α → Option ℕ}
    (hg : ComputableTidilyInPolyTime g input (encOption Turing.MultiTapeTM.encNat)) :
    ComputableTidilyInPolyTime (fun a => codes_senderE (g a)) input encBits :=
  codes_senderE_pt.comp hg

@[fun_prop]
theorem codes_graphE_comp {α : Type} {input : α ↪ List Bool} {g : α → Option (List (ℕ × ℕ))}
    (hg : ComputableTidilyInPolyTime g input
      (encOption (encList (encPair Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encNat)))) :
    ComputableTidilyInPolyTime (fun a => codes_graphE (g a)) input encBits :=
  codes_graphE_pt.comp hg

open ShiAuthentication.BA.Poly in

def codes_ctxE (p : LT × ℕ × ℕ × ℕ) : List Bool :=
  codes_C ++ (codes_n0 ++ codes_F p.1.2.2.2.1) ++ (codes_C ++ (codes_n0 ++ codes_F p.2.1) ++
    (codes_C ++ codes_senderE p.1.2.2.2.2.2.2.2.2.1 ++ (codes_C ++ (codes_n0 ++ codes_F p.2.2.1) ++
      (codes_C ++ (codes_n0 ++ codes_F p.2.2.2) ++
        (codes_C ++ codes_graphE p.1.2.2.2.2.2.2.2.2.2 ++ codes_N)))))

open ShiAuthentication.BA.Poly in
theorem codes_ctx_eq (p : LT × ℕ × ℕ × ℕ) : ctxCodeT p = codes_ctxE p := by
  obtain ⟨⟨n, t, κ, ses, sf, ok, tab, inp, snd, g⟩, proto, phase, call⟩ := p
  cases snd <;>
  simp [ctxCodeT, codes_ctxE, ShiAuthentication.BA.callCtx, ofLT, codes_listMsg, codes_graph_eq,
    codes_senderE, ShiAuthentication.BA.encMsg, codes_encNat, codes_C, codes_n0, codes_N]

theorem codes_numP {α : Type} {input : α ↪ List Bool} {g : α → ℕ}
    (hg : ComputableTidilyInPolyTime g input Turing.MultiTapeTM.encNat) :
    ComputableTidilyInPolyTime (fun a => codes_n0 ++ codes_F (g a)) input encBits :=
  bitsAppend (const _) (codes_F_comp hg)

theorem codes_numPU {α : Type} {input : α ↪ List Bool} {g : α → ℕ}
    (hg : ComputableTidilyInPolyTime g input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => codes_n0 ++ codes_F (g a)) input encBits :=
  bitsAppend (const _) (codes_F_compU hg)

theorem codes_cat {α : Type} {input : α ↪ List Bool} {g h : α → List Bool}
    (hg : ComputableTidilyInPolyTime g input encBits)
    (hh : ComputableTidilyInPolyTime h input encBits) :
    ComputableTidilyInPolyTime (fun a => codes_C ++ g a ++ h a) input encBits :=
  bitsAppend (bitsAppend (const _) hg) hh

open ShiAuthentication.BA.Poly in
theorem codes_ctxE_pt : ComputableTidilyInPolyTime codes_ctxE
    (encPair encLT (encPair Turing.MultiTapeTM.encUnary
      (encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))) encBits := by
  have h1 := fst encLT (encPair Turing.MultiTapeTM.encUnary
      (encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))
  have h2 := snd encLT (encPair Turing.MultiTapeTM.encUnary
      (encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))
  have hses := h1.snd'.snd'.snd'.fst'
  have hsnd := h1.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'
  have hg := h1.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  have hpr := h2.fst'
  have hph := h2.snd'.fst'
  have hca := h2.snd'.snd'
  unfold codes_ctxE
  exact codes_cat (codes_numP hses) (codes_cat (codes_numPU hpr) (codes_cat (codes_senderE_comp hsnd)
    (codes_cat (codes_numPU hph) (codes_cat (codes_numPU hca)
      (bitsAppend (bitsAppend (const _) (codes_graphE_comp hg)) (const _))))))

def codes_bitE (b : Bool) : List Bool := if b then [true, true, false] else [false]

theorem codes_bit_eq (b : Bool) : codes_F (ShiAuthentication.BA.bitNum b) = codes_bitE b := by
  cases b <;> decide

theorem codes_bitE_comp {α : Type} {input : α ↪ List Bool} {g : α → Bool}
    (hg : ComputableTidilyInPolyTime g input encBool) :
    ComputableTidilyInPolyTime (fun a => codes_bitE (g a)) input encBits := by
  unfold codes_bitE
  exact ite' hg (const _) (const _)

open ShiAuthentication.BA.Poly in

def codes_directE (p : LT × ℕ × ℕ × ℕ × Bool) : List Bool :=
  codes_C ++ (codes_n0 ++ codes_F p.1.2.2.2.2.1) ++ (codes_C ++ (codes_k0 ++ codes_F p.1.2.2.2.2.2.1) ++
    (codes_C ++ (codes_n0 ++ codes_bitE p.2.2.2.2) ++
      (codes_C ++ (codes_s0 ++ codes_F p.1.2.2.2.2.2.1 ++
        (codes_C ++ codes_ctxE (p.1, p.2.1, p.2.2.1, p.2.2.2.1) ++
          (codes_C ++ (codes_n0 ++ codes_F 0) ++ (codes_C ++ (codes_n0 ++ codes_F p.1.2.2.2.2.1) ++
            (codes_C ++ (codes_k0 ++ codes_F p.1.2.2.2.2.2.1) ++
              (codes_C ++ (codes_n0 ++ codes_bitE p.2.2.2.2) ++ codes_N)))))) ++ codes_N)))

open ShiAuthentication.BA.Poly in
theorem codes_direct_eq (p : LT × ℕ × ℕ × ℕ × Bool) : directCodeT p = codes_directE p := by
  obtain ⟨lt, proto, phase, call, b⟩ := p
  have hc := codes_ctx_eq (lt, proto, phase, call)
  simp only [ctxCodeT, ofLT] at hc
  simp [directCodeT, codes_directE, ShiAuthentication.BA.directMsg, ShiAuthentication.BA.payload,
    codes_listMsg, hc, ShiAuthentication.BA.encMsg, codes_encNat, codes_bit_eq, ofLT,
    codes_C, codes_n0, codes_N, codes_k0, codes_s0]

open ShiAuthentication.BA.Poly in
theorem codes_directE_pt : ComputableTidilyInPolyTime codes_directE
    (encPair encLT (encPair Turing.MultiTapeTM.encUnary
      (encPair Turing.MultiTapeTM.encUnary
        (encPair Turing.MultiTapeTM.encUnary encBool)))) encBits := by
  have h1 := fst encLT (encPair Turing.MultiTapeTM.encUnary
      (encPair Turing.MultiTapeTM.encUnary
        (encPair Turing.MultiTapeTM.encUnary encBool)))
  have h2 := snd encLT (encPair Turing.MultiTapeTM.encUnary
      (encPair Turing.MultiTapeTM.encUnary
        (encPair Turing.MultiTapeTM.encUnary encBool)))
  have hx := h1.snd'.snd'.snd'.snd'.fst'
  have hk := h1.snd'.snd'.snd'.snd'.snd'.fst'
  have hb := h2.snd'.snd'.snd'
  have hctx : ComputableTidilyInPolyTime
      (fun p : LT × ℕ × ℕ × ℕ × Bool => codes_ctxE (p.1, p.2.1, p.2.2.1, p.2.2.2.1)) _ encBits :=
    codes_ctxE_pt.comp (h1.prod (h2.fst'.prod (h2.snd'.fst'.prod h2.snd'.snd'.fst')))
  have hkey : ComputableTidilyInPolyTime
      (fun p : LT × ℕ × ℕ × ℕ × Bool => codes_k0 ++ codes_F p.1.2.2.2.2.2.1) _ encBits :=
    bitsAppend (const _) (codes_F_comp hk)
  have hbit : ComputableTidilyInPolyTime
      (fun p : LT × ℕ × ℕ × ℕ × Bool => codes_n0 ++ codes_bitE p.2.2.2.2) _ encBits :=
    bitsAppend (const _) (codes_bitE_comp hb)
  unfold codes_directE
  exact codes_cat (codes_numP hx) (codes_cat hkey (codes_cat hbit
    (codes_cat (bitsAppend (bitsAppend (const _) (codes_F_comp hk))
      (codes_cat hctx (codes_cat (const _) (codes_cat (codes_numP hx) (codes_cat hkey
        (codes_cat hbit (const _))))))) (const _))))

theorem codes_add {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableTidilyInPolyTime f input Turing.MultiTapeTM.encUnary)
    (hg : ComputableTidilyInPolyTime g input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => f a + g a) input Turing.MultiTapeTM.encUnary :=
  unary_add.comp (hf.prod hg)

theorem codes_mul {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableTidilyInPolyTime f input Turing.MultiTapeTM.encUnary)
    (hg : ComputableTidilyInPolyTime g input Turing.MultiTapeTM.encUnary) :
    ComputableTidilyInPolyTime (fun a => f a * g a) input Turing.MultiTapeTM.encUnary :=
  unary_mul.comp (hf.prod hg)

open ShiAuthentication.BA.Poly in
theorem codes_dl_eq (lt : LT) :
    dlT lt = 256 * (lt.2.2.1 + 1) + 4 * (codes_graphE lt.2.2.2.2.2.2.2.2.2).length := by
  simp [dlT, ShiAuthentication.BA.directLimit, codes_graph_eq, ofLT]

open ShiAuthentication.BA.Poly in
theorem codes_dl_pt : ComputableTidilyInPolyTime dlT encLT Turing.MultiTapeTM.encUnary := by
  have hκ : ComputableTidilyInPolyTime (fun lt : LT => lt.2.2.1) encLT
      Turing.MultiTapeTM.encUnary := (snd _ _).snd'.fst'
  have hg : ComputableTidilyInPolyTime (fun lt : LT => lt.2.2.2.2.2.2.2.2.2) encLT _ :=
    (snd _ _).snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'
  have h := codes_add (codes_mul (const 256) (codes_add hκ (const 1)))
    (codes_mul (const 4) (length_bits_comp (codes_graphE_comp hg)))
  have he : dlT = fun lt => 256 * (lt.2.2.1 + 1) + 4 * (codes_graphE lt.2.2.2.2.2.2.2.2.2).length :=
    funext codes_dl_eq
  rw [he]; exact h

open ShiAuthentication.BA.Poly in
theorem codes_fl_pt : ComputableTidilyInPolyTime flT encLT Turing.MultiTapeTM.encUnary := by
  have hn : ComputableTidilyInPolyTime (fun lt : LT => lt.1) encLT
      Turing.MultiTapeTM.encUnary := fst _ _
  have hκ : ComputableTidilyInPolyTime (fun lt : LT => lt.2.2.1) encLT
      Turing.MultiTapeTM.encUnary := (snd _ _).snd'.fst'
  have h := codes_mul (codes_add hn (const 1))
    (codes_add codes_dl_pt (codes_mul (const 64) (codes_add hκ (const 1))))
  have he : flT = fun lt => (lt.1 + 1) * (dlT lt + 64 * (lt.2.2.1 + 1)) := by
    funext lt; simp [flT, dlT, ShiAuthentication.BA.forwardLimit, ofLT]
  rw [he]; exact h

end P3Codes

namespace ShiAuthentication.BA.Poly

open ShiAuthentication.BA
open Turing.MultiTapeTM (ComputableTidilyInPolyTime encBool encBits)

theorem ctxCodeT_poly : ComputableTidilyInPolyTime ctxCodeT
    (Turing.MultiTapeTM.encPair encLT (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary))) encBits := by
  rw [show ctxCodeT = P3Codes.codes_ctxE from funext P3Codes.codes_ctx_eq]
  exact P3Codes.codes_ctxE_pt

theorem directCodeT_poly : ComputableTidilyInPolyTime directCodeT
    (Turing.MultiTapeTM.encPair encLT (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
      (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary
        (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary encBool)))) encBits := by
  rw [show directCodeT = P3Codes.codes_directE from funext P3Codes.codes_direct_eq]
  exact P3Codes.codes_directE_pt

theorem dlT_poly : ComputableTidilyInPolyTime dlT encLT Turing.MultiTapeTM.encUnary :=
  P3Codes.codes_dl_pt

theorem flT_poly : ComputableTidilyInPolyTime flT encLT Turing.MultiTapeTM.encUnary :=
  P3Codes.codes_fl_pt

end ShiAuthentication.BA.Poly


