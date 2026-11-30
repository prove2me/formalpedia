-- Prove2me | Definitions.hex_15.hex_28.Def_ShiAuthentication_BA_Generic
-- name    : ShiAuthentication_BA_Generic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:49:24.287124+00:00
-- url     : https://prove2.me/theorems/15282654-761f-5130-a28c-cfe4fa5971e3
-- title:
--   Protocols 1–3 with a pluggable matching-number functional
-- statement:
--   This file restates Protocols 1–3 of the source ($\Pi_{\mathrm{Confirm}}$, $\Pi_{\mathrm{GBA}}$ and the phase-king protocol $\Pi_{\mathrm{BA}}$) with the matching number in the output rule of $\Pi_{\mathrm{Confirm}}$ replaced by an arbitrary functional $\mathrm{mm}$ on finite edge sets $E\subseteq\mathbb N\times\mathbb N$.
--
--   At the end of a call of $\Pi_{\mathrm{Confirm}}$ a party $p$ with input $b$ outputs
--   $$
--   \begin{cases} b, & |\mathrm{Supp}_p| - \mathrm{mm}(\Gamma_p) \ge n-t,\\ \bot, & \text{otherwise,}\end{cases}
--   $$
--   where $\mathrm{Supp}_p$ and the conflict graph $\Gamma_p$ are exactly as in Protocol 1. Everything else (messages, schedule, call identifiers, grades, king rounds) is unchanged. With $\mathrm{mm}=\nu$ (maximum matching size) these are literally the protocols `PiConfirm`, `PiGBA`, `PiBA` of the mission.
--
--   The predicate $\mathrm{MatchBound}(\mathrm{mm})$ states $\nu(E)\le \mathrm{mm}(E)\le\tau(E)$ in the following form:
--
--   1. $\mathrm{mm}(E)\le |C|$ for every vertex cover $C$ of $E$;
--   2. $|M|\le \mathrm{mm}(E)$ for every matching $M\subseteq E$.
--
--   The proofs of Lemma 4.4 (validity uses the cover $\mathrm{Supp}_p\cap F$, weak consistency uses a matching of the honest–faulty conflicts and Kőnig's theorem), Lemma 4.5 and Theorem 4.6 use only these two inequalities. The bounds hold for $\mathrm{mm}=\nu$, but also for computationally simpler choices, e.g. half the matching number of the bipartite double cover of $E$ (the fractional matching number).
--
--   **Formalization Note** Parties are natural numbers below $n$; edge sets are finsets of pairs.
-- source:
--   Shi, The Authentication Complexity of Byzantine Consensus, STOC 2027 submission #203, Protocol 1 (p. 19), Protocol 2 (p. 20), Protocol 3 (p. 21); output rule of Protocol 1 with nu replaced by a functional between the matching number and the vertex-cover number

import Definitions.hex_66.hex_fa.Def_ShiAuthentication_BA_Cost

set_option autoImplicit false

namespace ShiAuthentication.BA.Gen

open ShiAuthentication.BA

/-! # Protocols 1–3 with a pluggable matching-number functional

Identical to `Π_Confirm`, `Π_GBA`, `Π_BA` (Shi, STOC 2027 #203, Protocols 1–3, pp. 19–21), except
that the maximum matching size `ν(Γ_p)` in the output rule of `Π_Confirm` is replaced by an
arbitrary functional `mm` on edge sets. With `mm = maxMatching` these are literally the original
protocols. The correctness proof (Lemmas 4.4–4.5, Theorem 4.6) only uses that `mm` lies between the
matching number and the vertex-cover number (`MatchBound`). -/

/-- `ν(E) ≤ mm(E) ≤ τ(E)`: `mm` is bounded above by the size of every vertex cover and bounded
below by the size of every matching contained in `E`. -/
def MatchBound (mm : Finset (ℕ × ℕ) → ℕ) : Prop :=
  (∀ (E : Finset (ℕ × ℕ)) (C : Finset ℕ), (∀ e ∈ E, e.1 ∈ C ∨ e.2 ∈ C) → mm E ≤ C.card) ∧
  (∀ E M : Finset (ℕ × ℕ), M ⊆ E → IsMatchingSet M → M.card ≤ mm E)

/-- Output rule of `Π_Confirm` with `ν` replaced by `mm`. -/
def confirmResult (mm : Finset (ℕ × ℕ) → ℕ) (I : LocalInit) (ctx : Msg) (b : Bool)
    (rcv0 rcv1 : List (Option Msg)) : Option Bool :=
  if I.n + mm (confirmConflicts I ctx b rcv0 rcv1) ≤
      (confirmSupp I ctx b rcv0 rcv1).card + I.t then some b else none

/-- `Π_Confirm` as a standalone two-round protocol (call identifier `(0,0,0)`). -/
def PiConfirm (mm : Finset (ℕ × ℕ) → ℕ) : Protocol (Option Bool) where
  send I v :=
    let b := I.input.getD false
    if v.length < 2 then confirmSend I (callCtx I 0 0 0) b v 0 v.length else []
  decide I v :=
    if 2 ≤ v.length then
      some (confirmResult mm I (callCtx I 0 0 0) (I.input.getD false) (v.getD 0 []) (v.getD 1 []))
    else none

/-- First call of `Π_GBA`. -/
def gbaFirst (mm : Finset (ℕ × ℕ) → ℕ) (I : LocalInit) (proto phase : ℕ) (x : Bool) (v : View)
    (r0 : ℕ) : Bool × Bool :=
  let o := confirmResult mm I (callCtx I proto phase 0) x (v.getD r0 []) (v.getD (r0 + 1) [])
  (o.getD false, decide (o = some false))

/-- Result `(c_p, g_p)` of `Π_GBA`. -/
def gbaResult (mm : Finset (ℕ × ℕ) → ℕ) (I : LocalInit) (proto phase : ℕ) (x : Bool) (v : View)
    (r0 : ℕ) : Bool × Bool :=
  let f := gbaFirst mm I proto phase x v r0
  let o := confirmResult mm I (callCtx I proto phase 1) f.1 (v.getD (r0 + 2) []) (v.getD (r0 + 3) [])
  (o.getD true, f.2 || decide (o = some true))

/-- Sends of `Π_GBA` in its round `s ∈ {0,1,2,3}`. -/
def gbaSend (mm : Finset (ℕ × ℕ) → ℕ) (I : LocalInit) (proto phase : ℕ) (x : Bool) (v : View)
    (r0 s : ℕ) : List (Option Expr) :=
  if s < 2 then confirmSend I (callCtx I proto phase 0) x v r0 s
  else if s < 4 then
    confirmSend I (callCtx I proto phase 1) (gbaFirst mm I proto phase x v r0).1 v (r0 + 2) (s - 2)
  else []

/-- `Π_GBA` as a standalone four-round protocol. -/
def PiGBA (mm : Finset (ℕ × ℕ) → ℕ) : Protocol (Bool × Bool) where
  send I v := if v.length < 4 then gbaSend mm I 1 0 (I.input.getD false) v 0 v.length else []
  decide I v := if 4 ≤ v.length then some (gbaResult mm I 1 0 (I.input.getD false) v 0) else none

/-- Current bit of `Π_BA` at the start of phase `j`. -/
def baBit (mm : Finset (ℕ × ℕ) → ℕ) (I : LocalInit) (v : View) : ℕ → Bool
  | 0 => I.input.getD false
  | j + 1 =>
      let cg := gbaResult mm I 2 j (baBit mm I v j) v (5 * j)
      if cg.2 then cg.1
      else if I.self = j then cg.1
      else kingBit ((v.getD (5 * j + 4) []).getD j none)

/-- `Π_BA` (Protocol 3) with `ν` replaced by `mm`. -/
def PiBA (mm : Finset (ℕ × ℕ) → ℕ) : Protocol Bool where
  send I v :=
    if v.length < 5 * (I.t + 1) then
      let j := v.length / 5
      let s := v.length % 5
      let x := baBit mm I v j
      if s < 4 then gbaSend mm I 2 j x v (5 * j) s
      else if I.self = j then
        List.replicate I.n (some (Expr.num (bitNum (gbaResult mm I 2 j x v (5 * j)).1)))
      else []
    else []
  decide I v := if 5 * (I.t + 1) ≤ v.length then some (baBit mm I v (I.t + 1)) else none

end ShiAuthentication.BA.Gen


