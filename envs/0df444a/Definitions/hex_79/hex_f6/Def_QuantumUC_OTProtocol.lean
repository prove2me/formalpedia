-- Prove2me | Definitions.hex_79.hex_f6.Def_QuantumUC_OTProtocol
-- name    : QuantumUC_OTProtocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:42.687301+00:00
-- url     : https://prove2.me/theorems/79f6c47c-7110-5be8-b592-9221d41b68fa
-- title:
--   Figure 4 and Definition 21: the protocols $\pi_{QROT}$ and $\pi_{QOT}$ (corrected: Step 10 indices $i=0,1$, $x|_I$)
-- statement:
--   Parameters $n,m,\ell:\mathbb N\to\mathbb N$ and a keyed hash family $F$. Alice (sender, no input), Bob (recipient, bit $c$), $2m$ instances of $F^{B\to A,1}_{COM}$.
--
--   1. Alice chooses $\tilde x^A\in\{0,1\}^m$, $\tilde\theta^A\in\{+,\times\}^m$, sends $|\tilde x^A\rangle_{\tilde\theta^A}$. 2. Bob measures in random bases $\tilde\theta^B$: $\tilde x^B$. 3. Bob commits to every $\tilde\theta^B_i$ and $\tilde x^B_i$ (instances $2i$, $2i+1$). 4. Alice sends a uniform $T\subseteq\{1..m\}$, $|T|=m-n$. 5. Bob opens the commitments for $i\in T$. 6. Alice checks $\tilde x^A_i=\tilde x^B_i$ for $i\in T$ with $\tilde\theta^A_i=\tilde\theta^B_i$, else aborts. 7. $x^A,\theta^A,x^B,\theta^B$: positions in $T$ removed. 8. Alice sends $\theta^A$. 9. Bob sends $(I_0,I_1)$ with $I_c=\{i:\theta^A_i=\theta^B_i\}$, $I_{1-c}$ the rest. 10. Alice chooses uniform $s_0,s_1\in\{0,1\}^{\ell(k)}$ and keys $f_0,f_1$, sends $f_0,f_1,m_i:=s_i\oplus f_i(x^A|_{I_i})$ ($i=0,1$), outputs $(s_0,s_1)$. 11. Bob outputs $m_c\oplus f_c(x^B|_{I_c})$.
--
--   $\pi_{QOT}$ (Definition 21): Alice gets $(v_0,v_1)$, also sends $t_i:=s_i\oplus v_i$, Bob outputs $s\oplus t_c$; Alice has no output.
--
--   Universal hash family (`IsUniversalHash H n ℓ`): outputs of $\ell(k)$ bits on $n(k)$-bit inputs and $\Pr_{key}[f(x)=f(x')]\le2^{-\ell(k)}$ for $x\ne x'$; `IsEfficientHash`: keys and evaluation in polynomial time; `PolyParam f`: $f(k)$ computable from $1^k$ in polynomial time.
--
--   **Formalization Note** Scheduling: Bob starts on his input by sending `start`; commitments and openings are sent one at a time, each acknowledged by Alice and closed by `commitDone`/`openDone`; Alice aborts (silently, for ever) if commitments or openings are missing; after Step 10 she outputs at her next activation and then ignores all messages; out-of-step messages are ignored; Bob accepts Step 10 only with keys of the key length and $m_i,t_i\in\{0,1\}^{\ell(k)}$. Typos corrected: Step 10 "$i=1,2$" is $i=0,1$; Section 1.7 "$x|_I$ … indices $i\in T$" is $i\in I$. The hash input $x|_I$ is padded with zeros to $n(k)$ bits. Correction for $\pi_{QOT}$: Alice does not output $(s_0,s_1)$ (in the proof of Theorem 27 they are consumed by her own program, and $F_{OT}$ gives Alice no output).
-- source:
--   arXiv:0910.2912v1, Figure 4 and Definition 21, p. 23

import Mathlib
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability
import Definitions.hex_26.hex_75.Def_QAlgorithms_ClassicalUnaryInput
import Definitions.hex_8f.hex_ff.Def_QuantumUC_Basic
import Definitions.hex_5b.hex_db.Def_QuantumUC_Network
import Definitions.hex_9f.hex_38.Def_QuantumUC_Security
import Definitions.hex_4f.hex_48.Def_QuantumUC_Program
import Definitions.hex_ad.hex_0d.Def_QuantumUC_Functionalities

set_option autoImplicit false

noncomputable section
open Classical

/-!
# The protocols `π_QROT` and `π_QOT` (Figure 4, Definition 21, p. 23)

Unruh, arXiv:0910.2912v1, Figure 4 and Definition 21. Parameters: `n, m, ℓ : ℕ → ℕ` (functions of
the security parameter `k`), a family `F` of universal hash functions. Parties Alice (sender) and Bob
(recipient, input `c`); `2m` instances of `F^{B→A,1}_COM`.

Figure 4, steps 1-11, with the following readings (all declared in the theorem items):
* **Scheduling** (the figure lists the steps, the model allows one message per activation):
  Bob starts the protocol when he receives his input `c` (a bit) from the environment, by sending
  `start` to Alice; he chooses `θ̃^B` at that moment (choosing it before the qubits arrive does not
  change Step 2). Bob commits to `θ̃^B_i` (instance `2i`) and `x̃^B_i` (instance `2i+1`) one instance
  at a time; Alice answers every `committed` with `ack`, and Bob ends the commit phase with
  `commitDone` (Step 3). Openings (Step 5) likewise, ended by `openDone`. Alice aborts if not all
  `2m` commitments, or not all openings for `i ∈ T`, have arrived. After Step 10 Alice sends her
  message to Bob; she outputs `(s₀, s₁)` to the environment at her next activation (whoever sends
  it) and afterwards ignores every message. Every party ignores messages that do not fit its current
  step (it sends nothing); in particular Bob accepts the Step-10 message only with `f₀, f₁ ∈ F` (keys
  of the key length) and `m₀, m₁` (and `t₀, t₁`) in `{0,1}^{ℓ(k)}`, as in the figure.
* **Step 4**: `T` is uniform among the subsets of `{1,…,m}` of size `m − n` (sent as its
  characteristic string). **Step 6** reads: Alice checks `x̃^A_i = x̃^B_i` for all `i ∈ T` with
  `θ̃^A_i = θ̃^B_i`. **Step 10**: `s₀, s₁` uniform in `{0,1}^{ℓ(k)}`, `f₀, f₁` uniform in `F`
  (a uniform key), and `m_i := s_i ⊕ f_i(x^A|_{I_i})` **for `i = 0, 1`** (printed "`i = 1, 2`":
  typo, Steps 9-11 use `I₀, I₁, f₀, f₁, m₀, m₁`). The hash input `x|_I` (Section 1.7, the
  restriction to the indices in `I`; printed "`i ∈ T`": typo) is padded with zeros to `n` bits.
* **Definition 21** (`π_QOT`): Alice takes as input `(v₀, v₁)` (`ℓ(k)`-bit strings), additionally
  sends `t_i := s_i ⊕ v_i` in Step 10, and Bob outputs `s ⊕ t_c`. Alice of `π_QOT` does not output
  `(s₀, s₁)` (correction: in the proof of Theorem 27, `π_QOT` is `π'_QOT` with `F_ROT` replaced by
  `π_QROT`, and there Alice's random strings are consumed by her own program; `F_OT` gives Alice no
  output). If her input has not arrived at Step 10, she waits for it.
-/

namespace QuantumUC

open QAlgorithms.Complexity (PolyTimeComputable unary)

/-! ### Universal hash families and efficient parameters -/

/-- A keyed family of functions: `eval k key x`, keys of length `keyLen k`. -/
structure HashFamily where
  /-- Key length. -/
  keyLen : ℕ → ℕ
  /-- The function with key `key` at security parameter `k`. -/
  eval : ℕ → Str → Str → Str

/-- `f : ℕ → ℕ` is computable in time polynomial in `k` (from `1^k`, writing `1^{f k}`); in
particular `f(k)` is polynomially bounded. -/
def PolyParam (f : ℕ → ℕ) : Prop :=
  ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ k, g (unary k) = natStr (f k)

/-- `H` is a family of universal hash functions from `inLen k` to `outLen k` bits
(Carter-Wegman universal: for `x ≠ x'`, `Pr_key[f(x) = f(x')] ≤ 2^{-outLen k}`). -/
def IsUniversalHash (H : HashFamily) (inLen outLen : ℕ → ℕ) : Prop :=
  (∀ (k : ℕ) (key x : Str), key.length = H.keyLen k → x.length = inLen k →
      (H.eval k key x).length = outLen k) ∧
  ∀ (k : ℕ) (x x' : Str), x.length = inLen k → x'.length = inLen k → x ≠ x' →
    ((Finset.univ.filter (fun key : Fin (H.keyLen k) → Bool =>
        H.eval k (List.ofFn key) x = H.eval k (List.ofFn key) x')).card : ℝ)
      ≤ 2 ^ (H.keyLen k) / 2 ^ (outLen k)

/-- `H` can be sampled and evaluated in polynomial time (a family of hash functions used by an
efficient protocol). -/
def IsEfficientHash (H : HashFamily) : Prop :=
  PolyParam H.keyLen ∧
  ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ (k : ℕ) (key x : Str), g (tup [unary k, key, x]) = H.eval k key x

/-! ### Bitstring helpers -/

/-- Bit `i` (default `0`). -/
def bitAt (s : Str) (i : ℕ) : Bool := s.getD i false

/-- Remove the positions `i` with `T_i = 1` (Step 7). -/
def removeT (T x : Str) : Str := ((x.zip T).filter (fun p => !p.2)).map Prod.fst

/-- `x|_I` (Section 1.7): the bits of `x` at the positions with `I_i = 1`. -/
def restrictTo (I x : Str) : Str := ((x.zip I).filter (fun p => p.2)).map Prod.fst

/-- Pad with zeros to length `n`. -/
def padTo (n : ℕ) (x : Str) : Str := x ++ List.replicate (n - x.length) false

/-- Bitwise XOR. -/
def xorStr (a b : Str) : Str := List.zipWith (fun x y => x != y) a b

/-- Read a natural number written by `natStr`. -/
def readNat (s : Str) : ℕ := (decodeVia natStr s).getD 0

/-- The identity of the `j`-th commitment instance. -/
def comId (j : ℕ) : Str := tup [kw 15, natStr j]

/-- Protocol message tags. -/
def tagStart : Str := kw 20
/-- Tag of the qubit message (Step 1). -/
def tagQubits : Str := kw 21
/-- Acknowledgement. -/
def tagAck : Str := kw 22
/-- End of the commit phase. -/
def tagCommitDone : Str := kw 23
/-- Step 4 message. -/
def tagT : Str := kw 24
/-- End of the opening phase. -/
def tagOpenDone : Str := kw 25
/-- Step 8 message. -/
def tagTheta : Str := kw 26
/-- Step 9 message. -/
def tagSets : Str := kw 27
/-- Step 10 message. -/
def tagFinal : Str := kw 28

/-- Phase names. -/
def ph (i : ℕ) : Str := kw (40 + i)

/-- A uniformly random subset of `{0,…,m−1}` of size `m − n`, as its characteristic string. -/
def uniformSubset (m n : ℕ) : PMF Str :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map
    (fun σ => List.ofFn (fun i : Fin m => decide ((σ i).val < m - n)))

/-! ### Bob -/

/-- The value Bob commits to in instance `j`: `θ̃^B_{j/2}` (`j` even) or `x̃^B_{j/2}` (`j` odd). -/
def bobCommitVal (θB xB : Str) (j : ℕ) : Str := [bitAt (if j % 2 = 0 then θB else xB) (j / 2)]

/-- The instances Bob opens (Step 5): `2i, 2i+1` for `i ∈ T`. -/
def openList (m : ℕ) (T : Str) : List ℕ :=
  (List.range m).flatMap (fun i => if bitAt T i then [2 * i, 2 * i + 1] else [])

/-- Bob's program (Figure 4; `qot` selects `π_QOT`). State `[phase, c, …]`. -/
def bobStep (n m ℓ : ℕ → ℕ) (H : HashFamily) (qot : Bool) :
    ℕ → List Str → Str → Str → Str → PMF ProgOut := fun k st snd msg' q =>
  match st with
  | [] =>
      if snd = environment ∧ IsBitInput msg' then
        (uniformStr (m k)).map (fun θB => ⟨[ph 0, msg', θB], some (alice, tagStart), []⟩)
      else ret st none
  | [p, c, θB] =>
      if p = ph 0 ∧ snd = alice ∧ msg' = tagQubits then
        let xB := (padTo (m k) q).take (m k)
        if 0 < 2 * m k then
          ret [ph 1, c, θB, xB, natStr 1] (some (comId 0, tup [kwCommit, bobCommitVal θB xB 0]))
        else ret [ph 2, c, θB, xB] (some (alice, tagCommitDone))
      else ret st none
  | [p, c, f₂, f₃, f₄] =>
      if p = ph 1 ∧ snd = alice ∧ msg' = tagAck then
        -- Step 3, commitment number `j = f₄` (`f₂ = θ̃^B`, `f₃ = x̃^B`)
        let θB := f₂
        let xB := f₃
        let j := readNat f₄
        if j < 2 * m k then
          ret [ph 1, c, θB, xB, natStr (j + 1)]
            (some (comId j, tup [kwCommit, bobCommitVal θB xB j]))
        else ret [ph 2, c, θB, xB] (some (alice, tagCommitDone))
      else if p = ph 4 ∧ snd = alice then
        -- Steps 7 and 9 (`f₂ = θ̃^B`, `f₃ = x̃^B`, `f₄ = T`)
        match decodeVia (fun θA : Str => tup [tagTheta, θA]) msg' with
        | some θA =>
            let θB' := removeT f₄ f₂
            let xB' := removeT f₄ f₃
            let Ic : Str := List.ofFn (fun i : Fin (n k) => bitAt θA i.val == bitAt θB' i.val)
            let Inc : Str := Ic.map (fun b => !b)
            let I₀ := if c = [true] then Inc else Ic
            let I₁ := if c = [true] then Ic else Inc
            ret [ph 5, c, xB', I₀, I₁] (some (alice, tup [tagSets, I₀, I₁]))
        | none => ret st none
      else if p = ph 5 ∧ snd = alice then
        -- Step 11 (`f₂ = x^B`, `f₃ = I₀`, `f₄ = I₁`)
        let xB' := f₂
        let Icc := if c = [true] then f₄ else f₃
        match (if qot then
                (decodeVia (fun l : List Str => tup (tagFinal :: l)) msg').bind
                  (fun l => match l with
                    | [key₀, key₁, m₀, m₁, t₀, t₁] => some (key₀, key₁, m₀, m₁, t₀, t₁)
                    | _ => none)
              else
                (decodeVia (fun l : List Str => tup (tagFinal :: l)) msg').bind
                  (fun l => match l with
                    | [key₀, key₁, m₀, m₁] => some (key₀, key₁, m₀, m₁, List.replicate (ℓ k) false,
                        List.replicate (ℓ k) false)
                    | _ => none)) with
        | some (key₀, key₁, m₀, m₁, t₀, t₁) =>
          -- Bob accepts only `f_i ∈ F` (keys of length `keyLen k`) and `m_i, t_i ∈ {0,1}^{ℓ(k)}`
          if key₀.length = H.keyLen k ∧ key₁.length = H.keyLen k ∧ m₀.length = ℓ k ∧
              m₁.length = ℓ k ∧ t₀.length = ℓ k ∧ t₁.length = ℓ k then
            let keyc := if c = [true] then key₁ else key₀
            let mc := if c = [true] then m₁ else m₀
            let s := xorStr mc (H.eval k keyc (padTo (n k) (restrictTo Icc xB')))
            let out := if qot then xorStr s (if c = [true] then t₁ else t₀) else s
            ret [ph 6] (some (environment, out))
          else ret st none
        | none => ret st none
      else ret st none
  | [p, c, θB, xB] =>
      if p = ph 2 ∧ snd = alice then
        -- Step 5 starts after `T` (Step 4)
        match decodeVia (fun T : Str => tup [tagT, T]) msg' with
        | some T =>
            match openList (m k) T with
            | j₀ :: _ => ret [ph 3, c, θB, xB, T, natStr 1] (some (comId j₀, kwOpen))
            | [] => ret [ph 4, c, θB, xB, T] (some (alice, tagOpenDone))
        | none => ret st none
      else ret st none
  | [p, c, θB, xB, T, idx] =>
      if p = ph 3 ∧ snd = alice ∧ msg' = tagAck then
        -- Step 5, next opening
        match (openList (m k) T)[readNat idx]? with
        | some j => ret [ph 3, c, θB, xB, T, natStr (readNat idx + 1)] (some (comId j, kwOpen))
        | none => ret [ph 4, c, θB, xB, T] (some (alice, tagOpenDone))
      else ret st none
  | _ => ret st none

/-- Bob's basis choice is applied to the incoming quantum message while he waits for it (Step 2:
measuring in the bases `θ̃^B` = basis change, then the computational-basis measurement of `progOp`). -/
def bobSel (s : Str) : Option Str :=
  match decState s with
  | [p, _, θB] => if p = ph 0 then some θB else none
  | _ => none

/-- Bob's machine. -/
def bobOp (n m ℓ : ℕ → ℕ) (H : HashFamily) (qot : Bool) : MachineOp := fun k ρ =>
  progOp bob (bobStep n m ℓ H qot) k (conjBy (hadU bobSel) ρ)

/-! ### Alice -/

/-- Alice's Step 10: choose `s₀, s₁, f₀, f₁`, send `(f₀, f₁, m₀, m₁)` (and `t₀, t₁` for `π_QOT`). -/
def aliceStep10 (n ℓ : ℕ → ℕ) (H : HashFamily) (qot : Bool) (k : ℕ) (vin xA I₀ I₁ : Str) :
    PMF ProgOut :=
  (uniformStr (ℓ k)).bind fun s₀ => (uniformStr (ℓ k)).bind fun s₁ =>
  (uniformStr (H.keyLen k)).bind fun key₀ => (uniformStr (H.keyLen k)).map fun key₁ =>
    let m₀ := xorStr s₀ (H.eval k key₀ (padTo (n k) (restrictTo I₀ xA)))
    let m₁ := xorStr s₁ (H.eval k key₁ (padTo (n k) (restrictTo I₁ xA)))
    if qot then
      match untup vin with
      | some [v₀, v₁] =>
          ⟨[ph 9], some (bob, tup [tagFinal, key₀, key₁, m₀, m₁, xorStr s₀ v₀, xorStr s₁ v₁]), []⟩
      | _ => ⟨[ph 9], none, []⟩
    else ⟨[ph 8, tup [s₀, s₁]], some (bob, tup [tagFinal, key₀, key₁, m₀, m₁]), []⟩

/-- Alice's program (Figure 4; `qot` selects `π_QOT`). State
`[phase, input, x̃^A, θ̃^A, committed flags, T, opened values]` during Steps 1-6. -/
def aliceStep (n m ℓ : ℕ → ℕ) (H : HashFamily) (qot : Bool) :
    ℕ → List Str → Str → Str → Str → PMF ProgOut := fun k st snd msg' _ =>
  -- `π_QOT`: Alice's input `(v₀, v₁)` is stored whenever it arrives (first valid input).
  let isInput := qot ∧ snd = environment ∧ IsPairInput (ℓ k) msg'
  match st with
  | [] =>
      if isInput then ret [ph 10, msg'] none
      else if snd = bob ∧ msg' = tagStart then
        (uniformStr (m k)).bind fun xA => (uniformStr (m k)).map fun θA =>
          ⟨[ph 0, [], xA, θA, List.replicate (2 * m k) false, [], tup (List.replicate (2 * m k) [])],
            some (bob, tagQubits), xA⟩
      else ret st none
  | [p, v] =>
      -- input received before the start (`π_QOT`)
      if p = ph 10 ∧ snd = bob ∧ msg' = tagStart then
        (uniformStr (m k)).bind fun xA => (uniformStr (m k)).map fun θA =>
          ⟨[ph 0, v, xA, θA, List.replicate (2 * m k) false, [], tup (List.replicate (2 * m k) [])],
            some (bob, tagQubits), xA⟩
      else if p = ph 8 then
        -- `π_QROT`: output `(s₀, s₁)` at the next activation, then ignore everything
        ret [ph 9] (some (environment, v))
      else ret st none
  | [p, v, xA, θA, cf, T, opened] =>
      if (p = ph 0 ∨ p = ph 1) ∧ isInput ∧ v = [] then ret [p, msg', xA, θA, cf, T, opened] none
      else if p = ph 0 ∨ p = ph 1 then
        -- Step 3: commitments; Step 4 after `commitDone`
        if ∃ j < 2 * m k, snd = comId j ∧ msg' = kwCommitted then
          let j := readNat ((untup snd).getD [] |>.getD 1 [])
          ret [ph 1, v, xA, θA, cf.set j true, T, opened] (some (bob, tagAck))
        else if snd = bob ∧ msg' = tagCommitDone then
          if ∀ j < 2 * m k, bitAt cf j = true then
            (uniformSubset (m k) (n k)).map fun T' =>
              ⟨[ph 2, v, xA, θA, cf, T', opened], some (bob, tup [tagT, T']), []⟩
          else ret [ph 7] none
        else ret st none
      else if p = ph 2 then
        if isInput ∧ v = [] then ret [p, msg', xA, θA, cf, T, opened] none
        -- Step 5: openings; Step 6 after `openDone`
        else if ∃ j < 2 * m k, ∃ x : Str, snd = comId j ∧ msg' = tup [kwOpen, x] then
          let j := readNat ((untup snd).getD [] |>.getD 1 [])
          let x := ((untup msg').getD [] |>.getD 1 [])
          let ol := (untup opened).getD []
          ret [ph 2, v, xA, θA, cf, T, tup (ol.set j (true :: x))] (some (bob, tagAck))
        else if snd = bob ∧ msg' = tagOpenDone then
          let ol := (untup opened).getD []
          let val := fun j : ℕ => bitAt (ol.getD j []) 1
          if (∀ i < m k, bitAt T i = true → ol.getD (2 * i) [] ≠ [] ∧ ol.getD (2 * i + 1) [] ≠ []) ∧
             (∀ i < m k, bitAt T i = true → bitAt θA i = val (2 * i) → bitAt xA i = val (2 * i + 1))
          then
            -- Steps 7 and 8
            ret [ph 3, v, removeT T xA] (some (bob, tup [tagTheta, removeT T θA]))
          else ret [ph 7] none
        else ret st none
      else ret st none
  | [p, v, xA'] =>
      if p = ph 3 ∧ isInput ∧ v = [] then ret [p, msg', xA'] none
      else if p = ph 3 ∧ snd = bob then
        match decodeVia (fun l : List Str => tup (tagSets :: l)) msg' with
        | some [I₀, I₁] =>
            if qot ∧ v = [] then ret [ph 4, v, xA', I₀, I₁] none
            else aliceStep10 n ℓ H qot k v xA' I₀ I₁
        | _ => ret st none
      else ret st none
  | [p, _, xA', I₀, I₁] =>
      -- `π_QOT`: waiting for the input before Step 10
      if p = ph 4 ∧ isInput then aliceStep10 n ℓ H qot k msg' xA' I₀ I₁
      else ret st none
  | _ => ret st none

/-- After Step 1 Alice's qubits `x̃^A` are turned into the BB84 state `|x̃^A⟩_{θ̃^A}`. -/
def aliceSel (s : Str) : Option Str :=
  match decState s with
  | [p, _, _, θA, _, _, _] => if p = ph 0 then some θA else none
  | _ => none

/-- Alice's machine. -/
def aliceOp (n m ℓ : ℕ → ℕ) (H : HashFamily) (qot : Bool) : MachineOp := fun k ρ =>
  conjBy (hadU aliceSel) (progOp alice (aliceStep n m ℓ H qot) k ρ)

/-! ### The protocols -/

/-- The `j`-th commitment instance `F^{B→A,1}_COM` (present for `j < 2m(k)`). -/
def comInstOp (m : ℕ → ℕ) (j : ℕ) : MachineOp := fun k ρ =>
  if j < 2 * m k then fcomOp (comId j) alice bob (fun _ => 1) k ρ else silentOp k ρ

/-- The protocol of Figure 4 (`qot = false`: `π_QROT`; `qot = true`: `π_QOT`, Definition 21). -/
def otProto (n m ℓ : ℕ → ℕ) (H : HashFamily) (qot : Bool) : Protocol where
  mach := fun id =>
    if id = alice then some (aliceOp n m ℓ H qot)
    else if id = bob then some (bobOp n m ℓ H qot)
    else if ∃ j : ℕ, id = comId j then some (comInstOp m (readNat ((untup id).getD [] |>.getD 1 [])))
    else none
  parties := {alice, bob}

/-- **`π_QROT`** (Figure 4). -/
def piQROT (n m ℓ : ℕ → ℕ) (H : HashFamily) : Protocol := otProto n m ℓ H false

/-- **`π_QOT`** (Definition 21). -/
def piQOT (n m ℓ : ℕ → ℕ) (H : HashFamily) : Protocol := otProto n m ℓ H true

end QuantumUC


