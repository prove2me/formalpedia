-- Prove2me | Definitions.hex_79.hex_3f.Def_CityYao
-- name    : CityYao
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T22:23:37.613591+00:00
-- url     : https://prove2.me/theorems/793fcb7c-8e10-5b07-808f-d5672d74e00b
-- title:
--   Yao's garbled circuits: circuits, point-and-permute and free-XOR garbling, simulator, hybrids, OT-hybrid 2PC
-- statement:
--   Definitions for Yao's garbled circuits in concrete security. A circuit has $n$ input wires and $G$ binary gates (wires $0,\dots,n+G-1$; gate $g$ reads wires $a_g,b_g$ and writes wire $n+g$; well-formed means $a_g,b_g<n+g$). Labels are pairs (key in $\{0,1\}^\kappa$, colour bit), XORed bitwise. A PRF $F$ maps a key and a tweak $(g,c_a,c_b,\text{side})$ to a label; `advPRF` compares the full table $F(k,\cdot)$ for uniform $k$ with a uniform table. `garble` is Yao's garbling with point-and-permute: wire $w$ has keys $K_w^0,K_w^1$ and permute bit $p_w$, the label of value $b$ is $(K_w^b,p_w\oplus b)$, and row $(c_a,c_b)$ of gate $g$ is $F(K_a^{v_a},(g,c_a,c_b,0))\oplus F(K_b^{v_b},(g,c_a,c_b,1))\oplus\mathrm{label}_{n+g}(\mathrm{op}_g(v_a,v_b))$ with $v_a=c_a\oplus p_a$, $v_b=c_b\oplus p_b$. `garbleFX` is free-XOR garbling (global offset $\Delta$, XOR gates without tables). `sim` simulates a garbled circuit from the circuit and its output only. `hyb` are the hybrids of the Lindell–Pinkas proof and `privRed` the fixed PRF reduction. The last section defines Yao's semi-honest two-party protocol in the OT-hybrid model (views, outputs, simulators).
-- source:
--   Lindell–Pinkas, A Proof of Security of Yao's Protocol for Two-Party Computation, J. Cryptology 22 (2009), https://eprint.iacr.org/2004/175; Bellare–Hoang–Rogaway, Foundations of Garbled Circuits, CCS 2012, https://eprint.iacr.org/2012/265; Kolesnikov–Schneider, Improved Garbled Circuit: Free XOR Gates and Applications, ICALP 2008, https://doi.org/10.1007/978-3-540-70583-3_40; Beaver–Micali–Rogaway, The Round Complexity of Secure Protocols, STOC 1990 (point-and-permute)

import Mathlib

/-!
# Yao's garbled circuits: point-and-permute, free-XOR, simulation privacy, semi-honest 2PC

* **Circuits.** A circuit `C : Circuit n G m` has `n` input wires and `G` binary gates. Wires are
  `Fin (n + G)`: wire `j < n` is input `j`, wire `n + g` is the output of gate `g`. Gate `g`
  reads wires `C.ia g`, `C.ib g` (possibly equal) and applies `C.op g : Bool → Bool → Bool`;
  `C.out : Fin m → Fin (n + G)` names the output wires. `C.WF` says every gate reads only
  earlier wires (topological order).
* **Labels.** A label is a pair `(k, c)` of a key `k ∈ {0,1}^κ` and a colour (permute) bit `c`.
  `lx` is bitwise XOR on labels.
* **PRF.** `F : {0,1}^κ → Tw G → Lab κ` is keyed by a label key; tweaks `Tw G` are
  `(gate, colour_a, colour_b, side)`. Its security is the advantage `advPRF` of a distinguisher
  given the whole table `F k` (uniform key `k`) versus a uniformly random table.
* **Yao with point-and-permute** (`garble`). Coins: two keys `K w false`, `K w true` and a permute
  bit `p w` per wire. The label of value `b` on wire `w` is `(K w b, p w ⊕ b)`. The row of gate
  `g` at colours `(ca, cb)` encrypts the output label for the input values `va = ca ⊕ p a`,
  `vb = cb ⊕ p b` under the double-key pad `F (K a va) (g,ca,cb,0) ⊕ F (K b vb) (g,ca,cb,1)`.
  The encoding of `x` is the input labels for `x`; the decoding information is the permute bits
  of the output wires.
* **Free-XOR** (`garbleFX`). A global offset `Δ` with label offset `(Δ, 1)`: the label of value
  `1` is the label of value `0` XOR `(Δ, 1)`; XOR gates have no table and output label `0` equal
  to the XOR of the input labels `0`; other gates are garbled with point-and-permute.
* **Privacy** (simulation-based, side information = the circuit itself). `sim` gets `C` and
  `y = C(x)` only. `advPriv` compares `(tables, encoded input, decoding info)` from `garble` with
  the output of `sim`.
* **Fixed reduction.** `privRed F C x D i` is the PRF distinguisher for wire `i` of the hybrid
  argument (Lindell–Pinkas style): it samples all garbling coins and fresh rows itself, uses its
  oracle in place of `F` keyed by the inactive key of wire `i`, and replaces every row that is
  encrypted under the inactive key of a wire `< i` by a fresh uniform label. `hyb` is the
  corresponding hybrid experiment.
* **2PC** (semi-honest, OT-hybrid model). Party 1 (garbler, input `x₁`) sends the tables, its own
  input labels and the decoding information; for each input bit of party 2 (evaluator, input
  `x₂`) an ideal OT delivers the label of that bit; party 2 evaluates, decodes `y` and sends it
  to party 1. Both output `y`.

Distinguishers have finite nonempty coin sets and are otherwise unbounded; all bounds are exact.
All randomness is uniform over finite types.
-/

namespace CityYao

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- A distinguisher for values of type `α`, with finite nonempty coins `Ω`. -/
structure Dist (α : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → α → Bool

attribute [instance] Dist.fintypeΩ Dist.nonemptyΩ

/-! ## Circuits -/

/-- A Boolean circuit with `n` inputs, `G` binary gates and `m` outputs. -/
structure Circuit (n G m : ℕ) where
  ia : Fin G → Fin (n + G)
  ib : Fin G → Fin (n + G)
  op : Fin G → Bool → Bool → Bool
  out : Fin m → Fin (n + G)

variable {n G m κ : ℕ}

/-- Gates read only earlier wires: both inputs of gate `g` are `< n + g`. -/
def Circuit.WF (C : Circuit n G m) : Prop :=
  ∀ g : Fin G, (C.ia g).val < n + g.val ∧ (C.ib g).val < n + g.val

/-- The wire carrying input `j`. -/
def inw (j : Fin n) : Fin (n + G) := Fin.castAdd G j

/-- The output wire of gate `g`. -/
def gw (g : Fin G) : Fin (n + G) := Fin.natAdd n g

/-- The gate whose output is wire `w` (for a non-input wire). -/
def gOf (w : Fin (n + G)) (h : ¬ w.val < n) : Fin G := ⟨w.val - n, by omega⟩

/-- The value on wire `w` when the circuit is run on `x`. (The guards `< w` hold for
well-formed circuits.) -/
def wv (C : Circuit n G m) (x : Fin n → Bool) (w : Fin (n + G)) : Bool :=
  if h : w.val < n then x ⟨w.val, h⟩ else
    C.op (gOf w h)
      (if _h1 : (C.ia (gOf w h)).val < w.val then wv C x (C.ia (gOf w h)) else false)
      (if _h2 : (C.ib (gOf w h)).val < w.val then wv C x (C.ib (gOf w h)) else false)
termination_by w.val

/-- The output of the circuit on `x`. -/
def eval (C : Circuit n G m) (x : Fin n → Bool) : Fin m → Bool := fun j => wv C x (C.out j)

/-! ## Labels, PRF -/

/-- Label keys. -/
abbrev Key (κ : ℕ) := Fin κ → Bool

/-- A label: key and colour bit. -/
abbrev Lab (κ : ℕ) := Key κ × Bool

/-- Bitwise XOR of labels. -/
def lx (a b : Lab κ) : Lab κ := (fun i => xor (a.1 i) (b.1 i), xor a.2 b.2)

/-- The all-zero label. -/
def lzero : Lab κ := (fun _ => false, false)

/-- PRF tweaks: gate, the two colours of the row, and the side (`false` = first input). -/
abbrev Tw (G : ℕ) := Fin G × Bool × Bool × Bool

/-- PRF advantage of `D` against `F`: the table `F k` for a uniform key `k` versus a uniformly
random table `Tw G → Lab κ`. -/
noncomputable def advPRF (F : Key κ → Tw G → Lab κ) (D : Dist (Tw G → Lab κ)) : ℝ :=
  |prob (fun q : D.Ω × Key κ => D.run q.1 (F q.2) = true) -
    prob (fun q : D.Ω × (Tw G → Lab κ) => D.run q.1 q.2 = true)|

/-! ## Garbled circuits and Yao's scheme with point-and-permute -/

/-- A garbled circuit together with an encoded input and decoding information:
garbled tables (indexed by gate and the two colours), one label per input wire, and one bit per
output. -/
structure GC (n G m κ : ℕ) where
  tab : Fin G → Bool → Bool → Lab κ
  X : Fin n → Lab κ
  d : Fin m → Bool

/-- Garbling coins: two keys and a permute bit per wire. -/
abbrev Coins (n G κ : ℕ) := (Fin (n + G) → Bool → Key κ) × (Fin (n + G) → Bool)

/-- The label of value `b` on wire `w`. -/
def lab (K : Fin (n + G) → Bool → Key κ) (p : Fin (n + G) → Bool) (w : Fin (n + G))
    (b : Bool) : Lab κ :=
  (K w b, xor (p w) b)

/-- The row of gate `g` at colours `(ca, cb)`, with pads given by `pad w b t` (the pad from
the key of value `b` on wire `w`, at tweak `t`). -/
def rowWith (pad : Fin (n + G) → Bool → Tw G → Lab κ) (C : Circuit n G m)
    (K : Fin (n + G) → Bool → Key κ) (p : Fin (n + G) → Bool) (g : Fin G) (ca cb : Bool) :
    Lab κ :=
  lx (lx (pad (C.ia g) (xor ca (p (C.ia g))) (g, ca, cb, false))
         (pad (C.ib g) (xor cb (p (C.ib g))) (g, ca, cb, true)))
     (lab K p (gw g) (C.op g (xor ca (p (C.ia g))) (xor cb (p (C.ib g)))))

/-- The real row: pads from `F` keyed by the wire keys. -/
def row (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (K : Fin (n + G) → Bool → Key κ)
    (p : Fin (n + G) → Bool) : Fin G → Bool → Bool → Lab κ :=
  rowWith (fun w b => F (K w b)) C K p

/-- **Yao's garbling with point-and-permute**, together with the encoding of `x` and the
decoding information. -/
def garble (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (c : Coins n G κ) : GC n G m κ where
  tab := row F C c.1 c.2
  X := fun j => lab c.1 c.2 (inw j) (x j)
  d := fun j => c.2 (C.out j)

/-- Evaluation: the label obtained on each wire. A gate row is selected by the colours of the
two input labels and decrypted with their keys. -/
def ev (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (gc : GC n G m κ)
    (w : Fin (n + G)) : Lab κ :=
  if h : w.val < n then gc.X ⟨w.val, h⟩ else
    let La := if _h1 : (C.ia (gOf w h)).val < w.val then ev F C gc (C.ia (gOf w h)) else lzero
    let Lb := if _h2 : (C.ib (gOf w h)).val < w.val then ev F C gc (C.ib (gOf w h)) else lzero
    lx (lx (F La.1 (gOf w h, La.2, Lb.2, false)) (F Lb.1 (gOf w h, La.2, Lb.2, true)))
      (gc.tab (gOf w h) La.2 Lb.2)
termination_by w.val

/-- Decoding: output bit `j` is the colour of the output-wire label XOR `d j`. -/
def decode (C : Circuit n G m) (gc : GC n G m κ) (L : Fin (n + G) → Lab κ) : Fin m → Bool :=
  fun j => xor (L (C.out j)).2 (gc.d j)

/-! ## Free-XOR -/

/-- Free-XOR coins: a key and a permute bit per wire, and the global offset `Δ`. -/
abbrev CoinsFX (n G κ : ℕ) := (Fin (n + G) → Key κ) × (Fin (n + G) → Bool) × Key κ

/-- The label of value `0` on each wire: fresh `(K w, p w)` on input wires and non-XOR gates,
the XOR of the input labels on XOR gates. -/
def lab0 (C : Circuit n G m) (c : CoinsFX n G κ) (w : Fin (n + G)) : Lab κ :=
  if h : w.val < n then (c.1 w, c.2.1 w) else
    if C.op (gOf w h) = xor then
      lx (if _h1 : (C.ia (gOf w h)).val < w.val then lab0 C c (C.ia (gOf w h)) else lzero)
         (if _h2 : (C.ib (gOf w h)).val < w.val then lab0 C c (C.ib (gOf w h)) else lzero)
    else (c.1 w, c.2.1 w)
termination_by w.val

/-- The free-XOR label of value `b`: label `0`, XOR `(Δ, 1)` if `b = 1`. -/
def labFX (C : Circuit n G m) (c : CoinsFX n G κ) (w : Fin (n + G)) (b : Bool) : Lab κ :=
  if b then lx (lab0 C c w) (c.2.2, true) else lab0 C c w

/-- **Free-XOR garbling**: XOR gates get an all-zero (unused) table; other gates are garbled
with point-and-permute using the free-XOR labels (the permute bit of a wire is the colour of
its label `0`). -/
def garbleFX (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (c : CoinsFX n G κ) : GC n G m κ where
  tab := fun g ca cb =>
    if C.op g = xor then lzero else
      let va := xor ca (lab0 C c (C.ia g)).2
      let vb := xor cb (lab0 C c (C.ib g)).2
      lx (lx (F (labFX C c (C.ia g) va).1 (g, ca, cb, false))
             (F (labFX C c (C.ib g) vb).1 (g, ca, cb, true)))
         (labFX C c (gw g) (C.op g va vb))
  X := fun j => labFX C c (inw j) (x j)
  d := fun j => (lab0 C c (C.out j)).2

/-- Free-XOR evaluation: XOR gates XOR the input labels; other gates decrypt the row selected
by the colours. -/
def evFX (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (gc : GC n G m κ)
    (w : Fin (n + G)) : Lab κ :=
  if h : w.val < n then gc.X ⟨w.val, h⟩ else
    let La := if _h1 : (C.ia (gOf w h)).val < w.val then evFX F C gc (C.ia (gOf w h)) else lzero
    let Lb := if _h2 : (C.ib (gOf w h)).val < w.val then evFX F C gc (C.ib (gOf w h)) else lzero
    if C.op (gOf w h) = xor then lx La Lb else
      lx (lx (F La.1 (gOf w h, La.2, Lb.2, false)) (F Lb.1 (gOf w h, La.2, Lb.2, true)))
        (gc.tab (gOf w h) La.2 Lb.2)
termination_by w.val

/-! ## Simulation-based privacy -/

/-- Simulator coins: one label per wire (the "active" label) and one fresh label per row. -/
abbrev SimCoins (n G κ : ℕ) := (Fin (n + G) → Lab κ) × (Fin G → Bool → Bool → Lab κ)

/-- **The simulator**, given the circuit and the output `y`. The row of gate `g` at the
colours of the active labels of its inputs encrypts the active output label; every other row is
a fresh uniform label. The encoded input is the active input labels; the decoding bit of output
`j` is the colour of the active label of its wire XOR `y j`. -/
def sim (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (y : Fin m → Bool)
    (s : SimCoins n G κ) : GC n G m κ where
  tab := fun g ca cb =>
    if ca = (s.1 (C.ia g)).2 ∧ cb = (s.1 (C.ib g)).2 then
      lx (lx (F (s.1 (C.ia g)).1 (g, ca, cb, false)) (F (s.1 (C.ib g)).1 (g, ca, cb, true)))
        (s.1 (gw g))
    else s.2 g ca cb
  X := fun j => s.1 (inw j)
  d := fun j => xor (s.1 (C.out j)).2 (y j)

/-- Privacy advantage of `D` for circuit `C` and input `x`: real garbling versus `sim` on
`C(x)`. -/
noncomputable def advPriv (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (D : Dist (GC n G m κ)) : ℝ :=
  |prob (fun q : D.Ω × Coins n G κ => D.run q.1 (garble F C x q.2) = true) -
    prob (fun q : D.Ω × SimCoins n G κ => D.run q.1 (sim F C (eval C x) q.2) = true)|

/-! ## Hybrids and the fixed reduction -/

/-- Hybrid coins: garbling coins and one fresh label per row. -/
abbrev HCoins (n G κ : ℕ) :=
  (Fin (n + G) → Bool → Key κ) × (Fin (n + G) → Bool) × (Fin G → Bool → Bool → Lab κ)

/-- Row `(g, ca, cb)` is *converted* at stage `i` if it is encrypted under the inactive key
(the key of the value not carried on input `x`) of an input wire with index `< i`. -/
abbrev conv (C : Circuit n G m) (x : Fin n → Bool) (p : Fin (n + G) → Bool) (i : ℕ) (g : Fin G)
    (ca cb : Bool) : Prop :=
  ((C.ia g).val < i ∧ xor ca (p (C.ia g)) ≠ wv C x (C.ia g)) ∨
  ((C.ib g).val < i ∧ xor cb (p (C.ib g)) ≠ wv C x (C.ib g))

/-- Hybrid garbled circuit at stage `i` with pads `pad`: converted rows are replaced by the
fresh labels `U`; everything else is as in `garble`. -/
def hybWith (pad : Fin (n + G) → Bool → Tw G → Lab κ) (C : Circuit n G m)
    (x : Fin n → Bool) (i : ℕ) (h : HCoins n G κ) : GC n G m κ :=
  { tab := fun g ca cb =>
      if conv C x h.2.1 i g ca cb then h.2.2 g ca cb else rowWith pad C h.1 h.2.1 g ca cb
    X := fun j => lab h.1 h.2.1 (inw j) (x j)
    d := fun j => h.2.1 (C.out j) }

/-- **Hybrid `i`**: rows encrypted under the inactive key of a wire `< i` are fresh. Hybrid `0`
is `garble` (with unused fresh labels); hybrid `n + G` is `sim` up to relabelling coins. -/
def hyb (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool) (i : ℕ)
    (h : HCoins n G κ) : GC n G m κ :=
  hybWith (fun w b => F (h.1 w b)) C x i h

/-- Pads used by the reduction for wire `i`: the oracle table `f` in place of `F` keyed by the
inactive key of wire `i`, and `F` keyed by `K` everywhere else. -/
def redPad (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (K : Fin (n + G) → Bool → Key κ) (i : Fin (n + G)) (f : Tw G → Lab κ) :
    Fin (n + G) → Bool → Tw G → Lab κ :=
  fun w b => if w = i ∧ b ≠ wv C x i then f else F (K w b)

/-- **The fixed PRF reduction for wire `i`.** Coins: those of `D` and hybrid coins. On an
oracle table `f` it runs `D` on hybrid `i` with the pads of `redPad` (so it never uses the
inactive key of wire `i`). -/
def privRed (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (D : Dist (GC n G m κ)) (i : Fin (n + G)) : Dist (Tw G → Lab κ) where
  Ω := D.Ω × HCoins n G κ
  run q f := D.run q.1 (hybWith (redPad F C x q.2.1 i f) C x i.val q.2)

/-- Acceptance probability of `D` on hybrid `i`. -/
noncomputable def hybProb (F : Key κ → Tw G → Lab κ) (C : Circuit n G m) (x : Fin n → Bool)
    (D : Dist (GC n G m κ)) (i : ℕ) : ℝ :=
  prob (fun q : D.Ω × HCoins n G κ => D.run q.1 (hyb F C x i q.2) = true)

/-! ## Semi-honest two-party computation in the OT-hybrid model -/

/-- Ideal oblivious transfer: the receiver with choice bit `c` gets `m.1` if `c = 0` and `m.2`
if `c = 1`; the sender gets nothing. -/
def ot {α : Type} (msgs : α × α) (c : Bool) : α := if c then msgs.2 else msgs.1

/-- Party 1's view: its input, its coins, and the output message it receives. -/
abbrev View1 (n₁ n₂ G m κ : ℕ) := (Fin n₁ → Bool) × Coins (n₁ + n₂) G κ × (Fin m → Bool)

/-- Party 2's view: its input, the garbled tables, party 1's input labels, the decoding
information, and its OT outputs. -/
abbrev View2 (n₁ n₂ G m κ : ℕ) :=
  (Fin n₂ → Bool) × (Fin G → Bool → Bool → Lab κ) × (Fin n₁ → Lab κ) × (Fin m → Bool) ×
    (Fin n₂ → Lab κ)

variable {n₁ n₂ : ℕ}

/-- Party 1's input labels (sent in the clear). -/
def msgX₁ (x₁ : Fin n₁ → Bool) (c : Coins (n₁ + n₂) G κ) :
    Fin n₁ → Lab κ :=
  fun j => lab c.1 c.2 (inw (Fin.castAdd n₂ j)) (x₁ j)

/-- Party 2's OT outputs: for its input `j` party 1 offers the two labels of wire
`n₁ + j` and party 2 chooses with `x₂ j`. -/
def otOut (x₂ : Fin n₂ → Bool) (c : Coins (n₁ + n₂) G κ) :
    Fin n₂ → Lab κ :=
  fun j => ot (lab c.1 c.2 (inw (Fin.natAdd n₁ j)) false,
               lab c.1 c.2 (inw (Fin.natAdd n₁ j)) true) (x₂ j)

/-- The garbled circuit party 2 assembles from its messages. -/
def gc₂ (F : Key κ → Tw G → Lab κ) (C : Circuit (n₁ + n₂) G m) (x₁ : Fin n₁ → Bool)
    (x₂ : Fin n₂ → Bool) (c : Coins (n₁ + n₂) G κ) : GC (n₁ + n₂) G m κ where
  tab := row F C c.1 c.2
  X := Fin.append (msgX₁ x₁ c) (otOut x₂ c)
  d := fun j => c.2 (C.out j)

/-- Party 2's output, which it also sends to party 1. -/
def out₂ (F : Key κ → Tw G → Lab κ) (C : Circuit (n₁ + n₂) G m) (x₁ : Fin n₁ → Bool)
    (x₂ : Fin n₂ → Bool) (c : Coins (n₁ + n₂) G κ) : Fin m → Bool :=
  decode C (gc₂ F C x₁ x₂ c) (ev F C (gc₂ F C x₁ x₂ c))

/-- Party 1's output: the message received from party 2. -/
def out₁ (F : Key κ → Tw G → Lab κ) (C : Circuit (n₁ + n₂) G m) (x₁ : Fin n₁ → Bool)
    (x₂ : Fin n₂ → Bool) (c : Coins (n₁ + n₂) G κ) : Fin m → Bool :=
  out₂ F C x₁ x₂ c

/-- Party 1's view in the protocol. -/
def view₁ (F : Key κ → Tw G → Lab κ) (C : Circuit (n₁ + n₂) G m) (x₁ : Fin n₁ → Bool)
    (x₂ : Fin n₂ → Bool) (c : Coins (n₁ + n₂) G κ) : View1 n₁ n₂ G m κ :=
  (x₁, c, out₂ F C x₁ x₂ c)

/-- Party 2's view in the protocol. -/
def view₂ (F : Key κ → Tw G → Lab κ) (C : Circuit (n₁ + n₂) G m) (x₁ : Fin n₁ → Bool)
    (x₂ : Fin n₂ → Bool) (c : Coins (n₁ + n₂) G κ) : View2 n₁ n₂ G m κ :=
  (x₂, row F C c.1 c.2, msgX₁ x₁ c, fun j => c.2 (C.out j), otOut x₂ c)

/-- Simulator for party 1 from `(x₁, y)`: fresh garbling coins and the output `y`. -/
def sim₁ (x₁ : Fin n₁ → Bool) (y : Fin m → Bool) (c : Coins (n₁ + n₂) G κ) :
    View1 n₁ n₂ G m κ :=
  (x₁, c, y)

/-- Formats a garbled circuit for `n₁ + n₂` inputs as a view of party 2 with input `x₂`. -/
def fmt₂ (x₂ : Fin n₂ → Bool) (gc : GC (n₁ + n₂) G m κ) : View2 n₁ n₂ G m κ :=
  (x₂, gc.tab, fun j => gc.X (Fin.castAdd n₂ j), gc.d, fun j => gc.X (Fin.natAdd n₁ j))

/-- Simulator for party 2 from `(x₂, y)`: the garbling simulator `sim` on `y`, formatted. -/
def sim₂ (F : Key κ → Tw G → Lab κ) (C : Circuit (n₁ + n₂) G m) (x₂ : Fin n₂ → Bool)
    (y : Fin m → Bool) (s : SimCoins (n₁ + n₂) G κ) : View2 n₁ n₂ G m κ :=
  fmt₂ x₂ (sim F C y s)

/-- The fixed reduction turning a distinguisher for party 2's view into one for garbled
circuits: format, then run. -/
def viewRed (x₂ : Fin n₂ → Bool) (D : Dist (View2 n₁ n₂ G m κ)) : Dist (GC (n₁ + n₂) G m κ) where
  Ω := D.Ω
  run ω gc := D.run ω (fmt₂ x₂ gc)

end CityYao


