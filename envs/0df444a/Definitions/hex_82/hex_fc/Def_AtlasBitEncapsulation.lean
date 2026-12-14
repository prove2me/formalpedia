-- Prove2me | Definitions.hex_82.hex_fc.Def_AtlasBitEncapsulation
-- name    : AtlasBitEncapsulation
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T05:44:10.838451+00:00
-- url     : https://prove2.me/theorems/82fce514-0b4e-5794-a552-1dd5fb28d3a2
-- title:
--   One-bit encapsulation and its real and independent-bit experiments
-- statement:
--   The sender receives a public key and generates a public capsule and a local secret bit. The receiver uses the secret key to recover the bit from the capsule. Agreement is measured over independent key-generation and sender coins. A uniform observer sees the parameter, the public key, the capsule and a tagged bit. The real tag is the sender’s bit XOR a fixed public offset. The ideal tag is an independent fair bit. Adequacy requires negligible disagreement and negligible real–ideal distinguishing advantage for each observer and offset. The efficiency clauses concern key generation and the concrete algorithms that prepend and remove a masked message bit.
-- source:
--   TCS-6545, https://vaclavrozhon.github.io/atlas/index.html#TCS-6545. One-bit specialization of Y. Dodis, Introduction to Cryptography, Lecture 6, Definition 5 (Key Encapsulation Mechanism), https://moodle.unige.ch/pluginfile.php/309148/mod_folder/content/0/Introduction%20to%20cryptography%20-%20Dodis.pdf. The OWF-to-encapsulation implication is proposed here as an open subproblem.

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations

namespace AtlasBitEncapsulation
open Atlas500.B

/-- The encapsulator takes just the parameter and public key. Its output is a
public capsule and a bit shared with the holder of the secret key. -/
structure Mechanism where
  gen : Sampler ℕ (Word × Word)
  send : Sampler (ℕ × Word) (Word × Bool)
  recover : DecInput → Option Bool

def sendInput (x : ℕ × Word) := enc3 (x.1, x.2, false)

def encrypt (m : Mechanism) : Sampler Input3 Word where
  B := m.send.B
  k := m.send.k
  sample x coins :=
    let z := m.send.sample (x.1, x.2.1) coins
    (x.2.2 ^^ z.2) :: z.1

def decrypt (m : Mechanism) (x : DecInput) : Option Bool :=
  match x.2.2 with
  | [] => none
  | mask :: capsule => (m.recover (x.1, x.2.1, capsule)).map (fun k => mask ^^ k)

/-- Expectation over independent coins for key generation and encapsulation. -/
noncomputable def experiment (m : Mechanism) (n : ℕ)
    (F : (Word × Word) → (Word × Bool) → ℝ) :=
  mean m.gen unary n fun keys => mean m.send sendInput (n, keys.1) (F keys)

noncomputable def observe (n : ℕ) (D : Sampler Word Bool) (pk c : Word) (tag : Bool) :=
  mean D id (tuple [tuple [unary n, pk, tag :: c], []]) fun b => indicator (b = true)

/-- The challenge bit is encoded using either fixed public XOR offset.
In the ideal experiment its wire value is an independent fair bit. -/
noncomputable def realView (m : Mechanism) (D : Sampler Word Bool) (offset : Bool) (n : ℕ) :=
  experiment m n fun keys z => observe n D keys.1 z.1 (offset ^^ z.2)

noncomputable def idealView (m : Mechanism) (D : Sampler Word Bool) (n : ℕ) :=
  experiment m n fun keys z =>
    (observe n D keys.1 z.1 false + observe n D keys.1 z.1 true) / 2

def adequate (m : Mechanism) : Prop :=
  fastSampler unary encPair m.gen ∧ fastSampler enc3 id (encrypt m) ∧
  efficient encDec encOpt (decrypt m) ∧
  negligible (fun n => experiment m n fun keys z =>
    indicator (m.recover (n, keys.2, z.1) ≠ some z.2)) ∧
  ∀ D : Sampler Word Bool, fastSampler id (fun b => [b]) D → ∀ offset : Bool,
    negligible (fun n => |realView m D offset n - idealView m D n|)

end AtlasBitEncapsulation


