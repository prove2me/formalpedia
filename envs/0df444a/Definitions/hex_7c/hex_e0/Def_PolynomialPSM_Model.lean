-- Prove2me | Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
-- name    : PolynomialPSM_Model
-- status  : Definition
-- author  : @Henry Yuen
-- created : 2026-12-10T17:30:32.546176+00:00
-- url     : https://prove2.me/theorems/7ce0b265-5df7-5c9c-888e-e7d33497c776
-- title:
--   Finite fair-bit models for PSM, CDS, and one-time garbling
-- statement:
--   A one-bit-player PSM protocol has a shared, uniformly random binary seed of fixed length. Each player encodes its own bit and the seed into a fixed-length message. The decoder sees the full tuple of messages. Correctness holds on every input and seed. Perfect privacy requires equal seed counts for each transcript on inputs with the same output. Communication is the sum of message lengths.
--
--   A bit CDS protocol has two encoders, with the secret at Alice. The referee may use both inputs to decode when the predicate is true. For each false input pair the two secret values must induce the same law on the transcript. In the one-time garbling model the evaluator sees a garbled program and one label per input bit. Correctness holds on every seed, and the distribution of that view depends only on the output at fixed input and description lengths. The size includes the garbled program and both available labels per input position. Each polynomial bound has constants independent of the truth table.
-- source:
--   Polynomial PSM draft, p. 1, and Garbling and secret sharing, p. 1. https://chatgpt.com/c/6b1ab08b-9b68-83ea-9904-55c107b85b97 . PSM and CDS conventions also in Ball–Podolskii–Prior, §§2.1 and 5.6, https://arxiv.org/abs/2612.15483

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

namespace PolynomialPSM

abbrev Bits (n : ℕ) := Fin n → Bool

/-- The number of equiprobable seeds that map to a given outcome. -/
noncomputable def fiberCount {α β : Type} [Fintype α] (sample : α → β) (t : β) : ℕ := by
  classical
  exact (Finset.univ.filter fun r => sample r = t).card

/-- Fixed-length simultaneous messages. Every player sees one bit and the same fair seed. -/
structure Protocol (ι : Type) where
  seedBits : ℕ
  messageBits : ι → ℕ
  encode : (i : ι) → Bool → Bits seedBits → Bits (messageBits i)
  decode : ((i : ι) → Bits (messageBits i)) → Bool

def Protocol.transcript {ι : Type} (p : Protocol ι) (x : ι → Bool) (r : Bits p.seedBits) :
    (i : ι) → Bits (p.messageBits i) :=
  fun i => p.encode i (x i) r

def Protocol.communication {ι : Type} [Fintype ι] (p : Protocol ι) : ℕ :=
  ∑ i, p.messageBits i

def Protocol.Correct {ι : Type} (p : Protocol ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x r, p.decode (p.transcript x r) = f x

def Protocol.Private {ι : Type} [Fintype ι] (p : Protocol ι) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x y, f x = f y → ∀ t, fiberCount (p.transcript x) t = fiberCount (p.transcript y) t

noncomputable def Protocol.errorCount {ι : Type} (p : Protocol ι)
    (f : (ι → Bool) → Bool) (x : ι → Bool) : ℕ :=
  fiberCount (fun r => decide (p.decode (p.transcript x r) ≠ f x)) true

/-- Total variation multiplied by the number of seeds, using the positive differences. -/
noncomputable def Protocol.distanceCount {ι : Type} [Fintype ι] (p : Protocol ι)
    (x y : ι → Bool) : ℕ := by
  classical
  exact ∑ t, (fiberCount (p.transcript x) t - fiberCount (p.transcript y) t)

/-- One uniform polynomial bounds both resources, for every truth table. -/
def HasPolynomialPSM : Prop :=
  ∃ C degree : ℕ, ∀ (n : ℕ) (f : Bits n → Bool),
    ∃ p : Protocol (Fin n), p.Correct f ∧ p.Private f ∧
      p.communication ≤ C * (n + 1) ^ degree ∧ p.seedBits ≤ C * (n + 1) ^ degree

/-- One-bit CDS. The referee may use both input strings to recover the secret. -/
structure CDSProtocol (a b : ℕ) where
  seedBits : ℕ
  aliceBits : ℕ
  bobBits : ℕ
  alice : Bits a → Bool → Bits seedBits → Bits aliceBits
  bob : Bits b → Bits seedBits → Bits bobBits
  decode : Bits a → Bits b → Bits aliceBits → Bits bobBits → Bool

def CDSProtocol.Valid {a b : ℕ} (p : CDSProtocol a b) (g : Bits a → Bits b → Bool) : Prop :=
  (∀ x y s r, g x y = true → p.decode x y (p.alice x s r) (p.bob y r) = s) ∧
    (∀ x y, g x y = false → ∀ t : Bits p.aliceBits × Bits p.bobBits,
      fiberCount (fun r => (p.alice x false r, p.bob y r)) t =
        fiberCount (fun r => (p.alice x true r, p.bob y r)) t)

def HasPolynomialCDS : Prop :=
  ∃ C degree : ℕ, ∀ (a b : ℕ) (g : Bits a → Bits b → Bool),
    ∃ p : CDSProtocol a b, p.Valid g ∧
      p.aliceBits + p.bobBits ≤ C * (a + b + 2) ^ degree ∧
      p.seedBits ≤ C * (a + b + 2) ^ degree

/-- One evaluation. The selected description labels are the garbled program, and only one
label for each input coordinate reaches the evaluator. -/
structure Garbling (s n : ℕ) where
  seedBits : ℕ
  programLabelBits : Fin s → ℕ
  inputLabelBits : Fin n → ℕ
  program : Bits s → Bits seedBits → ((i : Fin s) → Bits (programLabelBits i))
  label : (i : Fin n) → Bool → Bits seedBits → Bits (inputLabelBits i)
  evaluate : ((i : Fin s) → Bits (programLabelBits i)) →
    ((i : Fin n) → Bits (inputLabelBits i)) → Bool

def Garbling.view {s n : ℕ} (p : Garbling s n) (c : Bits s) (x : Bits n) (r : Bits p.seedBits) :
    ((i : Fin s) → Bits (p.programLabelBits i)) × ((i : Fin n) → Bits (p.inputLabelBits i)) :=
  (p.program c r, fun i => p.label i (x i) r)

def Garbling.Valid {s n : ℕ} (p : Garbling s n) (eval : Bits s → Bits n → Bool) : Prop :=
  (∀ c x r, p.evaluate (p.view c x r).1 (p.view c x r).2 = eval c x) ∧
    (∀ c x c' x', eval c x = eval c' x' → ∀ t,
      fiberCount (p.view c x) t = fiberCount (p.view c' x') t)

def HasPolynomialGarbling : Prop :=
  ∃ C degree : ℕ, ∀ (s n : ℕ) (eval : Bits s → Bits n → Bool),
    ∃ p : Garbling s n, p.Valid eval ∧
      (∑ i, p.programLabelBits i) + 2 * (∑ i, p.inputLabelBits i) ≤
        C * (s + n + 1) ^ degree ∧ p.seedBits ≤ C * (s + n + 1) ^ degree

end PolynomialPSM


