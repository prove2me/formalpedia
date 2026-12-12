-- Prove2me | Definitions.hex_e9.hex_79.Def_MOP_CirculantNeuralEndomorphisms
-- name    : MOP_CirculantNeuralEndomorphisms
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:17:16.957364+00:00
-- url     : https://prove2.me/theorems/e9790aa6-8997-51e6-a597-a6ecf0c78887
-- title:
--   Coordinates of a circulant neural code, neural-ring endomorphisms, and code maps
-- statement:
--   The n codewords of a circulant code are indexed by Fin n, and each activity coordinate, equal to 1 on p consecutive codewords, is defined. The ring of F2-valued functions on the code, the unital ring endomorphisms sending each coordinate to an original coordinate or to 0 or 1, the corresponding code maps, and the pullback are defined.
-- source:
--   Neha Gupta and Suhith K N, Neural Codes and Neural ring endomorphisms, arXiv:2106.06565v3, 20 September 2023, https://arxiv.org/html/2106.06565v3 . Definitions 4.1, 5.6 and 5.7, and the formula for x_i following Remark 5.10. Zero-based indices are used: coordinate j is supported on j,...,j+p-1 modulo n. The neural ring uses its standard function-space realization, recalled in Carina Curto and Nora Youngs, Neural ring homomorphisms and maps between neural codes, arXiv:1511.00255v3, 13 February 2019, https://arxiv.org/html/1511.00255v3 , Sections 2 and 3; also recalled in Section 4.1 of Gupta and Suhith.

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Pi
import Mathlib.SetTheory.Cardinal.Finite

noncomputable section

namespace MindUploadOpen.CirculantNeuralEndomorphisms

abbrev NeuralRing (n : ℕ) := Fin n → ZMod 2

def coordinate (n p : ℕ) (j : Fin n) : NeuralRing n :=
  fun i => if (i.val + n - j.val) % n < p then 1 else 0

def IsNeuralEndomorphism (n p : ℕ)
    (φ : NeuralRing n →+* NeuralRing n) : Prop :=
  ∀ j : Fin n,
    φ (coordinate n p j) = 0 ∨
    φ (coordinate n p j) = 1 ∨
    ∃ k : Fin n, φ (coordinate n p j) = coordinate n p k

def NeuralEndomorphisms (n p : ℕ) :=
  {φ : NeuralRing n →+* NeuralRing n // IsNeuralEndomorphism n p φ}

def endomorphismCount (n p : ℕ) : ℕ :=
  Nat.card (NeuralEndomorphisms n p)

def IsNeuralCodeMap (n p : ℕ) (q : Fin n → Fin n) : Prop :=
  ∀ j : Fin n,
    (fun i => coordinate n p j (q i)) = 0 ∨
    (fun i => coordinate n p j (q i)) = 1 ∨
    ∃ k : Fin n, (fun i => coordinate n p j (q i)) = coordinate n p k

def NeuralCodeMaps (n p : ℕ) :=
  {q : Fin n → Fin n // IsNeuralCodeMap n p q}

def codeMapCount (n p : ℕ) : ℕ := Nat.card (NeuralCodeMaps n p)

def pullback (n : ℕ) (q : Fin n → Fin n) : NeuralRing n →+* NeuralRing n where
  toFun := fun f i => f (q i)
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl

def neuralPullback (n p : ℕ) (q : NeuralCodeMaps n p) : NeuralEndomorphisms n p :=
  ⟨pullback n q.val, q.property⟩

end MindUploadOpen.CirculantNeuralEndomorphisms


