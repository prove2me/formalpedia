-- Prove2me | Definitions.hex_4f.hex_d0.Def_TCS7167_ParityProbe
-- name    : TCS7167_ParityProbe
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:15:00.529081+00:00
-- url     : https://prove2.me/theorems/4fd0e8c1-349f-5841-ac45-02fbdc8dbb46
-- title:
--   One-call dyadic parity predictor for modular subset sum
-- statement:
--   Given a public modular subset-sum challenge and a Boolean mask, the predictor shifts the masked weights at a randomly chosen bit position, guesses the overlap parity, randomizes higher target bits and invokes the supplied Boolean test. A fixed-budget variant samples the position from a power of two and returns an independent bit on unused codes.
-- source:
--   Inspired by the overlap-parity reduction in Russell Impagliazzo and Moni Naor, Efficient Cryptographic Schemes Provably as Secure as Subset Sum, Journal of Cryptology 9 (1996), section 2, theorem 2.2, https://www.wisdom.weizmann.ac.il/~naor/PAPERS/subset.pdf#page=7. The exact dyadic-layer identity for the packed game, including the fixed-tape variant and fixed-selector, fixed-mask guarantees, is proved here.

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum

namespace TCS7167ParityProbe
open Atlas500.B TCS7167PackedSubsetSum
abbrev Modulus (m : ℕ) := ZMod (2^m)
abbrev Rows (n m : ℕ) := Fin n → Modulus m

def overlap {n : ℕ} (x mask : Cube n) : ℕ :=
  ∑ i, if x i && mask i then 1 else 0

def label {n : ℕ} (x mask : Cube n) := decide (overlap x mask % 2 = 1)

def shift {n m : ℕ} (a : Rows n m) (mask : Cube n) (h : Modulus m) : Rows n m :=
  fun i => a i + if mask i then h else 0

/-- Convert d fair bits into a random multiple of h, least significant bit first. -/
def noise {m : ℕ} : (d : ℕ) → Modulus m → Cube d → Modulus m
  | 0, _, _ => 0
  | d+1, h, c => (if c 0 then h else 0) + noise d (h+h) (fun i => c i.succ)

/-- The predictor receives public weights, target and a mask. The index j,
bit b and higher noise bits are its randomness. It evaluates D once. -/
def predict {n m : ℕ} (D : Rows n m → Modulus m → Bool) (a : Rows n m) (t : Modulus m)
    (mask : Cube n) (j : Fin m) (b : Bool) (coins : Cube (m-(j.val+1))) : Bool :=
  let h : Modulus m := 2^j.val
  let reply := D (shift a mask h) ((t + (if b then h else 0)) + noise _ (h+h) coins)
  if reply then b else !b

noncomputable def success {n m : ℕ} (D : Rows n m → Modulus m → Bool) (x mask : Cube n) : ℝ :=
  avg fun j : Fin m => avg fun a : Rows n m => avg fun b : Bool => avg fun c =>
    indicator (predict D a (value a x) mask j b c = label x mask)

/-- The index is uniform on 2^ell choices (ell fair bits). Unused indices
return the independent bit b. All layers take a common m-bit noise tape. -/
def fixedPredict {n m ell : ℕ} (D : Rows n m → Modulus m → Bool) (a : Rows n m) (t : Modulus m)
    (mask : Cube n) (j : Fin (2^ell)) (b : Bool) (coins : Cube m) : Bool :=
  if hj : j.val < m then predict D a t mask ⟨j.val,hj⟩ b (fun i => coins (i.castLE (Nat.sub_le ..)))
  else b

noncomputable def fixedSuccess {n m : ℕ} (ell : ℕ) (D : Rows n m → Modulus m → Bool) (x mask : Cube n) : ℝ :=
  avg fun j : Fin (2^ell) => avg fun a : Rows n m => avg fun b : Bool => avg fun c : Cube m =>
    indicator (fixedPredict D a (value a x) mask j b c = label x mask)

end TCS7167ParityProbe


