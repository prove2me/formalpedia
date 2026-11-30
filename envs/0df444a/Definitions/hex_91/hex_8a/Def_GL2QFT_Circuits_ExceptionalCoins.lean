-- Prove2me | Definitions.hex_91.hex_8a.Def_GL2QFT_Circuits_ExceptionalCoins
-- name    : GL2QFT_Circuits_ExceptionalCoins
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T04:04:37.741136+00:00
-- url     : https://prove2.me/theorems/918a91c5-84d1-51da-870e-147b302b7ad9
-- title:
--   Five exceptional source rotations and their common register layout
-- statement:
--   Each squared rotation entry is $(K\pm A/\sqrt q)/B$ with explicit natural numbers $A,B,K$. The two rows of a determinant-one real rotation use the two nonnegative square roots, with opposite off-diagonal signs. A layout prepares the five binary source channels and applies a supplied single-qubit rotation selected by the channel and root parity.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B. The signed nested-square-root printer implements the five-channel exceptional proposal. Circuit synthesis uses the mission theorem GL2QFT.Circuits.sk_uniform_u2.

import Definitions.hex_86.hex_7c.Def_GL2QFT_Circuits_ExceptionalOffers

noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
namespace GL2QFT.Circuits.Exceptional.Offers

/-- Integer coefficients for each of the five coin probabilities. Tag four
is the second Steinberg row. -/
def coeffA (q L k : ℕ) := if k=0 ∨ k=1 then 1 else if k=4 then q*q else L*q
def coeffB (q k : ℕ) := if k=0 then 2 else if k=1 ∨ k=4 then (q-1)*(q-1)*(q+1)
  else if k=2 then 2*(q-1)*(q-1) else 2*(q*q-1)

def legBase (A B : ℕ) (fail : Bool) := if fail then B-A else A

/-- Squared rotation entry $(K\pm A/\sqrt q)/B$. The sign flips on the
complementary leg and on the determinant tag. -/
def signedRatio (q A K B : ℕ) (neg : Bool) : ℝ :=
  ((K:ℝ)+(if neg then -((A:ℝ)/Real.sqrt q) else (A:ℝ)/Real.sqrt q))/B

def leg (D : FieldData) (k : Fin 5) (negative fail : Bool) : ℝ :=
  let A := coeffA D.q (rankCount D) k.val
  let B := coeffB D.q k.val
  Real.sqrt (signedRatio D.q A (legBase A B fail) B (negative ^^ decide (k.val=0) ^^ fail))

def coinGate (D : FieldData) (k : Fin 5) (negative : Bool) : Matrix (Qubits 1) (Qubits 1) ℂ :=
  Matrix.of fun out inp =>
    let c : ℂ := (leg D k negative false : ℝ)
    let s : ℂ := (leg D k negative true : ℝ)
    match out 0, inp 0 with
    | false,false => c
    | false,true => -s
    | true,false => s
    | true,true => c

def kind (D : FieldData) (h : Channel D) : Fin 5 := ⟨tag D h,by
  rcases h with u|t|r|r <;> simp only [tag] <;> (try split) <;> decide⟩

def negIndex (D : FieldData) (α : D.Lab) : Bool := decide (D.q%2=1 ∧ α.val%2=1)

abbrev CoinFamily := Fin 5 → Bool → FieldData → Matrix (Qubits 1) (Qubits 1) ℂ

def RotatedSeeds (U : CoinFamily) (b : Bool) (F : Family) : Prop :=
  ∀ (D : FieldData) (_ : 2<D.q) (γ : D.Lab) (z : Suffix D 0),
    F D γ z (fun _ => false) = ∑ h : Channel D, ∑ t : Bool,
      if seed D h t=z then (prefixWeight D h:ℂ) *
        U (kind D h) (negIndex D (candidate D γ b)) D (fun _ => t) (fun _ => false) else 0

end GL2QFT.Circuits.Exceptional.Offers


