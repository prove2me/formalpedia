-- Prove2me | Definitions.hex_91.hex_45.Def_GL2QFT_Circuits_ExceptionalSpectrum
-- name    : GL2QFT_Circuits_ExceptionalSpectrum
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T03:08:56.460313+00:00
-- url     : https://prove2.me/theorems/914570f0-a8d1-4eed-994f-efa7890dab78
-- title:
--   Magnitudes and parity signs of the exceptional Householder normal
-- statement:
--   These functions give the exceptional normal directly from exponent labels, field order, arithmetic, and positive real square roots. On a contributing principal-series row the phase is minus the parity character of its first exponent. The same rule holds on a Steinberg row, with a separate magnitude for the row indexed by the selected root. On a cuspidal row the shifted extension exponent has trivial restriction; its Gauss phase is one in even characteristic and a parity in odd characteristic. The determinant component is positive. The resulting unsigned packet has constant amplitude on each of its principal and cuspidal supports.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B, exceptional target columns and prepare–reflect–unprepare. The closed-form reduction additionally applies the trace-fibre argument for multiplicative characters of a quadratic extension that restrict trivially to the base field, building on dmitry’s proved GL2QFT.Supplement.theorem_6_27.

import Definitions.hex_38.hex_55.Def_GL2QFT_Circuits_ExceptionalPreparation

noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.FieldData QAlgorithms
namespace GL2QFT.Circuits.Exceptional

/-- The parity character of an exponent, trivial in even characteristic. -/
def signBit (D : FieldData) (j : ℕ) : ℝ := if D.q%2=0 then 1 else (-1:ℝ)^j

/-- Remove the norm lift of the selected root from an extension character.
In a contributing cuspidal row the shifted exponent is divisible by q-1. -/
def shifted (D : FieldData) (k : D.Lab2) (α : D.Lab) : D.Lab2 :=
  k + (((D.q+1)*(-α).val : ℕ) : D.Lab2)

def columnSign (D : FieldData) (α : D.Lab) : Out D → ℝ
  | .inl (.inr (.inl δ)) => -signBit D δ.val
  | .inl (.inr (.inr (.inl ab))) => -signBit D ab.1.1.val
  | .inl (.inr (.inr (.inr k))) => signBit D α.val * signBit D ((shifted D k.1 α).val/(D.q-1))
  | _ => 1

def posWeight (D : FieldData) (α : D.Lab) : ℝ :=
  Real.sqrt ((1+signBit D α.val / Real.sqrt D.q)/2)

def detWeight (D : FieldData) (α : D.Lab) : ℝ :=
  Real.sqrt ((1-signBit D α.val / Real.sqrt D.q)/2)

/-- The nonnegative amplitudes on the physical extended labels. -/
def columnWeight (D : FieldData) (γ α : D.Lab) : Out D → ℝ
  | .inl (.inl δ) => if δ=α then detWeight D α else 0
  | .inl (.inr (.inl δ)) => if 2*δ=γ then
      posWeight D α * ((D.q:ℝ)-1)⁻¹ * (Real.sqrt ((D.q:ℝ)+1))⁻¹ *
        (if δ=α then 1 else (D.q:ℝ)) else 0
  | .inl (.inr (.inr (.inl ab))) => if ab.1.1+ab.1.2=γ then
      posWeight D α * ((D.q:ℝ)-1)⁻¹ * (Real.sqrt (D.q:ℝ))⁻¹ * D.q else 0
  | .inl (.inr (.inr (.inr k))) => if D.restrLab k.1=γ then
      posWeight D α * (Real.sqrt ((D.q:ℝ)*((D.q:ℝ)^2-1)))⁻¹ * D.q else 0
  | .inr _ => 0

/-- A preparer for the unsigned packet, with the same clean embedding and
empty-slot convention as the exceptional normal. -/
def PreparesWeight (D : FieldData) (c : ℕ) (b : Bool)
    (F : D.Lab → Matrix (Suffix D c) (Suffix D c) ℂ) : Prop :=
  (∀ (γ α : D.Lab), 2*α=γ → slot D α=b → ∀ z,
    F γ z (fun _ => false) = ∑ o : Out D,
      if physical D c γ o = z then (columnWeight D γ α o : ℂ) else 0) ∧
  (∀ γ : D.Lab, roots D γ b = ∅ → ∀ o : Out D,
    F γ (physical D c γ o) (fun _ => false) = 0)

end GL2QFT.Circuits.Exceptional


