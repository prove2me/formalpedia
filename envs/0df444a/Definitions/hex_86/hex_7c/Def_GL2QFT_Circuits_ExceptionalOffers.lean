-- Prove2me | Definitions.hex_86.hex_7c.Def_GL2QFT_Circuits_ExceptionalOffers
-- name    : GL2QFT_Circuits_ExceptionalOffers
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T03:40:09.218156+00:00
-- url     : https://prove2.me/theorems/867c7a06-4a4c-4af9-9ca3-b35656303501
-- title:
--   Binary proposal channels and cyclic ranks for exceptional rows
-- statement:
--   Take $L=2^{\lfloor\log_2(q-2)\rfloor}$. Allocate probability $1/4$ to each representation family, split the Steinberg probability between the selected and second roots, and split each principal or cuspidal probability uniformly over $L$ binary ranks. A single rotation on each type has successful amplitude equal to the target row weight divided by twice the channel's amplitude. The rank of a conjugation orbit is its smaller cyclic displacement from the central root, minus one. The two registers distinguish successful physical labels and unused proposals.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B. The five-channel binary sampler and cyclic-displacement parameterization are a construction for preparing the formalized exceptional amplitudes.

import Definitions.hex_49.hex_1a.Def_GL2QFT_Circuits_ExceptionalProposal

noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open scoped Matrix
namespace GL2QFT.Circuits.Exceptional.Offers

/-- A power-of-two rank register large enough for each conjugation-orbit family. -/
def rankBits (D : FieldData) := Nat.log2 (D.q-2)
def rankCount (D : FieldData) := 2^(rankBits D)
abbrev Rank (D : FieldData) := Fin (rankCount D)
/-- Determinant, the two Steinberg cases, principal series, or cuspidal. -/
abbrev Channel (D : FieldData) := Unit ⊕ (Bool ⊕ (Rank D ⊕ Rank D))

def candidate (D : FieldData) (γ : D.Lab) (b : Bool) : D.Lab :=
  (((γ.val+(D.q-1)*b.toNat)/2 : ℕ) : D.Lab)

def rankOf (D : FieldData) (n x a : ℕ) : Rank D :=
  ⟨(min ((x+n-a)%n) ((a+n-x)%n) - 1) % rankCount D,
    Nat.mod_lt _ (by unfold rankCount; positivity)⟩

/-- Read the unique source channel of a contributing physical row from its
cyclic displacement about the selected root. -/
def sourceFor (D : FieldData) (γ α : D.Lab) : Out D → Option (Channel D)
  | .inl (.inl δ) => if δ=α then some (.inl ()) else none
  | .inl (.inr (.inl δ)) => if 2*δ=γ then some (.inr (.inl (decide (δ≠α)))) else none
  | .inl (.inr (.inr (.inl p))) => if p.1.1+p.1.2=γ then
      some (.inr (.inr (.inl (rankOf D (D.q-1) p.1.1.val α.val)))) else none
  | .inl (.inr (.inr (.inr k))) => if D.restrLab k.1=γ then
      some (.inr (.inr (.inr (rankOf D (D.q+1) (k.1.val/(D.q-1))
        (α.val+(slot D α).toNat))))) else none
  | .inr _ => none

def tag (D : FieldData) : Channel D → ℕ
  | .inl _ => 0
  | .inr (.inl t) => if t then 4 else 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr _)) => 3

def idx (D : FieldData) : Channel D → ℕ
  | .inr (.inr (.inl j)) => j.val
  | .inr (.inr (.inr j)) => j.val
  | _ => 0

/-- A source basis word occupies the rejected half of the suffix. Its first
two words store the tag and rank. Bit 3w holds the rotation outcome. -/
def seed (D : FieldData) (h : Channel D) (t : Bool) : Suffix D 0 := fun i =>
  if i=rejectionWire D 0 then true
  else if i.val=3*D.labW then t
  else if i.val<D.labW then (tag D h).testBit i.val
  else if i.val<2*D.labW then (idx D h).testBit (i.val-D.labW)
  else false

/-- The prefix amplitudes use two uniform tag bits, one extra bit for
Steinberg, and a binary rank superposition for principal and cuspidal rows. -/
def prefixWeight (D : FieldData) : Channel D → ℝ
  | .inl _ => 1/2
  | .inr (.inl _) => (1/2)/(Real.sqrt 2)
  | .inr (.inr _) => (1/2)/(Real.sqrt (rankCount D))

def rowWeight (D : FieldData) (α : D.Lab) : Channel D → ℝ
  | .inl _ => detWeight D α
  | .inr (.inl t) => posWeight D α * ((D.q:ℝ)-1)⁻¹ * (Real.sqrt ((D.q:ℝ)+1))⁻¹ *
      (if t then (D.q:ℝ) else 1)
  | .inr (.inr (.inl _)) => posWeight D α * ((D.q:ℝ)-1)⁻¹ * (Real.sqrt (D.q:ℝ))⁻¹ * D.q
  | .inr (.inr (.inr _)) => posWeight D α * (Real.sqrt ((D.q:ℝ)*((D.q:ℝ)^2-1)))⁻¹ * D.q

/-- Entry of the successful leg of the two-level rotation. -/
def coin (D : FieldData) (α : D.Lab) (h : Channel D) : ℝ :=
  rowWeight D α h / (2*prefixWeight D h)

def amplitude (D : FieldData) (α : D.Lab) (h : Channel D) (t : Bool) : ℝ :=
  prefixWeight D h * (if t then Real.sqrt (1-(coin D α h)^2) else coin D α h)

abbrev Family := ∀ D : FieldData, D.Lab → Matrix (Suffix D 0) (Suffix D 0) ℂ
abbrev Implements (F : Family) := UniformlyImplementsOn (fun D => 2<D.q)
  (fun D => ambientCode D 0) (fun D => ambientCode D 0) (fun D => subMat (F D))
abbrev Unitary (F : Family) := ∀ (D : FieldData) (_ : 2<D.q) (γ : D.Lab),
  (F D γ)ᴴ * F D γ=1 ∧ F D γ * (F D γ)ᴴ=1

def PreparesSeeds (b : Bool) (F : Family) : Prop :=
  ∀ (D : FieldData) (_ : 2<D.q) (γ : D.Lab) (z : Suffix D 0),
    F D γ z (fun _ => false) = ∑ h : Channel D, ∑ t : Bool,
      if seed D h t=z then (amplitude D (candidate D γ b) h t : ℂ) else 0

/-- The basis permutation routes a valid zero-coin seed into the physical
half. Unused seeds, failed coins and empty slots remain in the rejected half. -/
def Routes (b : Bool) (P : ∀ D : FieldData, D.Lab → Equiv.Perm (Suffix D 0)) : Prop :=
  (∀ (D : FieldData) (_ : 2<D.q) (γ α : D.Lab), 2*α=γ → slot D α=b →
    ∀ h t z, z (rejectionWire D 0)=false →
      (if P D γ (seed D h t)=z then (1:ℂ) else 0) =
        ∑ o : Out D, if physical D 0 γ o=z ∧ t=false ∧ sourceFor D γ α o=some h then 1 else 0) ∧
  (∀ (D : FieldData) (_ : 2<D.q) (γ : D.Lab), roots D γ b=∅ →
    ∀ h t (o : Out D), P D γ (seed D h t)≠physical D 0 γ o)

end GL2QFT.Circuits.Exceptional.Offers


