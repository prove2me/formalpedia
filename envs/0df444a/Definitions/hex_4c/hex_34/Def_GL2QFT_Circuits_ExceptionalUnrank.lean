-- Prove2me | Definitions.hex_4c.hex_34.Def_GL2QFT_Circuits_ExceptionalUnrank
-- name    : GL2QFT_Circuits_ExceptionalUnrank
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T03:52:02.340838+00:00
-- url     : https://prove2.me/theorems/4c349e71-95e6-5781-bda2-dacef0eb0417
-- title:
--   Explicit unranking of exceptional source channels
-- statement:
--   Map a source rank back to the sorted principal pair or the smaller Frobenius-conjugate exponent. In each cyclic fibre a rank $j$ gives displacements $\pm(j+1)$ about its centre. Check the inverse rank to reject unused binary indices. The second Steinberg root is a half-period shift.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5, exceptional correction. The cyclic-distance sampler, rank inverse, and two-register reversible exchange implement the exceptional packet on the published GL2QFT representation codes.

import Definitions.hex_86.hex_7c.Def_GL2QFT_Circuits_ExceptionalOffers

noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
namespace GL2QFT.Circuits.Exceptional.Offers

def liftFibre (D : FieldData) (γ : D.Lab) (t : ZMod (D.q+1)) : D.Lab2 :=
  ((γ.val+(D.q-1)*t.val:ℕ):D.Lab2)

def principalRow (D : FieldData) (x y : D.Lab) : Option (Out D) :=
  if h : x.val<y.val then some (.inl (.inr (.inr (.inl ⟨(x,y),h⟩))))
  else if h : y.val<x.val then some (.inl (.inr (.inr (.inl ⟨(y,x),h⟩)))) else none

def cuspRow (D : FieldData) (x y : D.Lab2) : Option (Out D) :=
  let k := if x.val≤y.val then x else y
  if h : D.IsCuspLabel k then some (.inl (.inr (.inr (.inr ⟨k,h⟩)))) else none

/-- Reflect the displacement about the selected root, then canonicalize the
two possible orientations by the published exponent order. -/
def rawUnrank (D : FieldData) (γ α : D.Lab) : Channel D → Option (Out D)
  | .inl _ => some (.inl (.inl α))
  | .inr (.inl t) => some (.inl (.inr (.inl (if t then α+(((D.q-1)/2:ℕ):D.Lab) else α))))
  | .inr (.inr (.inl j)) =>
      let d : D.Lab := ((j.val+1:ℕ):D.Lab)
      principalRow D (α+d) (α-d)
  | .inr (.inr (.inr j)) =>
      let a : ZMod (D.q+1) := ((α.val+(slot D α).toNat:ℕ):ZMod (D.q+1))
      let d : ZMod (D.q+1) := ((j.val+1:ℕ):ZMod (D.q+1))
      cuspRow D (liftFibre D γ (a+d)) (liftFibre D γ (a-d))

/-- An unused binary rank is rejected by checking the inverse encoding. -/
def unrank (D : FieldData) (γ α : D.Lab) (j : Channel D) : Option (Out D) :=
  (rawUnrank D γ α j).filter (fun o => decide (sourceFor D γ α o=some j))

end GL2QFT.Circuits.Exceptional.Offers


