-- Prove2me | Definitions.hex_0e.hex_5f.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_CycDefs
-- name    : ReciprocityTheory_ClassFieldTheory_LocalClassField_CycDefs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T15:56:17.963228+00:00
-- url     : https://prove2.me/theorems/0e5f1e43-ac63-54cd-92ad-a1f389f7e5c8
-- title:
--   Cyc Defs
-- statement:
--   Definitions and structural lemmas for Cyc Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/CycDefs.lean

import Mathlib
import Definitions.hex_dc.hex_0e.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecPairDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.DiscreteGroups.LocalClassField
open _root_.Neutral.B1 Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev Q0 : IntermediateField ℚ_[p] (PadicAlgCl p) := ⊥
def Lk (k : ℕ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] {z : PadicAlgCl p | z ^ (p ^ k) = 1}
variable {p}
def cycH (g : GK p (Q0 p)) (η : PadicAlgCl p) (c n : ℕ) : (PadicAlgCl p)[X] :=
  ∑ j ∈ Finset.range n, C ((g ^ j) η) * ∑ i ∈ Finset.range (c ^ j), X ^ i
def cycY (g : GK p (Q0 p)) (η z : PadicAlgCl p) (c n : ℕ) : PadicAlgCl p :=
  ∑ j ∈ Finset.range n, (g ^ j) η * (z ^ (c ^ j) - 1)
def normQ (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (a : Kˣ) : PadicAlgCl p :=
  ((Additive.toMul (normHom p (Q0 p) K (ofK p K (Additive.ofMul a))) : (PadicAlgCl p)ˣ) : PadicAlgCl p)
end
end ReciprocityTheory.DiscreteGroups.LocalClassField


