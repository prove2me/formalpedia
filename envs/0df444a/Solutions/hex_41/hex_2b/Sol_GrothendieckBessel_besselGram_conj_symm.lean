-- Prove2me | solution 1 for GrothendieckBessel.besselGram_conj_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:25:36.126131+00:00
-- url     : https://prove2.me/submissions/e2761cff-af49-49ca-b3e4-327104cc7214

import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Definitions.hex_a5.hex_a7.Def_Lean_Code_AbstractBessel
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate
open GrothendieckBessel
universe u
namespace GrothendieckBessel
theorem _root_.solution
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) :
  ∀ j k, besselGram x k j = star (besselGram x j k) := by
  intro j k
  simp [besselGram]
end GrothendieckBessel
