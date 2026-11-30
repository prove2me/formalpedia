-- Prove2me | solution 1 for P2M_BandParity_bandSum_re__97b3040ddadc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T23:12:29.548072+00:00
-- url     : https://prove2.me/submissions/afe260d1-81c1-4693-bc26-7e55484976ba

module
public import Definitions.hex_f7.hex_9c.Def_BandParity_Defs
public import Definitions.hex_5f.hex_08.Def_BandParity_Matching
public import Definitions.hex_e0.hex_04.Def_BandParity_Laws
public import Theorems.hex_89.hex_48.Thm_BandParity_re_add_gi_mul
public import Theorems.hex_ed.hex_88.Thm_BandParity_bandSum_eq

set_option autoImplicit true
@[expose] public section
public section
open BandParity
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {χ : MulChar (ZMod p) GaussianInt} (hχ : orderOf χ = 4)
include hχ
namespace BandParity
theorem _root_.solution (hp8 : p % 8 = 5) :
    (bandSum χ).re = ∑ u ∈ cls χ 1, parSign u * parSign (u ^ 2) := by
  rw [bandSum_eq hχ hp8, re_add_gi_mul]
end BandParity
