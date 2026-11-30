-- Prove2me | solution 1 for RamanujanNested.linearCoeff_bounded_tight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:28:21.298107+00:00
-- url     : https://prove2.me/submissions/9f6342b4-0822-46ad-84df-211b46f91046

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Theorems.hex_4a.hex_43.Thm_RamanujanNested_tightShift_seed_le
public import Theorems.hex_85.hex_4d.Thm_RamanujanNested_rollUp_linearCoeff_bounded_tight

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {m N : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hN : 2 * m ≤ N)
    (d : ℕ) :
    0 ≤ truncRadical (linearCoeff m N) d ∧
      truncRadical (linearCoeff m N) d ≤ N + tightShift m :=
  rollUp_linearCoeff_bounded_tight d m N 1 hm hm1 hN (by norm_num)
    (by linarith [tightShift_seed_le hm hm1])
end RamanujanNested
