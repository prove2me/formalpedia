-- Prove2me | solution 1 for GaussianSynthesis.normalize_canonical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.497676+00:00
-- url     : https://prove2.me/submissions/c2a6c8b1-c36b-40d5-b13c-0a1d9d6492d0

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
import Theorems.hex_c6.hex_fc.Thm_GaussianSynthesis_normalizeCore_canonical

set_option autoImplicit true
open GaussianSynthesis
open GaussianParity
namespace GaussianSynthesis
theorem _root_.solution (x : Fraction) : Canonical (normalize x) :=
  normalizeCore_canonical _ _
end GaussianSynthesis
