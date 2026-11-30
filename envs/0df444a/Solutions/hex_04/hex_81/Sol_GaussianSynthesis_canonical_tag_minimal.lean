-- Prove2me | solution 1 for GaussianSynthesis.canonical_tag_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T08:44:21.667798+00:00
-- url     : https://prove2.me/submissions/e2db855f-b5cc-4304-83d7-b9df1a106f1f

import Definitions.hex_08.hex_eb.Def_DyadicCertificates
import Definitions.hex_13.hex_77.Def_GaussianLattice
import Definitions.hex_86.hex_7c.Def_GaussianScalarCircuits
import Theorems.hex_16.hex_df.Thm_GaussianSynthesis_normalize_sound
import Theorems.hex_0c.hex_2f.Thm_GaussianSynthesis_normalize_canonical
import Theorems.hex_75.hex_93.Thm_GaussianSynthesis_normalizeCore_exponent_bound
import Theorems.hex_f1.hex_42.Thm_GaussianSynthesis_canonical_tags_equal
import Theorems.hex_1a.hex_c6.Thm_GaussianParity_SameValue_symm
import Theorems.hex_fc.hex_7e.Thm_GaussianParity_SameValue_trans


set_option autoImplicit true
open GaussianSynthesis
open GaussianParity
namespace GaussianSynthesis
theorem _root_.solution {x y : Fraction}
    (hx : Canonical x) (hxy : SameValue x y) : x.exponent ≤ y.exponent := by
  have he : x.exponent = (normalize y).exponent :=
    canonical_tags_equal hx (normalize_canonical y)
      (SameValue.trans hxy (SameValue.symm (normalize_sound y)))
  rw [he]
  exact normalizeCore_exponent_bound y.exponent y.numerator
end GaussianSynthesis
