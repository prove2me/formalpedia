-- Prove2me | solution 2 for GlobalTheory.FinDesc.spField_pt_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:34:33.319221+00:00
-- url     : https://prove2.me/submissions/1d771ca4-9672-4ca4-bbf2-41a3f5d88c2e

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSubextensionPoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CompHt GlobalTheory.AllWt
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinDesc
theorem _root_.solution (K : Type) [Field K] (a b : Sp K) : a = b := by
  exact Subsingleton.elim a b
