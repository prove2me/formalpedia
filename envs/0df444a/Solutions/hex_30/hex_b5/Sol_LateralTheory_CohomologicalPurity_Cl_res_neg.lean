-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.res_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:45:44.652141+00:00
-- url     : https://prove2.me/submissions/d648a3b0-fcf4-40ad-bac3-8b7cd3165963

import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Definitions.hex_4f.hex_36.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescOSepPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (q : ℕ) (i : ℤ) : ∀ s < 0, IsZero ((res _ (tw q i)).X s) := fun s hs => by
  unfold res; exact CochainComplex.isZero_of_isStrictlyGE _ 0 s hs
end LateralTheory.CohomologicalPurity.Cl
