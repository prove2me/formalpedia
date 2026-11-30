-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Cl.pc_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:07.66177+00:00
-- url     : https://prove2.me/submissions/98ac3d3c-52c7-48c3-ad5a-c489221fbff5

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_93.hex_88.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDescPf
import Theorems.hex_60.hex_fc.Thm_LateralTheory_CohomologicalPurity_Cl_pull_pull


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
variable {q : ℕ} {X : Scheme.{0}} {U : X.Opens}
namespace LateralTheory.CohomologicalPurity.Cl
theorem _root_.solution (p : Pc U) (n i : ℤ) (s : Hs q (opn U) n i) :
    p.res q n i s = Hs.pull q (opnMap p.j.isoOpensRange.hom p.V _ (pc_le p)) n i (resO q U p.j.opensRange n i s) :=
  (pull_pull _ _ (Scheme.Hom.isoOpensRange_hom_ι p.j) _ _ _ _ _ _ n i s).symm
end LateralTheory.CohomologicalPurity.Cl
