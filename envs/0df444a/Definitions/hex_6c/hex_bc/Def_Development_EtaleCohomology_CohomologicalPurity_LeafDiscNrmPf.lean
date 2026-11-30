-- Prove2me | Definitions.hex_6c.hex_bc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscNrmPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafDiscNrmPf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:50.152528+00:00
-- url     : https://prove2.me/theorems/6cbc240a-7bd7-51f6-83fc-f19eaa2bca47
-- title:
--   Leaf Disc Nrm Pf
-- statement:
--   Definitions and structural lemmas for Leaf Disc Nrm Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafDiscNrmPf.lean

import Definitions.hex_f1.hex_7a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDiscPf
import Definitions.hex_30.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainExistsOfEvalData
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.Cl.DiscNrmPf
def up {P : PSh} {U : Scheme.{0}} {p q : ℕ} (x : Sx (disc.obj P) p U) : Sx (disc.obj P) q U := x
end LateralTheory.CohomologicalPurity.Cl.DiscNrmPf
namespace LateralTheory.CohomologicalPurity.Cl
end LateralTheory.CohomologicalPurity.Cl


