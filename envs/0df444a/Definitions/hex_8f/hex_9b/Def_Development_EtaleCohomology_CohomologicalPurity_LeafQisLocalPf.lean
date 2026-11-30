-- Prove2me | Definitions.hex_8f.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafQisLocalPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafQisLocalPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:56.249571+00:00
-- url     : https://prove2.me/theorems/8f9bef4b-b9ba-54aa-ad53-8d105ca81291
-- title:
--   Leaf Qis Local Pf
-- statement:
--   Definitions and structural lemmas for Leaf Qis Local Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean

import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.QisLocalPf
variable (R : Type) [CommRing R]
abbrev Fsh := presheafToSheaf Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R))
instance wlb : Scheme.etaleTopology.{0}.WEqualsLocallyBijective (ModuleCat.{1} (ULift.{1} R)) := by
  have : EssentiallySmall.{1} Scheme.{0} := inferInstance
  infer_instance
instance ph : (Fsh R).PreservesHomology := by
  have : EssentiallySmall.{1} Scheme.{0} := inferInstance
  infer_instance
end LateralTheory.CohomologicalPurity.QisLocalPf


