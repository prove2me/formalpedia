-- Prove2me | Definitions.hex_a9.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_KBridgeOfKPublished
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_KBridgeOfKPublished
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T18:06:55.606908+00:00
-- url     : https://prove2.me/theorems/a9856bfd-bcee-534e-94d2-241dfdb7ff78
-- title:
--   KBridge Of KPublished
-- statement:
--   Definitions and structural lemmas for KBridge Of KPublished, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TensorHomCubes/KBridgeOfKPublished.lean

import Definitions.hex_75.hex_9d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KAcyclicHomology
import Definitions.hex_39.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_GrpHComp
import Definitions.hex_89.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_DedekindSR
import Definitions.hex_a1.hex_2d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_KArith
import Definitions.hex_fd.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensSurj
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_0a.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory NumberField IsDedekindDomain UpperTheory.V.KL UpperTheory.V.Published
open scoped TensorProduct
open ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.GaloisCohomology
namespace UpperTheory.V.K
end UpperTheory.V.K
namespace UpperTheory.V
structure Published.KPublished : Prop where
  plusExists : KPlusExists
  acyclicHomology : KAcyclicHomology
  milnor : KMilnor
  hurewicz : KHurewicz
  stability : KStability
  finGen : KFinGen
  borelRank : KBorelRank
  dwyerFriedlander : KDwyerFriedlander
end UpperTheory.V
end


