-- Prove2me | Definitions.hex_fd.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_MapsPt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_MapsPt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T13:48:10.449949+00:00
-- url     : https://prove2.me/theorems/fd2b8cfa-00d0-52ef-9595-66a61f4af297
-- title:
--   Maps Pt
-- statement:
--   Definitions and structural lemmas for Maps Pt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/ProjectiveLineFlags/MapsPt.lean

import Definitions.hex_b7.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_PsPair
import Definitions.hex_63.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_PhiCharacterResidues_ConjPlace
import Definitions.hex_a4.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DeterminantRepresentations_RepApi
import Definitions.hex_7c.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_PdMapAdj
import Definitions.hex_59.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_DetExt
import Definitions.hex_a4.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_ProjectiveLineFlags_CpSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws GlobalTheory.GalOfCusp


