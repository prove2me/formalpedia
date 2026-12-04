-- Prove2me | Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:27:47.744387+00:00
-- url     : https://prove2.me/theorems/e220fdca-e7b3-54a8-ad4e-2451b3e64454
-- title:
--   Monodromy Trivial Everywhere
-- statement:
--   Definitions and structural lemmas for Monodromy Trivial Everywhere, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonodromyTrivialEverywhere.lean

import Mathlib
import Definitions.hex_30.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAttachedHodge
import Definitions.hex_71.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjPlMemPlacesOver
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_51.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoMonodromyOfInertiaSeparableCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleLocal GlobalTheory.TypeLeaf
noncomputable section
namespace GlobalTheory.GoodRowMono
variable (D : D7)
variable {D}
end GlobalTheory.GoodRowMono


