-- Prove2me | Definitions.hex_27.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmIntOfSupLaws
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmIntOfSupLaws
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:12:20.443025+00:00
-- url     : https://prove2.me/theorems/275de47b-f7b8-5e1f-b8a8-e7ece4dc8508
-- title:
--   Adm Int Of Sup Laws
-- statement:
--   Definitions and structural lemmas for Adm Int Of Sup Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmIntOfSupLaws.lean

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanInfOfSpanTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.IntSup
open GlobalTheory.LiftLeaf GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open scoped TensorProduct
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  (Y : NExp D.R D.host D.what₂ D.LL0 N X)
end GlobalTheory.IntSup


