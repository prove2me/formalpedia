-- Prove2me | Definitions.hex_6a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemHomAtGmap
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemHomAtGmap
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:16:23.466009+00:00
-- url     : https://prove2.me/theorems/6a49b9b1-d566-521a-9a62-1ff7e0b1c1f1
-- title:
--   Mem Hom At Gmap
-- statement:
--   Definitions and structural lemmas for Mem Hom At Gmap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemHomAtGmap.lean

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KerT.Bar
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open GlobalTheory.IndefiniteRowSideFullHecke.IndexExponentDegree (InBox)
section Box
variable {E : Type} [Field E] [NumberField E] [StarRing E] {a b : ℕ}
end Box
variable {X : Fields}
end GlobalTheory.KerT.Bar


