-- Prove2me | Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VENatEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_VENatEqZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:21:16.217873+00:00
-- url     : https://prove2.me/theorems/49ebafec-dd08-5211-988f-fd091a11ab9c
-- title:
--   VENat Eq Zero
-- statement:
--   Definitions and structural lemmas for VENat Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VENatEqZero.lean

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_a8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexMulMeasure
import Definitions.hex_e2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdResQZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.HL
namespace GlobalTheory.TypeUnifProd
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable def placesOf {D : D7} (Z : LocDat D) : Places D.host.F D.host.E D.conjF where
  quad := D.sp.cm.deg2
  loc := D.s.atP
  L := fun p => (Z.M p).L
  L_cj := Z.hcj
end GlobalTheory.TypeUnifProd


