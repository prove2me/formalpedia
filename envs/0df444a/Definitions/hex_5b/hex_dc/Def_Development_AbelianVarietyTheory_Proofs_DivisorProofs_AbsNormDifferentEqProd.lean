-- Prove2me | Definitions.hex_5b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormDifferentEqProd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormDifferentEqProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:53:37.731008+00:00
-- url     : https://prove2.me/theorems/5bdcf46f-c8eb-5f8d-8fd4-b76fca9d8984
-- title:
--   Abs Norm Different Eq Prod
-- statement:
--   Definitions and structural lemmas for Abs Norm Different Eq Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormDifferentEqProd.lean

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_aa.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeFunctionalEquationAbs_56207734e1ed91e8
import Definitions.hex_f1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLocalGaussSumNormSqEqAbsNormPowStatement
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps
open Formalism.L2.Host (unif atFin unif_spec IsUnitAt)
namespace GlobalTheory.HeckeEpsAbs
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.HeckeEpsAbs
namespace GlobalTheory.Published
open GlobalTheory.HeckeEpsAbs
end GlobalTheory.Published


