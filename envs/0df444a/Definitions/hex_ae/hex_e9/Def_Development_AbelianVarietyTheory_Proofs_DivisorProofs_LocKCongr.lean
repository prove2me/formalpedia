-- Prove2me | Definitions.hex_ae.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKCongr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKCongr
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:18:40.015837+00:00
-- url     : https://prove2.me/theorems/aee97a12-ffd8-56d9-a640-cc803198ff8c
-- title:
--   Loc KCongr
-- statement:
--   Definitions and structural lemmas for Loc KCongr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocKCongr.lean

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HeckeEps
open Formalism.L2.Host (atFin unif IsUnitAt)
namespace GlobalTheory.GaussModulus
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.GaussModulus
end


