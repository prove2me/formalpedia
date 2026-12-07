-- Prove2me | Definitions.hex_db.hex_d0.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AmpleVanishingSym
-- name    : Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AmpleVanishingSym
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T19:24:31.093432+00:00
-- url     : https://prove2.me/theorems/dbd035ce-0532-5561-91d8-fbffc2ab40ba
-- title:
--   Ample Vanishing Sym
-- statement:
--   Definitions and structural lemmas for Ample Vanishing Sym, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/AmpleVanishingSym.lean

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_72.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianAmpleAcyclic_f14d41647592b328
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory.AmpleSym
def AmpleVanishingSym : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (A : Over (Sp K)) [GrpObj A], IsAbelianScheme A →
    ∀ L : LB A.left, L.IsLB → Out.RelAmple A L → Out.Sym A L → GlobalTheory.CxForm.IsRelAcyclic A.hom A.hom L
end GlobalTheory.AmpleSym


