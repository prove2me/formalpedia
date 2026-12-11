-- Prove2me | Definitions.hex_6d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeIntStalkOfArithBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeIntStalkOfArithBase
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:46:34.067082+00:00
-- url     : https://prove2.me/theorems/6d866fd1-f63a-5b21-b0ad-7387db44059d
-- title:
--   Ess Finite Type Int Stalk Of Arith Base
-- statement:
--   Definitions and structural lemmas for Ess Finite Type Int Stalk Of Arith Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EssFiniteTypeIntStalkOfArithBase.lean

import Definitions.hex_fd.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotOrdGeOfNotMem
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.ZH.RatModel
end GlobalTheory.ZH.RatModel


