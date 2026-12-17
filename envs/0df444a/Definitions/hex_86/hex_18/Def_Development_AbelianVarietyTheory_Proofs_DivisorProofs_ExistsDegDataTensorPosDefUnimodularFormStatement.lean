-- Prove2me | Definitions.hex_86.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegDataTensorPosDefUnimodularFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegDataTensorPosDefUnimodularFormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:35:11.639048+00:00
-- url     : https://prove2.me/theorems/86181362-4c4c-571a-b09e-26ee3bbd3d7c
-- title:
--   Exists Deg Data Tensor Pos Def Unimodular Form Statement
-- statement:
--   Definitions and structural lemmas for Exists Deg Data Tensor Pos Def Unimodular Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDegDataTensorPosDefUnimodularFormStatement.lean

import Mathlib
import Definitions.hex_27.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegDataTensorPosDefUnimodularForm
import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum


