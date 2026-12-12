-- Prove2me | Definitions.hex_df.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatPosDefAddNsmulPosDefHermitianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatPosDefAddNsmulPosDefHermitianStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:14:50.678524+00:00
-- url     : https://prove2.me/theorems/dfb88817-6b8e-5965-ab54-6321a1e5d6a5
-- title:
--   Exists Nat Pos Def Add Nsmul Pos Def Hermitian Statement
-- statement:
--   Definitions and structural lemmas for Exists Nat Pos Def Add Nsmul Pos Def Hermitian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNatPosDefAddNsmulPosDefHermitianStatement.lean

import Mathlib
import Definitions.hex_3a.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatPosDefAddNsmulPosDefHermitian
import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory


