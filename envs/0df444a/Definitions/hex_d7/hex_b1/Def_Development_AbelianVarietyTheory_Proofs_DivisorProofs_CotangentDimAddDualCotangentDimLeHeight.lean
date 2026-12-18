-- Prove2me | Definitions.hex_d7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentDimAddDualCotangentDimLeHeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentDimAddDualCotangentDimLeHeight
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-17T23:56:25.286492+00:00
-- url     : https://prove2.me/theorems/d7b16741-ca52-5845-a1ef-ce51ab05764d
-- title:
--   Cotangent Dim Add Dual Cotangent Dim Le Height
-- statement:
--   Definitions and structural lemmas for Cotangent Dim Add Dual Cotangent Dim Le Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CotangentDimAddDualCotangentDimLeHeight.lean

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_f6.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobTwistBaseChangeHomApp
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentDimsLeHeight
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeFrobeniusKernelIdealLeFrobeniusKernelIdeStatement
import Definitions.hex_81.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMapEqSelfOfInjectiveFiniteHopfStatement
import Definitions.hex_96.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulPMemFrobeniusKernelOfVerschiebungEqZeroStatement
import Definitions.hex_2d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusDualAddFinrankKerVerschiebungStatement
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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory


