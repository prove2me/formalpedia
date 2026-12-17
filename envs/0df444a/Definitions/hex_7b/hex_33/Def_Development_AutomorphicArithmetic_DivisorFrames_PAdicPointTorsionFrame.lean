-- Prove2me | Definitions.hex_7b.hex_33.Def_Development_AutomorphicArithmetic_DivisorFrames_PAdicPointTorsionFrame
-- name    : Development_AutomorphicArithmetic_DivisorFrames_PAdicPointTorsionFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:37:48.987745+00:00
-- url     : https://prove2.me/theorems/7b338abc-551e-5931-9152-fd6f7fbf30b5
-- title:
--   PAdic Point Torsion Frame
-- statement:
--   Definitions and structural lemmas for PAdic Point Torsion Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PAdicPointTorsionFrame.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_61.hex_24.Def_Development_AutomorphicArithmetic_DivisorFrames_AlgebraicPAdicPointLifts
import Definitions.hex_67.hex_48.Def_Development_AutomorphicArithmetic_DivisorFrames_LevelReductionTorsionCharacter
import Definitions.hex_7a.hex_78.Def_Development_AutomorphicArithmetic_DivisorFrames_WeilPairingLabelsTorsionPoints
import Definitions.hex_24.hex_64.Def_Development_AutomorphicArithmetic_DivisorFrames_TateModulePairingCongruence
import Definitions.hex_7b.hex_70.Def_Development_AutomorphicArithmetic_DivisorFrames_TangentBasisLieCoordinates
import Definitions.hex_83.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLatticeSpansStatement
import Theorems.hex_24.hex_a2.Thm_GlobalTheory_AdicCompl_isAdicComplete
import Theorems.hex_8b.hex_10.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_isAdicComplete
import Theorems.hex_d5.hex_1f.Thm_GlobalTheory_PadicComplexHost_isAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.FlatModel GlobalTheory.RootFrame
open scoped NNReal
attribute [local instance] algPadicInt algPadicField towerPadic factPadic GlobalTheory.PadicComplexHost.isAdicComplete


