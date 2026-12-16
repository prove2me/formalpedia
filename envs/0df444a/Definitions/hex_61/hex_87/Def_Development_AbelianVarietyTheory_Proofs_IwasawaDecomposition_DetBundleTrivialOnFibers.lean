-- Prove2me | Definitions.hex_61.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBundleTrivialOnFibers
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetBundleTrivialOnFibers
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:38:52.663222+00:00
-- url     : https://prove2.me/theorems/618798d0-52b1-5bea-a06d-a764ad59fd75
-- title:
--   Det Bundle Trivial On Fibers
-- statement:
--   Definitions and structural lemmas for Det Bundle Trivial On Fibers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DetBundleTrivialOnFibers.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_c4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmpStOfSabExtNormalSt
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SabExtNormalStOfHomExtNormalSt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_6e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFiberNormalReduced
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_46.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisPullbackCompatibleStatement
import Definitions.hex_db.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetLieTrivializedByTangentBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.DetTriv
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.FlagMod GlobalTheory.Reg
attribute [local instance] Over.cartesianMonoidalCategory
end GlobalTheory.DetTriv


