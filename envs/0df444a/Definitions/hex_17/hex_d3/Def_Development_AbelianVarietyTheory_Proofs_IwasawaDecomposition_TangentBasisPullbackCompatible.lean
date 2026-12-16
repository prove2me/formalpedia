-- Prove2me | Definitions.hex_17.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisPullbackCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TangentBasisPullbackCompatible
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:11:30.587772+00:00
-- url     : https://prove2.me/theorems/17d35975-c3df-591a-8816-5f0bca07c5e7
-- title:
--   Tangent Basis Pullback Compatible
-- statement:
--   Definitions and structural lemmas for Tangent Basis Pullback Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TangentBasisPullbackCompatible.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_c4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmpStOfSabExtNormalSt
import Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SabExtNormalStOfHomExtNormalSt
import Definitions.hex_68.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenImmersionQuasiFiniteLocusOfIsIntegral
import Definitions.hex_6e.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericFiberNormalReduced
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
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
open MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.FlagMod GlobalTheory.Reg
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.LieFrameField
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] (tK : SAB H (Sp K))
def ptMap {S : Type} [CommRing S] (y : Sp S ⟶ Sp K) : K →+* S := (Spec.preimage y).hom
end GlobalTheory.LieFrameField


