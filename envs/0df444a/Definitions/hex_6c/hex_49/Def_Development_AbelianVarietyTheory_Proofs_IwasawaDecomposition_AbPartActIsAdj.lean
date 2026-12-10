-- Prove2me | Definitions.hex_6c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbPartActIsAdj
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbPartActIsAdj
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T12:07:41.774784+00:00
-- url     : https://prove2.me/theorems/6c49366d-636c-58de-a1e0-aa7657eab66f
-- title:
--   Ab Part Act Is Adj
-- statement:
--   Definitions and structural lemmas for Ab Part Act Is Adj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AbPartActIsAdj.lean

import Mathlib
import Definitions.hex_17.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RestrictionPoincareBundle
import Definitions.hex_63.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_TensPtsSt
import Definitions.hex_49.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RelAmpleOfAmpleOnClosedSubschemeLocalBase
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory.Vert GlobalTheory.LocM
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.LocM
open ReciprocityTheory.ChartRestriction.G.Out (RosatiAdj rosatiφ rosatiε)
open GlobalTheory.CechPic
end GlobalTheory.LocM


