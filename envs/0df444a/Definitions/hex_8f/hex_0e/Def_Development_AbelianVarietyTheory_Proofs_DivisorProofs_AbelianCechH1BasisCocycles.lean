-- Prove2me | Definitions.hex_8f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianCechH1BasisCocycles
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianCechH1BasisCocycles
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:24:09.577483+00:00
-- url     : https://prove2.me/theorems/8f0e2857-b630-5fa3-bc08-64830df94461
-- title:
--   Abelian Cech H1 Basis Cocycles
-- statement:
--   Definitions and structural lemmas for Abelian Cech H1 Basis Cocycles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianCechH1BasisCocycles.lean

import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_d5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeStructureSheafCohomologyNoetherianStatement
import Definitions.hex_b5.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictCapFBijective
import Definitions.hex_65.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCochainToPosetCochainMemCocyclesStatement
import Definitions.hex_eb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechOneCochainToPosetCochainCoboundaryExistsStatement
import Definitions.hex_be.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCechOneCocyclePosetOneCochainToCechCochainStatement
import Definitions.hex_55.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosetOneCochainToCechCochainCoboundaryStatement
import Definitions.hex_cf.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosetToCechCechToPosetCocycleEqStatement
import Definitions.hex_a1.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechToPosetPosetToCechSubCoboundaryStatement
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CechDR (HO1)
namespace GlobalTheory.CechFree
end GlobalTheory.CechFree


