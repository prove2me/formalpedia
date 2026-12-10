-- Prove2me | Definitions.hex_7d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseImageBoundaryPower
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseImageBoundaryPower
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T17:28:06.65447+00:00
-- url     : https://prove2.me/theorems/7d6a0357-fc6e-59eb-956f-61b1f8d23410
-- title:
--   Dense Image Boundary Power
-- statement:
--   Definitions and structural lemmas for Dense Image Boundary Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DenseImageBoundaryPower.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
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
namespace GlobalTheory.BlowSupp
end GlobalTheory.BlowSupp


