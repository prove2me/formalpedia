-- Prove2me | Definitions.hex_d0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLocalEquation
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorLocalEquation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:42:29.921484+00:00
-- url     : https://prove2.me/theorems/d04627a4-85b9-5afe-a163-63f887b4aa28
-- title:
--   Blowup Divisor Local Equation
-- statement:
--   Definitions and structural lemmas for Blowup Divisor Local Equation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlowupDivisorLocalEquation.lean

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_98.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdealOfFlatStalkPullbackStatement
import Definitions.hex_95.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuasiCompactQuasiSeparatedOverBaseStatement
import Definitions.hex_fe.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupStalkEtaleResidueUnramStatement
import Definitions.hex_51.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemStalkIdealOfCodimOneStatement
import Definitions.hex_96.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdealPowComapPrincipalStatement
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StalkIdealEqTopDimZeroStatement
import Definitions.hex_6c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupBoundaryDivisorCartierStatement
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.MixedLower
end GlobalTheory.MixedLower


