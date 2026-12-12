-- Prove2me | Definitions.hex_c0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOverOpenPartSubsetAbelianLocus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOverOpenPartSubsetAbelianLocus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T08:52:23.609112+00:00
-- url     : https://prove2.me/theorems/c00bd119-b00d-5885-87f4-1ba340262878
-- title:
--   Kernel Over Open Part Subset Abelian Locus
-- statement:
--   Definitions and structural lemmas for Kernel Over Open Part Subset Abelian Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelOverOpenPartSubsetAbelianLocus.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_58.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreeOrthogonalSupportAndSupISpecializes
import Definitions.hex_21.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSysFFMemFinitePerpProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
namespace GlobalTheory.UPoinc.KerAb
end GlobalTheory.UPoinc.KerAb


