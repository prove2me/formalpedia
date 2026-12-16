-- Prove2me | Definitions.hex_2f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonomialTauParamsSymm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonomialTauParamsSymm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:10:11.532557+00:00
-- url     : https://prove2.me/theorems/2f3573f6-b1f9-5c0d-8a3f-612af53889c1
-- title:
--   Is Monomial Tau Params Symm
-- statement:
--   Definitions and structural lemmas for Is Monomial Tau Params Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonomialTauParamsSymm.lean

import Mathlib
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinHomIffLinEnd
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueAtEqUnitMul
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_7c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonomialTauOfPerFactor
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam
namespace GlobalTheory.MumFam
open InhTate
end GlobalTheory.MumFam
namespace GlobalTheory.MumFam
end GlobalTheory.MumFam
namespace GlobalTheory.MumFam
end GlobalTheory.MumFam
namespace GlobalTheory.MumFam
end GlobalTheory.MumFam


