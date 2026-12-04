-- Prove2me | Definitions.hex_97.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusTorsionPointStandardAlternatingForm
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusTorsionPointStandardAlternatingForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:07:45.519162+00:00
-- url     : https://prove2.me/theorems/9792ea17-c15d-58d2-a7e1-f0ce8cca6899
-- title:
--   Exists Torus Torsion Point Standard Alternating Form
-- statement:
--   Definitions and structural lemmas for Exists Torus Torsion Point Standard Alternating Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTorusTorsionPointStandardAlternatingForm.lean

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KfBijective
import Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusPoint
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_46.hex_36.Thm_GlobalTheory_Published_AbMulNSt_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
open GlobalTheory.UT GlobalTheory.ZH.ClassWeight
noncomputable section
namespace GlobalTheory.ZH.PerpCharacter
open GlobalTheory.ZH.TorusPerp GlobalTheory.ZH.PerpTorus
end GlobalTheory.ZH.PerpCharacter
end


