-- Prove2me | Definitions.hex_91.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertExistsLineBundlePosDefHermitian
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertExistsLineBundlePosDefHermitian
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:11:50.687188+00:00
-- url     : https://prove2.me/theorems/916d5fe8-8ca1-5d24-947c-07dd9bc8bfc1
-- title:
--   Appell Humbert Exists Line Bundle Pos Def Hermitian
-- statement:
--   Definitions and structural lemmas for Appell Humbert Exists Line Bundle Pos Def Hermitian, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AppellHumbertExistsLineBundlePosDefHermitian.lean

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_5f.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAHOfIsFactorAH
import Definitions.hex_15.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannTheoremNonprincipalPolarisedTorusStatement
import Definitions.hex_fa.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DifferentiableOnProdOfForall
import Definitions.hex_1d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaNonvanishingBundleGenerated
import Definitions.hex_ec.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeMapGivesHomomorphism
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.TorusRM
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AHPos
end GlobalTheory.AHPos


