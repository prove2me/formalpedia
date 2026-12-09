-- Prove2me | Definitions.hex_bc.hex_34.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_DeformationRetractsOfKodairaSpencerZero
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_DeformationRetractsOfKodairaSpencerZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T19:02:29.026898+00:00
-- url     : https://prove2.me/theorems/bc3461cc-ddbe-5786-9d81-bbf120e19f22
-- title:
--   Deformation Retracts Of Kodaira Spencer Zero
-- statement:
--   Definitions and structural lemmas for Deformation Retracts Of Kodaira Spencer Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/DeformationRetractsOfKodairaSpencerZero.lean

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentCompatibility
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_Hypotheses2
import Definitions.hex_de.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentCompatibilityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DeRham
open GlobalTheory.Cris GlobalTheory.Published GlobalTheory.Published.AbelianDeRham TensorProduct
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]
end GlobalTheory.DeRham
namespace GlobalTheory.DeRham
open GlobalTheory.Cris GlobalTheory.Published GlobalTheory.Published.AbelianDeRham TensorProduct
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]
variable {C : Over (Sp (DualNumber R))} [GrpObj C] {φ : C.left ⟶ A.left} {j : A.left ⟶ C.left}
end GlobalTheory.DeRham
namespace GlobalTheory.DeRham
open GlobalTheory.Cris GlobalTheory.Published GlobalTheory.Published.AbelianDeRham TensorProduct
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]
end GlobalTheory.DeRham
namespace GlobalTheory.FlagTan
end GlobalTheory.FlagTan
end
end
section
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
end


