-- Prove2me | Definitions.hex_a5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapToProjectiveSpace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicMapToProjectiveSpace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:48:56.836267+00:00
-- url     : https://prove2.me/theorems/a522ad08-39ca-5efa-ba89-e338c578b9aa
-- title:
--   Holomorphic Map To Projective Space
-- statement:
--   Definitions and structural lemmas for Holomorphic Map To Projective Space, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicMapToProjectiveSpace.lean

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_23.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnimodularSolCoords
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticMapTangentDifferential
import Definitions.hex_1d.hex_92.Def_GroundTheory_GlobalFields_ComplexMultiplication_EllipticRational
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
import Definitions.hex_b8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationRingStalk
import Definitions.hex_af.hex_76.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEqLatticeCurve
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open Filter Polynomial
open GlobalTheory.WeierstrassCurve (affineX affineY)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ProjHol
open GroundTheory.Global.Elliptic
variable (Λ : PeriodPair) {Ω : ℂ} (W : WeierstrassCurve ℂ)
def IsEvalAt (Ω z : ℂ) (e : W.toAffine.CoordinateRing →+* ℂ) : Prop :=
  (∀ r, e (algebraMap ℂ _ r) = r) ∧ e (affineX W) = Λ.weierstrassP z / Ω ^ 2 ∧
    e (affineY W) = Λ.derivWeierstrassP z / (2 * Ω ^ 3)
end GlobalTheory.ProjHol
end
end
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory.CMTorsion
open GlobalTheory.WeierstrassCurve (scheme toSpec mapHom)
namespace GlobalTheory.CMTorsion
open Filter Topology GlobalTheory.ProjHol
end GlobalTheory.CMTorsion


