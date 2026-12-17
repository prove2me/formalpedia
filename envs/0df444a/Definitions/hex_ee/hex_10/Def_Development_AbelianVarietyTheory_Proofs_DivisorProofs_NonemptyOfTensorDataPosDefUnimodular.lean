-- Prove2me | Definitions.hex_ee.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyOfTensorDataPosDefUnimodular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyOfTensorDataPosDefUnimodular
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:22:17.711768+00:00
-- url     : https://prove2.me/theorems/ee100d97-8bf7-5488-b38d-8b35643fbc4c
-- title:
--   Nonempty Of Tensor Data Pos Def Unimodular
-- statement:
--   Definitions and structural lemmas for Nonempty Of Tensor Data Pos Def Unimodular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyOfTensorDataPosDefUnimodular.lean

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_82.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgIdemBinv
import Definitions.hex_31.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjMumfordTensorPowerOfPosDef
import Definitions.hex_cd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPeriodsBalancedIntegralMatricesStatement
import Definitions.hex_d8.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordIsoPeriodsFactorTensorPolarisedStatement
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5e.hex_c5.Thm_GlobalTheory_Mum_Canon_isLB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
namespace GlobalTheory.Mum.PowLim.Rosati
open GlobalTheory.CechPic GlobalTheory.Mum.RosatiTens
variable {R : Type} [CommRing R] [IsDomain R] {Q : Data R} {D' : DegPre R} {r : ℕ}
  {pr : Fin r → (D'.P.A ⟶ Q.B)}
def pairQ (Q : Data R) (pr : Fin r → (D'.P.A ⟶ Q.B)) (M : Matrix (Fin r) (Fin r) ℤ) {X : Over (Spec (CommRingCat.of R))}
    (u v : X ⟶ D'.P.A) : Pic X.left :=
  ∑ i, ∑ j, M i j • lam (cls Q.M.L Q.M.isLB) (u ≫ pr i) (v ≫ pr j)
end GlobalTheory.Mum.PowLim.Rosati


