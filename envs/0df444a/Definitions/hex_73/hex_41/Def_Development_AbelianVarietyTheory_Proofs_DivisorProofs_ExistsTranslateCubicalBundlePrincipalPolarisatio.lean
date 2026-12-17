-- Prove2me | Definitions.hex_73.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateCubicalBundlePrincipalPolarisatio
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateCubicalBundlePrincipalPolarisatio
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:30:28.604257+00:00
-- url     : https://prove2.me/theorems/73410937-8980-51c2-abbb-f7f8b401c280
-- title:
--   Exists Translate Cubical Bundle Principal Polarisatio
-- statement:
--   Definitions and structural lemmas for Exists Translate Cubical Bundle Principal Polarisatio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTranslateCubicalBundlePrincipalPolarisatio.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ec.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitClosed
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGenTransl
import Definitions.hex_e4.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalSymmetricStructureOfGenericSymmetriStatement
import Definitions.hex_9e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleGenericFibreExtendsOverDvrStatement
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricOfLineBundleIsoPullGroupHomStatement
import Definitions.hex_25.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoMumfordOfGenericExtensionStatement
import Definitions.hex_1a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsRigidTranslatePrincipalPolarisationOrderTw
import Definitions.hex_56.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSquareUnique
import Definitions.hex_c9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegDataFiniteUnramified
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.GenTranslPkg
open GlobalTheory.RigidTranslate GlobalTheory.PolTranslate GlobalTheory.GenTransl
variable {R : Type} [CommRing R] [IsDomain R]
def genPoint (G : Over (Sp R)) (a : Over.mk (jK R) ⟶ G) :
    𝟙_ (Over (Sp (FractionRing R))) ⟶ (Over.pullback (jK R)).obj G :=
  Over.homMk (pullback.lift a.left (𝟙 _) (by rw [Category.id_comp]; exact Over.w a)) (pullback.lift_snd _ _ _)
end GlobalTheory.GenTranslPkg


