-- Prove2me | Definitions.hex_c8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudExtensionInvariantFieldCoeffsUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RaynaudExtensionInvariantFieldCoeffsUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:25:22.528976+00:00
-- url     : https://prove2.me/theorems/c82576d3-415d-5d0d-836f-949529f8cf91
-- title:
--   Raynaud Extension Invariant Field Coeffs Unique
-- statement:
--   Definitions and structural lemmas for Raynaud Extension Invariant Field Coeffs Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RaynaudExtensionInvariantFieldCoeffsUnique.lean

import Mathlib
import Definitions.hex_60.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLieBasisCoeffsOfDerivationAffineOpen
import Definitions.hex_dd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieBasisDualPointsOfTangentModuleBasis
import Definitions.hex_12.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValueAtInvariantFieldTranslateSqZero
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValidGaugeImpliesValid
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Theorems.hex_1d.hex_54.Thm_GlobalTheory_KS_Kunneth_rsT_self
import Theorems.hex_e2.hex_12.Thm_GlobalTheory_KS_Square_rsT_self
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_KS_eq_of_rsT_eq
import Theorems.hex_e8.hex_7c.Thm_GlobalTheory_KS_rsT_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TangentOrigin
noncomputable section
namespace GlobalTheory.HxUniq
open GlobalTheory.KS (rsT_self eq_of_rsT_eq)
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
end GlobalTheory.HxUniq


