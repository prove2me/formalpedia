-- Prove2me | Definitions.hex_c8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRefinedFanLocal
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationRefinedFanLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:36:07.647243+00:00
-- url     : https://prove2.me/theorems/c8f43deb-a5ad-5036-ab05-8a5ada61224c
-- title:
--   Polarization Refined Fan Local
-- statement:
--   Definitions and structural lemmas for Polarization Refined Fan Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationRefinedFanLocal.lean

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_fe.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSymmetricFormAlongDvr
import Definitions.hex_f0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizedFanTorsionRank
import Definitions.hex_99.hex_da.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalOrderBoundaryFormEq
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_CommutativeAlgebra_CompletionDVR
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPsiCoordOfIsPsiCoord
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
namespace GlobalTheory.MonoAlongTraits
variable {R : Type} [CommRing R]
def numer {X : Type} [AddCommGroup X] {ι : Type} [Fintype ι] (b : ι → X) (r : X → R) (a : ι → ι → ℤ) : R :=
  ∏ i, ∏ j, r (b i + b j) ^ (a i j).toNat * (r (b i) * r (b j)) ^ (-a i j).toNat
def denom {X : Type} [AddCommGroup X] {ι : Type} [Fintype ι] (b : ι → X) (r : X → R) (a : ι → ι → ℤ) : R :=
  ∏ i, ∏ j, (r (b i) * r (b j)) ^ (a i j).toNat * r (b i + b j) ^ (-a i j).toNat
end GlobalTheory.MonoAlongTraits
namespace GlobalTheory.MonoAlongTraits
end GlobalTheory.MonoAlongTraits


