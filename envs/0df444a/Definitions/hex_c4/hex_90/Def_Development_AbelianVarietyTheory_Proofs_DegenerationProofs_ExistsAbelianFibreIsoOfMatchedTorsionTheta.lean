-- Prove2me | Definitions.hex_c4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAbelianFibreIsoOfMatchedTorsionTheta
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAbelianFibreIsoOfMatchedTorsionTheta
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:07:59.783133+00:00
-- url     : https://prove2.me/theorems/c49005da-3943-53cc-87c2-1f06b51a7e9a
-- title:
--   Exists Abelian Fibre Iso Of Matched Torsion Theta
-- statement:
--   Definitions and structural lemmas for Exists Abelian Fibre Iso Of Matched Torsion Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsAbelianFibreIsoOfMatchedTorsionTheta.lean

import Mathlib
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_0d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsIsSymplecticFamilySpan
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.Ex.AbPartIso
namespace GlobalTheory.Ex.FibIso
def Reads {F : Type} [Field F] (B : NumB F) (Q : PolAV (Sp F)) (E : B.A ≃* (baseOver (Sp F) ⟶ Q.A)) : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∀ b b' : B.A, b ^ k = 1 → b' ^ k = 1 →
    WeilIs Q.A Q.L k (E b) (E b') (unitOn (B.weil k b b'))) ∧
  ∀ m : ℕ, Odd m → (m : F) ≠ 0 → ∀ (Ix : Type) (b : Ix → B.A), (∀ i, b i ^ m ^ 2 = 1) →
    IsThetaPt Q m (fun i => E (b i)) (fun i => fnOf (B.uth m (b i) 1))
end GlobalTheory.Ex.FibIso


