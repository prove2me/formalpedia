-- Prove2me | Definitions.hex_58.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRaynaudPointUnitPartCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRaynaudPointUnitPartCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:15:51.354805+00:00
-- url     : https://prove2.me/theorems/588fee3d-9ea0-52ad-97bd-fa1de3f3f74a
-- title:
--   Exists Raynaud Point Unit Part Coordinates
-- statement:
--   Definitions and structural lemmas for Exists Raynaud Point Unit Part Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRaynaudPointUnitPartCoordinates.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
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
open ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
namespace GlobalTheory.UnitPartPt
variable {R : Type} [CommRing R] [IsDomain R]
variable (Q : DegPre R)
def vφ (mu χ : Q.X) : ((PUnit ⊕ PUnit) ⊕ PUnit) ⊕ PUnit → ((𝟙_ (Over (Sp R))).left ⟶ Q.P.A.left) :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => (Q.c (mu + χ)).left) (fun _ => (Q.c mu).left)) (fun _ => (Q.c χ).left))
    (fun _ => eSec Q.P.A)
def vε : ((PUnit ⊕ PUnit) ⊕ PUnit) ⊕ PUnit → ℤ :=
  Sum.elim (Sum.elim (Sum.elim (fun _ => -1) (fun _ => -(-1))) (fun _ => -(-1))) (fun _ => -1)
def vgen (ψ₀ : ∀ χ : Q.X, LB.Gen (LB.LinComb Q.P.L (K := PUnit) (fun _ => (Q.c χ).left) fun _ => -1))
    (mu χ : Q.X) : LB.Gen (LB.LinComb Q.P.L (vφ Q mu χ) (vε)) :=
  LB.mulGen Q.P.L _ _ _ _ (LB.mulGen Q.P.L _ _ _ _ (LB.mulGen Q.P.L _ _ _ _ (ψ₀ (mu + χ))
    (LB.invGen Q.P.L _ _ (ψ₀ mu))) (LB.invGen Q.P.L _ _ (ψ₀ χ))) (LB.invGen Q.P.L _ _ Q.rig)
end GlobalTheory.UnitPartPt
namespace GlobalTheory.UnitPartPt
variable {R : Type} [CommRing R] [IsDomain R] {Q : DegPre R}
section
variable (ψ₀ : ∀ χ : Q.X, LB.Gen (LB.LinComb Q.P.L (K := PUnit) (fun _ => (Q.c χ).left) fun _ => -1))
end
end GlobalTheory.UnitPartPt
namespace GlobalTheory.UnitPartPt
end GlobalTheory.UnitPartPt


