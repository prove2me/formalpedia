-- Prove2me | Definitions.hex_57.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:15:07.779818+00:00
-- url     : https://prove2.me/theorems/57d763c0-6ce3-52c1-a515-4779fe780b8a
-- title:
--   Is Rem
-- statement:
--   Definitions and structural lemmas for Is Rem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRem.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HeatRatio
variable {R : Type} [CommRing R] [IsDomain R] (Q : DegPre R)
def IsRatio {N : ℕ} {α : Q.X} (σ σ' : Q.SecB N α) (U : Q.P.A.left.Opens) (f : Γ(Q.P.A.left, U)) : Prop :=
  ∀ z ∈ U, ∀ J, Good Q.P.L z J →
    IsUnit (sval σ' (𝟙 _) z J) ∧ sval σ (𝟙 _) z J = gs (𝟙 _) z U f * sval σ' (𝟙 _) z J
def IsRem {N : ℕ} {α : Q.X} (σ' σp σp' : Q.SecB N α) (U : Q.P.A.left.Opens) (f g : Γ(Q.P.A.left, U)) : Prop :=
  ∀ z ∈ U, ∀ J, Good Q.P.L z J →
    sval σp (𝟙 _) z J = gs (𝟙 _) z U f * sval σp' (𝟙 _) z J + gs (𝟙 _) z U g * sval σ' (𝟙 _) z J
end GlobalTheory.HeatRatio


