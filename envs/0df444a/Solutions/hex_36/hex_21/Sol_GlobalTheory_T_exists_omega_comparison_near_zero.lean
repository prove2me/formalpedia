-- Prove2me | solution 1 for GlobalTheory.T.exists_omega_comparison_near_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T00:59:46.294265+00:00
-- url     : https://prove2.me/submissions/ec2c0668-212f-4294-af70-55ab29e59f11

import Mathlib
import Definitions.hex_05.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOmegaComparisonNearZero
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_50.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOmegaComparisonNearZeroStatement
import Theorems.hex_45.hex_ad.Thm_GlobalTheory_OpenOmega_exists_isOmega_of_isOpenNearZero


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [IsDomain R] [CharZero R] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (GG : PDivGroup p R) (θ : TorsionMap G GG), θ.IsOpenNearZero → ∃ c : Pdiv.omega G →ₗ[R] GG.omega, θ.IsOmega c := by
  first | exact @GlobalTheory.OpenOmega.exists_isOmega_of_isOpenNearZero | exact GlobalTheory.OpenOmega.exists_isOmega_of_isOpenNearZero | (intros; apply GlobalTheory.OpenOmega.exists_isOmega_of_isOpenNearZero <;> assumption)
end _root_.GlobalTheory.T
