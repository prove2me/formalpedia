-- Prove2me | solution 1 for GlobalTheory.T.torsion_chart_spreads_to_finite_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:12:38.928699+00:00
-- url     : https://prove2.me/submissions/2727d6e3-7ead-4472-9456-66a4c6f7da95

import Mathlib
import Definitions.hex_f6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionChartSpreadsToFiniteFree
import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_e6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionChartSpreadsToFiniteFreeStatement
import Theorems.hex_7b.hex_2b.Thm_GlobalTheory_OrdLocProd_ord_isLocalizedModule
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers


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
theorem _root_.solution : ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K] [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G], IsSemiAbelian G → ∀ (N : ℕ), N ≠ 0 → ∀ (q : PrimeSpectrum R) (c : PreChart G N q), c.IsGrp → ∃ (F : Type) (_ : AddCommGroup F) (_ : Module R F) (_ : Module (Localization.Away c.r) F) (_ : IsScalarTower R (Localization.Away c.r) F) (_ : Module.Finite (Localization.Away c.r) F) (_ : Module.Free (Localization.Away c.r) F) (ϕ : ord G N K →ₗ[R] F), IsLocalizedModule (Submonoid.powers c.r) ϕ := by
  first | exact @GlobalTheory.OrdLocProd.ord_isLocalizedModule | exact GlobalTheory.OrdLocProd.ord_isLocalizedModule | (intros; apply GlobalTheory.OrdLocProd.ord_isLocalizedModule <;> assumption)
end _root_.GlobalTheory.T
