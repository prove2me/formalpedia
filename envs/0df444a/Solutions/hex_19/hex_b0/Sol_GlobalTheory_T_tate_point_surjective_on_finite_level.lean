-- Prove2me | solution 1 for GlobalTheory.T.tate_point_surjective_on_finite_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:34:37.798247+00:00
-- url     : https://prove2.me/submissions/3922777c-8e9e-4ebf-b301-540057046dfc

import Mathlib
import Definitions.hex_8e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TatePointSurjectiveOnFiniteLevel
import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_ca.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TatePointSurjectiveOnFiniteLevelStatement
import Theorems.hex_62.hex_dc.Thm_GlobalTheory_GroupBplus_Closed_tatePt_tau_surjective
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw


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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {t : SAB H (Sp k)} {p : ℕ} [Fact p.Prime] {GG : PDivGroup p k} (tw : GG.TorsionTower t.G) (I : GeomTate Dw t), ∀ (n : ℕ) (K : Type) [Field K] [Algebra k K] (φ : GG.A n →ₐ[k] K), ∃ x : Dw.La, tatePt (tau tw I x) n K = φ := by
  first | exact @GlobalTheory.GroupBplus.Closed.tatePt_tau_surjective | exact GlobalTheory.GroupBplus.Closed.tatePt_tau_surjective | (intros; apply GlobalTheory.GroupBplus.Closed.tatePt_tau_surjective <;> assumption)
end _root_.GlobalTheory.T
