-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.exists_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:21:16.083903+00:00
-- url     : https://prove2.me/submissions/089a9d64-48b4-4527-a695-eaa40055718e

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_69.hex_75.Thm_GlobalTheory_ZH_TwSec_gs_term
import Theorems.hex_de.hex_3f.Thm_GlobalTheory_ZH_TwSec_tr_mg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {k : Type} [Field k] (Φ : FibPre k) (d : ℕ) (α : Φ.E.X)
variable {Φ d α}
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution {w : ∀ l, Γ(Φ.E.B.left, Φ.N₀.U l)} (h : Fam Φ.N₀.U (cP Φ d α) w) :
    ∃ φ : (Φ.H d).Sec, Φ.Pure α φ ∧ ∀ l, φ.f l = term Φ d α l (w l) := by
  refine ⟨Fam.sec (a := fun l => term Φ d α l (w l)) fun z l l' hl hl' => ?_, ?_, fun _ => rfl⟩
  · rw [gs_term Φ d α l _ z hl, gs_term Φ d α l' _ z hl', mul_left_comm, ← Units.val_mul, tr_mg Φ d α z l l' hl hl',
      h _ l l' hl hl', map_mul, Units.val_mul, ← _root_.mul_assoc, mul_comm _ (Units.val (Units.map _ _))]
    rfl
  · rintro β ⟨l, hl⟩
    by_contra hn
    exact hl ((WtPart.cf_mono (Φ.D.coord (Φ.ch l) (Φ.N₀.U l) (Φ.aff l) (Φ.le l)) β α _).trans
      (if_neg fun e => hn e.symm))
end GlobalTheory.ZH.TwSec
