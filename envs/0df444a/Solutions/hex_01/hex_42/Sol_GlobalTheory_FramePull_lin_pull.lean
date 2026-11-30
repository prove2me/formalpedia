-- Prove2me | solution 1 for GlobalTheory.FramePull.lin_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:30:49.886679+00:00
-- url     : https://prove2.me/submissions/59bd4a59-84ed-452c-9840-a73388f5fc6f

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Theorems.hex_c6.hex_e3.Thm_GlobalTheory_FramePull_lin_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S : Scheme.{0}} {G : Over S} {L : LB G.left} {N : ℕ}
namespace GlobalTheory.FramePull
theorem _root_.solution {T T' : Over S} (u : T' ⟶ T) {n : ℕ} {b : Fin n → LB.Sec (LPow G L (N : ℤ) T)}
    {b' : Fin n → LB.Sec (LPow G L (N : ℤ) T')} {s s'} (hb : ∀ i, IsPull u (b i) (b' i)) (hs : IsPull u s s')
    {c : Fin n → Γ(T.left, ⊤)} (H : Lin G L N (𝟙 T) b c s) :
    Lin G L N (𝟙 T') b' (fun i => u.left.appTop.hom (c i)) s' := by
  rw [lin_iff] at H ⊢
  intro W r z J hJ
  rw [hs W r z J hJ, H W _ z J hJ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb i W _ z J hJ, id_whiskerRight, id_whiskerRight, Over.id_left, Over.id_left, Category.comp_id, Category.comp_id,
    Category.assoc, ← Over.comp_left, whiskerRight_fst, Over.comp_left, ← Category.assoc]
  exact congrArg (· * _) (gs_pull _ u.left z ⊤ trivial _).symm
end GlobalTheory.FramePull
