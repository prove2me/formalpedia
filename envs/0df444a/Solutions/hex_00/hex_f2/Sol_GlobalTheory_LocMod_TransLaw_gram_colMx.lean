-- Prove2me | solution 1 for GlobalTheory.LocMod.TransLaw.gram_colMx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:18:13.658377+00:00
-- url     : https://prove2.me/submissions/5379c768-89fa-428b-807f-c7d0c6916ffb

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
import Theorems.hex_70.hex_94.Thm_P2M_GlobalTheory_LocMod_TransLaw___mul_incA_0ffd02c2c0a2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d1.hex_4f.Thm_GlobalTheory_DualPairCheck_cA_incA
import Theorems.hex_1e.hex_36.Thm_GlobalTheory_MixModel_gram_conjTranspose
import Theorems.hex_b3.hex_a9.Thm_GlobalTheory_OrientedSmall_cA_incA
import Theorems.hex_58.hex_2b.Thm_GlobalTheory_OrientedSmall_gram_conjTranspose
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {T : HSp D} {ρ : ℕ} (X : Matrix (Fin T.rank) (Fin ρ) D.host.E) {Y : Type} [Fintype Y] [DecidableEq Y]
  (FT : Frame k T.rank Y) (r : Y) (i : Fin ρ) (b : k)
namespace GlobalTheory.LocMod.TransLaw
theorem _root_.solution (m m' : Fin ρ) : (adj (colMx p FT r i b) ⬝ (gA T ⬝ rat X)) m m' =
    if m = i then cA D (p.ι (b * pairVal p FT X r m')) else 0 := by
  rw [gA, ← rat_mul, Matrix.mul_apply]
  split_ifs with hm
  · subst hm
    rw [pairVal, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h1 : (Xᴴ * T.gram) m' c = star ((T.gram * X) c m') := by
      rw [← conjTranspose_apply, conjTranspose_mul, gram_conjTranspose]
    have h2 : adj (colMx p FT r m b) m c = cA D (p.ι (b * FT.β c r)) := congrArg (cA D) (if_pos rfl)
    rw [h2, Matrix.map_apply, h1, mul_comm (p.pr _), ← mul_assoc, ← ι_mul_incA, map_mul (cA D), GlobalTheory.DualPairCheck.cA_incA, star_star]
    rfl
  · refine Finset.sum_eq_zero fun c _ => ?_
    have h2 : adj (colMx p FT r i b) m c = 0 := (congrArg (cA D) (if_neg hm)).trans (map_zero _)
    rw [h2, zero_mul]
end GlobalTheory.LocMod.TransLaw
