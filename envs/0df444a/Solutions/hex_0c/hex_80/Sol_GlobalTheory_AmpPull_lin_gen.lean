-- Prove2me | solution 1 for GlobalTheory.AmpPull.lin_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:00:50.057233+00:00
-- url     : https://prove2.me/submissions/ee47febf-41f5-43f7-a8fd-6d20665106cd

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_3b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AmpleDeterminantFramesPullbackOfIsAffineHom
import Theorems.hex_69.hex_07.Thm_GlobalTheory_AmpPull_gs_stalk
import Theorems.hex_4e.hex_14.Thm_GlobalTheory_AmpPull_whisker_snd
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpPull
open GlobalTheory.LN GlobalTheory.ArcPull
namespace GlobalTheory.AmpPull
theorem _root_.solution {Z : Scheme.{0}} {G : Over Z} {L : LB G.left} (hL : L.IsLB) {N : ℕ} {T T' : Over Z} {h : T' ⟶ T} {n : ℕ}
    {b : Fin n → LB.Sec (LPow G L (N : ℤ) T)} {c : Fin n → Γ(T'.left, ⊤)} {s : LB.Sec (LPow G L (N : ℤ) T')}
    (H : Lin G L N h b c s) {Y : Scheme.{0}} (r : Y ⟶ (T' ⊗ G).left) (y : Y) (J) (hJ : Good L y J) :
    sv s r y J = ∑ i, gs (r ≫ (fst T' G).left) y ⊤ (c i) * sv (b i) (r ≫ (h ▷ G).left) y J := by
  obtain ⟨J₀, hJ₀, e⟩ := exists_good L hL (r y) (fun _ : Fin 1 => (snd T' G).left) (fun _ => J (r ≫ (snd T' G).left))
    (fun _ _ _ => rfl) (fun _ => hJ (r ≫ (snd T' G).left))
  have e₀ := e 0
  have H₀ := congrArg (r.stalkMap y).hom (H (r y) J₀ hJ₀)
  rw [sval_of s _ _ J₀ (fun _ => J (r ≫ (snd T' G).left)) (fun _ => by rw [Category.id_comp]; exact e₀), map_sum] at H₀
  have m : r y ∈ LB.wchart L (fun _ : Fin 1 => (snd T' G).left) (fun _ => J (r ≫ (snd T' G).left)) :=
    hJ.mem (fun _ : Fin 1 => (snd T' G).left) r
  refine (gs_stalkMap r y _ m _).trans (H₀.trans (Finset.sum_congr rfl fun i _ => ?_))
  rw [map_mul, ← gs_stalk r _ y ⊤ trivial, sval_of (b i) _ _ J₀ (fun _ => J (r ≫ (snd T' G).left))
    (fun _ => by rw [whisker_snd]; exact e₀), sv, sval_of (b i) (r ≫ (h ▷ G).left) y J (fun _ => J (r ≫ (snd T' G).left))
    (fun _ => by rw [Category.assoc, whisker_snd])]
  refine congrArg _ (gs_stalk r (h ▷ G).left y _ (Set.mem_iInter.2 fun _ => ?_) _).symm
  show ((h ▷ G).left ≫ (snd T G).left) (r y) ∈ L.U (J (r ≫ (snd T' G).left))
  rw [whisker_snd]
  exact hJ (r ≫ (snd T' G).left)
end GlobalTheory.AmpPull
