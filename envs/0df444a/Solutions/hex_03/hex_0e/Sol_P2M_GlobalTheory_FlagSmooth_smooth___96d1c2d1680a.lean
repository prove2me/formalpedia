-- Prove2me | solution 1 for P2M_GlobalTheory_FlagSmooth_smooth___96d1c2d1680a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:10:03.516625+00:00
-- url     : https://prove2.me/submissions/d7bb1335-aa67-4056-be03-19c7d1396a9e

import Mathlib
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_8b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyQuasiFiniteOfUniqueGeomPointsStatement
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenIsoOfBijectiveGeomStatement
import Definitions.hex_eb.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalSmoothLocalModelStatement
import Definitions.hex_d0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmooth
import Theorems.hex_31.hex_9b.Thm_GlobalTheory_FlagSmooth_isIso_of_bijective_geomPts
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_58.hex_ae.Thm_GlobalTheory_T_exists_normal_smooth_local_model
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.FlagSmooth
namespace GlobalTheory.FlagSmooth
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (k : s.Comp), Smooth (Φ.C k).π := by
  intro D A N j S κ s Φ k
  have : IsZariskiLocalAtSource @Smooth := HasRingHomProperty.instIsZariskiLocalAtSource
  choose W T h g hy hg hgl hT hN he hb using GlobalTheory.T.exists_normal_smooth_local_model D A N j S κ s Φ k
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) W
    (top_le_iff.1 fun y _ => TopologicalSpace.Opens.mem_iSup.2 ⟨y, hy y⟩) fun y => ?_
  have := hT y
  have := hg y
  have : Nonempty (W y).toScheme := ⟨⟨y, hy y⟩⟩
  have : IsIntegral (W y).toScheme := inferInstance
  have hc : h y ≫ g y ≫ genStr s.T.Z ≫ spMap κ.e.toRingHom = (W y).ι ≫ (Φ.C k).Y.str := by
    rw [← (Φ.C k).π_str, ← Category.assoc, he y, Category.assoc]
  have : IsSeparated (h y ≫ g y ≫ genStr s.T.Z ≫ spMap κ.e.toRingHom) := by rw [hc]; infer_instance
  have : LocallyOfFiniteType (h y ≫ g y ≫ genStr s.T.Z ≫ spMap κ.e.toRingHom) := by rw [hc]; infer_instance
  have h1 : IsSeparated (h y) := IsSeparated.of_comp (h y) (g y ≫ genStr s.T.Z ≫ spMap κ.e.toRingHom)
  have h2 : LocallyOfFiniteType (h y) := locallyOfFiniteType_of_comp (h y) (g y ≫ genStr s.T.Z ≫ spMap κ.e.toRingHom)
  have : IsNoetherian (Φ.C k).Y.X := {}
  have : TopologicalSpace.NoetherianSpace (W y).toScheme := TopologicalSpace.NoetherianSpace.set _
  have h3 : QuasiCompact (h y) := quasiCompact_of_noetherianSpace_source _
  have := isIso_of_bijective_geomPts _ _ _ (h y) (g y ≫ genStr s.T.Z ≫ spMap κ.e.toRingHom) h2 h1 h3 (hN y) (hb y)
  rw [← he y]
  infer_instance
end GlobalTheory.FlagSmooth
