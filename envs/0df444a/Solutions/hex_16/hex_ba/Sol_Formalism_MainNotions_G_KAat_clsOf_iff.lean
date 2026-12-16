-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.clsOf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:01:55.836617+00:00
-- url     : https://prove2.me/submissions/1a53fb95-2e11-4785-b7ef-ece6a9be2c44

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Theorems.hex_89.hex_1c.Thm_Formalism_MainNotions_G_KAat_IsCG_orbit
import Theorems.hex_98.hex_73.Thm_Formalism_MainNotions_G_KAat_cg_spec
import Theorems.hex_47.hex_b8.Thm_Formalism_MainNotions_G_KAat_clsOf_eq
import Theorems.hex_b2.hex_f0.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_smul
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_e2.hex_19.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_smul
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.KAat
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Formalism.MainNotions.G.CmpJ
  Formalism.MainNotions.G.CmpJ.PStabEq
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
variable {S} {e : D.what₂.LL →+* G.Kf}
namespace Formalism.MainNotions.G.KAat
theorem _root_.solution (H : ∀ β, S.Core e β) (X : ChX S) (a a' : G.comp) (L L' : G.P.Tup) (hL : G.P.IsLatTup L) (hL' : G.P.IsLatTup L') :
    clsOf H a L = clsOf H a' L' ↔ a = a' ∧ ∃ γ : (G.lev a).Γ, L' = (G.lev a).smul γ L := by
  constructor
  · intro h
    have h1 := cg_spec H a L hL
    have h2 := cg_spec H a' L' hL'
    rw [← h] at h2
    exact h1.orbit H X h2
  · rintro ⟨rfl, γ, rfl⟩
    obtain ⟨⟨β, a0⟩, rfl⟩ := S.eC.surjective a
    exact (clsOf_eq H ((cg_spec H _ L hL).smul H γ)).symm
end Formalism.MainNotions.G.KAat
