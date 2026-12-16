-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.exists_of_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:31:03.225072+00:00
-- url     : https://prove2.me/submissions/6dfd0d02-93a5-44f7-9500-45a6002dea6d

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Theorems.hex_cf.hex_a8.Thm_Formalism_MainNotions_G_KAat_isLatTup_of_bases
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_78.hex_ce.Thm_Formalism_L2_G_ptAll_of
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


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
theorem _root_.solution (H : ∀ β, S.Core e β) (c : C.cls i) : ∃ a L γ₀, G.P.IsLatTup L ∧ IsCG S a L c γ₀ := by
  obtain ⟨a0, g, γ, κ, hγ, hpt⟩ := ptAll_of (H (S.chOf c)).good (S.K (S.chOf c)).lev (S.K (S.chOf c)).y (H (S.chOf c)).comp ⟨c, rfl⟩
  refine ⟨S.eC ⟨S.chOf c, a0⟩, fun v => colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)), γ,
    isLatTup_of_bases _ g fun _ => rfl, S.chOf c, a0, rfl, g, κ, rfl, fun _ => rfl, hγ, hpt⟩
end Formalism.MainNotions.G.KAat
