-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.IsCG.cls_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:24.083367+00:00
-- url     : https://prove2.me/submissions/45ad065f-9dda-490d-b17d-15404c0b6b64

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_5f.hex_75.Thm_Formalism_MainNotions_G_CmpJ_PStabEq_cls_unique
import Theorems.hex_e2.hex_04.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_int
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
namespace IsCG
theorem _root_.solution (H : ∀ β, S.Core e β) {a : G.comp} {L : G.P.Tup} {c c' : C.cls i} {γ₀ γ₁ : GL (Fin (D.R.N i)) D.host.E}
    (h : IsCG S a L c γ₀) (h' : IsCG S a L c' γ₁) : c = c' := by
  obtain ⟨β, a0, hc, g, κ₀, rfl, hL, hγ, hpt⟩ := h
  obtain ⟨β', a0', hc', g', κ₁, ha', hL', hγ', hpt'⟩ := h'
  obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 (S.eC.injective ha')
  obtain rfl := eq_of_heq hh
  exact congrArg Subtype.val (cls_unique (H β').good (H β').int (H β').hypP (H β').bad_p (S.K β').y (S.K β').y_bij.1 a0' L g g' hL hL'
    ⟨c, hc⟩ ⟨c', hc'⟩ γ₀ γ₁ hγ hγ' κ₀ κ₁ hpt hpt')
end IsCG
end Formalism.MainNotions.G.KAat
