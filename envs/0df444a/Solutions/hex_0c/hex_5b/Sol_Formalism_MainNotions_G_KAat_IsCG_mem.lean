-- Prove2me | solution 1 for Formalism.MainNotions.G.KAat.IsCG.mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:35.455766+00:00
-- url     : https://prove2.me/submissions/a5f404a6-84cb-4d03-b514-14bcf027647f

import Definitions.hex_e1.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_OrbitOfPts
import Definitions.hex_c6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ExistsIsCGBases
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
theorem _root_.solution {a : G.comp} {L : G.P.Tup} {c : C.cls i} {γ₀ : GL (Fin (D.R.N i)) D.host.E} (h : IsCG S a L c γ₀) :
    γ₀ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D i hi) := by
  obtain ⟨β, a0, hc, g, κ₀, -, -, hγ, -⟩ := h
  exact hγ
end IsCG
end Formalism.MainNotions.G.KAat
