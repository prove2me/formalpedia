-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_Tpow.tz_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T11:13:03.37898+00:00
-- url     : https://prove2.me/submissions/18cd1238-1369-4bd6-b555-8ff4aec107e4

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_84.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PTpow
import Theorems.hex_cb.hex_8d.Thm_UpperTheory_TNZ_Grp_P_Tpow_sub0
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
open UpperTheory.TNZ.Grp.P_Tpow
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V)
namespace UpperTheory.TNZ.Grp.P_Tpow
theorem _root_.solution (ϖ : kˣ) (x : V) (hfix : ∀ h ∈ G.NO, π h x = x) : G.Tz π ϖ 0 x = x := by
  haveI := sub0 G ϖ
  haveI : Unique (↥G.NO ⧸ G.zN ϖ 0) := uniqueOfSubsingleton (QuotientGroup.mk 1)
  unfold Tz
  rw [finsum_unique]
  rw [pow_zero, map_one]
  exact hfix _ (Subtype.prop _)
end UpperTheory.TNZ.Grp.P_Tpow
