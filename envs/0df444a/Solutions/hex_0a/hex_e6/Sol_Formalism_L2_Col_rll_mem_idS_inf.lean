-- Prove2me | solution 1 for Formalism.L2.Col.rll_mem_idS_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:16:38.109544+00:00
-- url     : https://prove2.me/submissions/7262c9eb-2703-42cb-947c-831135b79bf4

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_a7.hex_0f.Thm_Formalism_L2_Col_rll_inf_ne_bot
import Theorems.hex_79.hex_14.Thm_Formalism_L2_DIV_resS_eq_zero_iff
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (n : ℕ) [NeZero n] (ST : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (t : Formalism.L2.Herm.intAf F E) (h : ∀ P ∈ ST, resS F P t = 0) :
    t ∈ Formalism.L2.DIV.idS F (ST.inf fun P : Pl E => P.asIdeal) := by
  obtain ⟨q, hq⟩ := Formalism.L2.DIV.cmpS_surj (F := F) _ (rll_inf_ne_bot ST) (Ideal.Quotient.mk _ t)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hq' : Ideal.Quotient.mk (Formalism.L2.DIV.idS F (ST.inf fun P : Pl E => P.asIdeal)) (Formalism.L2.DIV.oToS F E a) =
      Ideal.Quotient.mk _ t := hq
  have hd := Ideal.Quotient.eq.1 hq'
  have ha : a ∈ ST.inf fun P : Pl E => P.asIdeal := by
    rw [Submodule.mem_finsetInf]
    intro P hP
    have h1 : Formalism.L2.DIV.oToS F E a - t ∈ Formalism.L2.DIV.idS F P.asIdeal :=
      Ideal.map_mono (Finset.inf_le hP) hd
    have h2 := (Formalism.L2.DIV.resS_eq_zero_iff P _).2 h1
    rw [map_sub, h P hP, sub_zero, Formalism.L2.DIV.resS_oToS] at h2
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  have : t = Formalism.L2.DIV.oToS F E a - (Formalism.L2.DIV.oToS F E a - t) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mem_map_of_mem _ ha) hd
end Formalism.L2.Col
