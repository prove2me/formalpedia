-- Prove2me | solution 1 for Formalism.L2.Col.levU_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:57:44.170687+00:00
-- url     : https://prove2.me/submissions/81e298c8-2f94-4260-8166-ffe7cd118b4b

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_be.hex_5b.Thm_Formalism_L2_Col_rll_redAt_congr
import Theorems.hex_49.hex_0e.Thm_Formalism_L2_Col_mem_mirabolicLevel_iff_reduction
import Theorems.hex_e6.hex_55.Thm_Formalism_L2_Col_rll_St_of_loc
import Theorems.hex_51.hex_a9.Thm_Formalism_L2_Col_levU_le_UAd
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
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
    (x : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
    x ∈ levU hc n ST SG (Subgroup.pi Set.univ Hw) ↔
      x ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (FiniteAdeleRing (𝓞 F) F) ∧
        ∀ v, bc (prV (E := E) v) x ∈ levLoc hc n ST SG (Subgroup.pi Set.univ Hw) v := by
  constructor
  · intro hx
    exact ⟨levU_le_UAd hc n ST SG _ hx, fun v => ⟨x, hx, rfl⟩⟩
  · rintro ⟨hU, hloc⟩
    have hSt : x ∈ St (1 : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) := by
      refine rll_St_of_loc n x fun v => ?_
      obtain ⟨u, hu, hux⟩ := hloc v
      exact ⟨u, congruence_subgroup_le_stabilizer hc n ST (unipotentLevel_le_mirabolicLevel hc n ST SG _ hu), hux⟩
    have hJ : x ∈ J0 hc n ST := by
      refine (mem_mirabolicLevel_iff_reduction hc n ST).2 ⟨hU, hSt, fun P hP => ?_⟩
      obtain ⟨u, hu, hux⟩ := hloc (Formalism.L2.DIV.underPl F P)
      obtain ⟨_, hS, hm⟩ := (mem_mirabolicLevel_iff_reduction hc n ST).1 (unipotentLevel_le_mirabolicLevel hc n ST SG _ hu)
      rw [rll_redAt_congr n (v := Formalism.L2.DIV.underPl F P) rfl ⟨x, hSt⟩ ⟨u, hS⟩ hux.symm]
      exact hm P hP
    refine (mem_levU hc n ST SG _).2 ⟨hJ, fun w _ => ?_⟩
    obtain ⟨u, hu, hux⟩ := hloc (Formalism.L2.DIV.underPl F w.1)
    obtain ⟨hJu, hr⟩ := (mem_levU hc n ST SG _).1 hu
    have e : redG hc n ST SG ⟨x, hJ⟩ w = redG hc n ST SG ⟨u, hJu⟩ w :=
      rll_redAt_congr n (v := Formalism.L2.DIV.underPl F w.1) rfl ⟨x, congruence_subgroup_le_stabilizer hc n ST hJ⟩ ⟨u, congruence_subgroup_le_stabilizer hc n ST hJu⟩ hux.symm
    rw [e]
    exact hr w (Set.mem_univ _)
end Formalism.L2.Col
