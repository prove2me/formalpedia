-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_cond_sat_121b84b04c95
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:38:52.898131+00:00
-- url     : https://prove2.me/submissions/d7d44a03-b911-4722-ae25-979114222ee6

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
import Theorems.hex_94.hex_0a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_locS_sat_47db1862f097
import Theorems.hex_1d.hex_4e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_inv_mem_intW_40c4132e7194
import Theorems.hex_cb.hex_62.Thm_Formalism_BasicNotions_D7_val_nonneg_iff
import Theorems.hex_87.hex_2d.Thm_Formalism_BasicNotions_LatCmp_cmpN_smul
import Theorems.hex_fc.hex_04.Thm_Formalism_BasicNotions_LatCmp_embW_val
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
variable {D : D7} (c : LatCmp D)
variable {c} (N : NuData c)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (u : D.what₂.Word) (w : D.what₂.places.Pl) (s : 𝓞 D.what₂.LL) (hs : s ∉ (D.plEq w).asIdeal)
    (x : (D.div.Nu u).V) (h : s • x ∈ cond N u w) : x ∈ cond N u w := by
  obtain ⟨hinv, hs0⟩ := inv_mem_intW w s hs
  have hx : x = (algebraMap (𝓞 D.what₂.LL) D.what₂.LL s)⁻¹ • (s • x) := by
    rw [← algebraMap_smul D.what₂.LL s, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  unfold cond at h ⊢
  split_ifs at h ⊢ with h1 h2
  · show D.nuIn u x ∈ LT.Nlam D u w
    rw [hx, map_smul]
    exact (LT.Nlam D u w).smul_mem (⟨_, hinv⟩ : intW D.what₂.places w) h
  · show c.cmpN u w h2.1 x ∈ N.NPf u w h2.1
    obtain ⟨o, ho⟩ := (c.embW_val u w h2.1 _).1 ((D.val_nonneg_iff w _).1 hinv)
    rw [hx, c.cmpN_smul, ← ho, algebraMap_smul]
    exact Submodule.smul_mem _ o h
  · exact locS_sat _ _ s hs x h
end Formalism.BasicNotions.Examples₂.NZ
