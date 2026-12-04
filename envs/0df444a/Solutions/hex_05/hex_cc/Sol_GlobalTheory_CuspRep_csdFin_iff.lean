-- Prove2me | solution 1 for GlobalTheory.CuspRep.csdFin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:40.678677+00:00
-- url     : https://prove2.me/submissions/d9924a53-54ac-4e62-b722-23adcb9241eb

import Mathlib
import Definitions.hex_c2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CGTrue
import Definitions.hex_ab.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCsdOfCharOfRes
import Definitions.hex_4b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharConjSelfDualFiniteIdelicIffLocal
import Theorems.hex_6c.hex_1a.Thm_GlobalTheory_CuspRep_CsdFin_loc_of_idelic
import Theorems.hex_52.hex_d2.Thm_GlobalTheory_CuspRep_CsdFin_idelic_of_loc
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_46.hex_94.Thm_GlobalTheory_CuspRep_host_complexConj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_49.hex_04.Thm_GlobalTheory_Mem_Chr_conjPl_iff_mem
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open GlobalTheory.FrobDense GlobalTheory.CuspRep.NormTriv
open GlobalTheory.CuspRep.CsdFin
namespace GlobalTheory.CuspRep
theorem _root_.solution : ∀ {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (χ : HChar H.E), haveI := host_isCMField H;
    (∀ u : (Af H.E)ˣ, χ.1 (finId H.E (Units.map (conjFin (IsCMField.complexConj H.E).toRingEquiv).toMonoidHom u)⁻¹) =
      χ.1 (finId H.E u)) ↔
    ∀ w w', Formalism.BasicNotions.IsConjPl H w w' → ∀ k : H.Eˣ,
      χ.locK w' (Units.map (MonoidHomClass.toMonoidHom H.conj) k) = (χ.locK w k)⁻¹ := by
  intro R H χ
  have := host_isCMField H
  have hk : ∀ k : H.Eˣ, Units.map (MonoidHomClass.toMonoidHom H.conj) k =
      cU (IsCMField.complexConj H.E).toRingEquiv k := fun k => Units.ext (host_complexConj H k).symm
  have hp : ∀ w w', Formalism.BasicNotions.IsConjPl H w w' ↔ GlobalTheory.Mem.Chr.ConjPl (IsCMField.complexConj H.E).toRingEquiv w w' :=
    fun w w' => by
      rw [GlobalTheory.Mem.Chr.conjPl_iff_mem]
      exact ⟨fun hc x y e => hc x y (e.trans (host_complexConj H _)),
        fun hc x y e => hc x y (e.trans (host_complexConj H _).symm)⟩
  constructor
  · intro h w w' hc k
    rw [hk]
    exact loc_of_idelic χ h ((hp w w').1 hc) k
  · intro h
    exact idelic_of_loc χ fun w w' hc k => by rw [← hk]; exact h w w' ((hp w w').2 hc) k
end GlobalTheory.CuspRep
