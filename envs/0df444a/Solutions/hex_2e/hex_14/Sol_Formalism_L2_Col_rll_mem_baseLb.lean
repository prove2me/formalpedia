-- Prove2me | solution 1 for Formalism.L2.Col.rll_mem_baseLb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:21:45.262158+00:00
-- url     : https://prove2.me/submissions/e9c30d95-e813-4770-9cfb-c13ea5b5dc62

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_ba.Thm_Formalism_L2_Col_Deco_Ok_mem_L
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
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
theorem _root_.solution (x : Fin n → E) :
    x ∈ baseLb E n ST ↔ ∃ r : Fin n → 𝓞 E, (∀ i, algebraMap (𝓞 E) E (r i) = x i) ∧
      ∀ P ∈ ST, r (lastIdx n) ∈ P.asIdeal := by
  unfold baseLb
  rw [(Deco.base_ok (E := E) (n := n) (ST := ST) (SG := ∅)).mem_L]
  constructor
  · rintro ⟨hN, hf⟩
    have hN' : x ∈ stdLat E n := hN
    choose r hr using (mem_stdLat x).1 hN'
    refine ⟨r, hr, fun P hP => ?_⟩
    have h := hf ⟨P, hP⟩
    have e : (Deco.base E n ST (∅ : Finset (Pl E))).f ⟨P, hP⟩ x = redP P (x (lastIdx n)) :=
      if_pos (le_locP _ _ hN')
    rw [e, ← hr, reduction_coe] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h
  · rintro ⟨r, hr, hP⟩
    have hN : x ∈ stdLat E n := (mem_stdLat x).2 fun i => ⟨r i, hr i⟩
    refine ⟨hN, fun P => ?_⟩
    have e : (Deco.base E n ST (∅ : Finset (Pl E))).f P x = redP P.1 (x (lastIdx n)) :=
      if_pos (le_locP _ _ hN)
    rw [e, ← hr, reduction_coe]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hP P.1 P.2)
end Formalism.L2.Col
