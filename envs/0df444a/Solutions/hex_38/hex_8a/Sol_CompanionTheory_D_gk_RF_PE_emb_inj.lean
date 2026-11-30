-- Prove2me | solution 1 for CompanionTheory.D.gk.RF.PE.emb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:05.778769+00:00
-- url     : https://prove2.me/submissions/4750ae18-ca7d-4c9b-ab07-f9d5936176ef

import Definitions.hex_0b.hex_74.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_ShortIsot
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_9d.hex_e4.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_FundamentalDomainCusps_HeightBoundSetup
import Theorems.hex_09.hex_6f.Thm_CompanionTheory_D_gk_RF_PE_emb_over
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField Topology
open scoped ComplexConjugate
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.RF CompanionTheory.D.gk.RF.PE
open Formalism.MainNotions.S
variable (I : AutInst)
namespace CompanionTheory.D.gk.RF.PE
theorem _root_.solution (hs : ∀ v (a : I.E), I.φ v (star a) = star (I.φ v a)) : Function.Injective (emb I) := by
  have key : ∀ v, (starRingEnd ℂ).comp (I.φ v) ≠ I.φ v := fun v h => by
    have h1 : ∀ a : I.E, star a = a := fun a => (I.φ v).injective (by rw [hs]; exact RingHom.congr_fun h a)
    have h2 : Function.Bijective (algebraMap I.F I.E) :=
      ⟨(algebraMap I.F I.E).injective, fun a => (I.cm.fixed a).1 (h1 a)⟩
    have h3 := (LinearEquiv.ofBijective (Algebra.linearMap I.F I.E) h2).finrank_eq
    rw [I.cm.deg2, Module.finrank_self] at h3
    exact absurd h3 (by norm_num)
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  have hvw : v = w := by
    rw [← v.mk_embedding, ← w.mk_embedding]
    congr 1
    ext a
    rw [← emb_over I (v, b), h, emb_over I (w, c)]
  subst hvw
  cases b <;> cases c
  · rfl
  · exact absurd h.symm (key v)
  · exact absurd h (key v)
  · rfl
end CompanionTheory.D.gk.RF.PE
