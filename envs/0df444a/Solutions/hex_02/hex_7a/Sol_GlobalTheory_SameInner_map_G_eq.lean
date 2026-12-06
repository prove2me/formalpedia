-- Prove2me | solution 1 for GlobalTheory.SameInner.map_G_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:35:49.626464+00:00
-- url     : https://prove2.me/submissions/16fcba28-ff0b-436d-8034-3ffd76be2be2

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_e0.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_CoreStepOf
import Definitions.hex_46.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_FrameReduction
import Definitions.hex_d0.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_MeasureIsomorphismAtInfinity
import Definitions.hex_89.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_SecondDualReduction
import Definitions.hex_1b.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SesquilinearRowSplitting_AdjointActionReduction
import Definitions.hex_74.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotent
import Theorems.hex_1a.hex_2b.Thm_GlobalTheory_SameInner_G_e
import Theorems.hex_63.hex_ee.Thm_GlobalTheory_SameInner_G_f
import Theorems.hex_c0.hex_e2.Thm_GlobalTheory_SameInner_G_w
import Theorems.hex_86.hex_a7.Thm_GlobalTheory_SameInner_map_latSpan
import Theorems.hex_8b.hex_37.Thm_GlobalTheory_SameInner_mem_Lsub
import Theorems.hex_34.hex_2a.Thm_GlobalTheory_SameInner_of_mem_Lsub
import Theorems.hex_d0.hex_8e.Thm_GlobalTheory_SameInner_perpX
import Theorems.hex_03.hex_e3.Thm_GlobalTheory_SameInner_pr_of_perp
import Theorems.hex_18.hex_b0.Thm_GlobalTheory_SameInner_pr_spanE
import Theorems.hex_f9.hex_e1.Thm_GlobalTheory_SameInner_sig_perp
import Theorems.hex_95.hex_69.Thm_GlobalTheory_SameInner_split_perp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SameInner
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E} (F0 : FlagG S r T)
open Formalism.L2.SG.Saturated
theorem solution {aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E} {Λa Λb La Lb : Submodule (𝓞 E) S.V}
    {fa fb : Fin r → S.V} (ha : DualFr F0.e fa) (hb : DualFr F0.e fb)
    (hLa : ∀ x ∈ La, ∀ a, S.hT (F0.e a) x = 0 ∧ S.hT (fa a) x = 0)
    (hLb : ∀ x ∈ Lb, ∀ a, S.hT (F0.e a) x = 0 ∧ S.hT (fb a) x = 0)
    (hΛa : Λa = latSpan aa F0.e ⊔ La ⊔ latSpan (fun a => (aa a)⁻¹) fa)
    (hΛb : Λb = latSpan aa F0.e ⊔ Lb ⊔ latSpan (fun a => (aa a)⁻¹) fb)
    (σ : S.V ≃ₗ[E] S.V) (hσ : ∀ x y, S.hT (σ x) (σ y) = S.hT x y)
    (hσX : ∀ x ∈ Submodule.span E (Set.range F0.e), σ x ∈ Submodule.span E (Set.range F0.e))
    (hσX' : ∀ x ∈ Submodule.span E (Set.range F0.e), σ.symm x ∈ Submodule.span E (Set.range F0.e))
    (hL : Lsub (Formalism.HermitianLatticesTheory.gmap σ Λa) (⟨F0, F0.z⟩ : LFlag S r T) = Lsub Λb ⟨F0, F0.z⟩) :
    Λa.map ((G F0.e fa fb σ).restrictScalars (𝓞 E)) = Λb := by
  have hA : ∀ l ∈ La, G F0.e fa fb σ l ∈ Lb := by
    intro l hl
    have hle : ∀ a, S.hT (F0.e a) l = 0 := fun a => (hLa l hl a).1
    have hσl : σ l ∈ Formalism.HermitianLatticesTheory.gmap σ Λa := by
      refine Submodule.mem_map_of_mem (f := ((σ : S.V →ₗ[E] S.V).restrictScalars (𝓞 E))) ?_
      rw [hΛa]; exact Submodule.mem_sup_left (Submodule.mem_sup_right hl)
    have hp := sig_perp σ hσ hσX' hle
    have h1 := mem_Lsub F0 hσl hp
    rw [hL] at h1
    obtain ⟨m, hm, hmp, hmx⟩ := of_mem_Lsub F0 h1
    obtain ⟨s, hs, l', hl', rfl⟩ := split_perp F0 hb hLb hΛb hm hmp
    have e1 : σ l = l' + ((σ l - (s + l')) + s) := by abel
    rw [G_w σ hle (fun a => (hLa l hl a).2)]
    try simp only [LinearEquiv.coe_coe]
    rw [e1, map_add, pr_spanE hb (Submodule.add_mem _ hmx hs), add_zero,
      pr_of_perp l' (fun a => (hLb l' hl' a).1) (fun a => (hLb l' hl' a).2)]
    exact hl'
  have hB : ∀ l' ∈ Lb, ∃ l ∈ La, G F0.e fa fb σ l = l' := by
    intro l' hl'
    have hle' : ∀ a, S.hT (F0.e a) l' = 0 := fun a => (hLb l' hl' a).1
    have hl'Λ : l' ∈ Λb := by rw [hΛb]; exact Submodule.mem_sup_left (Submodule.mem_sup_right hl')
    have h1 := mem_Lsub F0 hl'Λ hle'
    rw [← hL] at h1
    obtain ⟨m, hm, hmp, hmx⟩ := of_mem_Lsub F0 h1
    obtain ⟨m0, hm0, rfl⟩ := Submodule.mem_map.1 hm
    simp only [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe] at hmp hmx
    have hm0p : ∀ a, S.hT (F0.e a) m0 = 0 := by
      intro a
      rw [← hσ]
      exact (perpX hmp (hσX _ (Submodule.subset_span ⟨a, rfl⟩))).1
    obtain ⟨s, hs, l, hl, rfl⟩ := split_perp F0 ha hLa hΛa hm0 hm0p
    refine ⟨l, hl, ?_⟩
    have e1 : σ l = l' - ((l' - σ (s + l)) + σ s) := by rw [map_add]; abel
    rw [G_w σ (fun a => (hLa l hl a).1) (fun a => (hLa l hl a).2)]
    try simp only [LinearEquiv.coe_coe]
    rw [e1, map_sub, pr_spanE hb (Submodule.add_mem _ hmx (hσX _ hs)), sub_zero,
      pr_of_perp l' hle' (fun a => (hLb l' hl' a).2)]
  have hLL : La.map ((G F0.e fa fb σ).restrictScalars (𝓞 E)) = Lb := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]; intro l hl; exact hA l hl
    · intro l' hl'
      obtain ⟨l, hl, he⟩ := hB l' hl'
      exact ⟨l, hl, he⟩
  have g1 : (fun a => G F0.e fa fb σ (F0.e a)) = F0.e := funext (G_e σ ha)
  have g2 : (fun a => G F0.e fa fb σ (fa a)) = fb := funext (G_f σ ha)
  rw [hΛa, Submodule.map_sup, Submodule.map_sup, map_latSpan, map_latSpan, hLL, hΛb, g1, g2]
