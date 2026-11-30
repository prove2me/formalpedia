-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.bkbConvO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:48:23.01632+00:00
-- url     : https://prove2.me/submissions/ca5a26ef-bcef-4fea-a21b-77e144b9d7d0

import Definitions.hex_a1.hex_76.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_StatPropLocContBK
import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_6d.hex_dd.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocContBK
import Theorems.hex_5f.hex_91.Thm_Formalism_RepresentationBoundsCohomology_JT_baerFrac
import Theorems.hex_ae.hex_35.Thm_Formalism_NG_IdempotentNormalFormsRhoFacts_mem_annih
import Theorems.hex_1e.hex_e3.Thm_Formalism_RepresentationBoundsCohomology_JT_mem_annih


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open Formalism.NG (KO annih)
open ReciprocityTheory.Gal
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.RepresentationBoundsCohomology.LOC
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : StatBKbConvO.{u} := by
  intro O _ _ _ A HV HT' HV' _ _ _ _ _ _ _ _ _ q j' pr pair HfV HfV' hA hS hP hC hN
  set L : Submodule O HT' := HfV'.comap j' with hL
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    rw [mem_annih]
    intro t ht
    rw [hC, (hA a).1 ha _ ht]
    simp
  · intro x hx
    rw [mem_annih] at hx
    let jb : (HT' ⧸ L) →ₗ[O] (HV' ⧸ HfV') :=
      L.liftQ (HfV'.mkQ ∘ₗ j') (by
        intro t ht
        have ht' : j' t ∈ HfV' := ht
        simpa [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using ht')
    have hjb : Function.Injective jb := by
      rw [← LinearMap.ker_eq_bot]
      apply Submodule.ker_liftQ_eq_bot
      intro t ht
      have ht' : j' t ∈ HfV' := by
        simpa [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using ht
      exact ht'
    have htf : Module.IsTorsionFree O (HT' ⧸ L) := by
      refine ⟨fun r hr => ?_⟩
      have hr0 : r ≠ 0 := hr.ne_zero
      have key : ∀ y : HT' ⧸ L, r • y = 0 → y = 0 := by
        intro y
        induction y using Submodule.Quotient.induction_on with
        | H t =>
          intro h
          rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
          have h' : r • j' t ∈ HfV' := by
            rw [← map_smul]
            exact h
          rw [Submodule.Quotient.mk_eq_zero]
          exact hS r _ hr0 h'
      intro y z hyz
      have hyz' : r • y = r • z := hyz
      have : r • (y - z) = 0 := by rw [smul_sub, hyz', sub_self]
      exact sub_eq_zero.1 (key _ this)
    let lam0 : (HT' ⧸ L) →ₗ[O] KO O := L.liftQ (pr x) (by
      intro t ht
      exact hx t ht)
    obtain ⟨lam1, hlam1⟩ := Module.projective_lifting_property
      (Submodule.mkQ (1 : Submodule O (FractionRing O))) lam0 (Submodule.mkQ_surjective _)
    obtain ⟨μ, hμ⟩ := (baerFrac O).extension_property jb hjb lam1
    obtain ⟨a, ha⟩ := hP (μ ∘ₗ HfV'.mkQ)
    have haf : a ∈ HfV := by
      rw [hA]
      intro v hv
      rw [ha]
      simp [(Submodule.Quotient.mk_eq_zero HfV').2 hv]
    refine ⟨a, haf, ?_⟩
    symm
    rw [← sub_eq_zero]
    apply hN
    intro t
    rw [map_sub, LinearMap.sub_apply, hC, ha, sub_eq_zero]
    have h3 : lam0 (Submodule.Quotient.mk t) = pr x t := rfl
    have h4 : μ (jb (Submodule.Quotient.mk t)) = lam1 (Submodule.Quotient.mk t) :=
      LinearMap.congr_fun hμ _
    have h5 : Submodule.mkQ (1 : Submodule O (FractionRing O)) (lam1 (Submodule.Quotient.mk t)) =
        lam0 (Submodule.Quotient.mk t) := LinearMap.congr_fun hlam1 _
    rw [← h3, ← h5, ← h4]
    rfl
end Formalism.RepresentationBoundsCohomology.JT
