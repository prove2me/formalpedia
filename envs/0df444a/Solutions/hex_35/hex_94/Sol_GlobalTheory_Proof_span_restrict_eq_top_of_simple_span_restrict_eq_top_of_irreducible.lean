-- Prove2me | solution 1 for GlobalTheory.Proof.span_restrict_eq_top_of_simple.span_restrict_eq_top_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:45:42.213575+00:00
-- url     : https://prove2.me/submissions/84e3f985-0a95-4002-ab98-799f2972734f

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_27.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRestrictEqTopOfSimple
import Theorems.hex_ac.hex_9e.Thm_GlobalTheory_Proof_span_restrict_eq_top_of_simple_span_eq_top_of_equivariant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.span_restrict_eq_top_of_simple
namespace GlobalTheory.Proof.span_restrict_eq_top_of_simple
theorem _root_.solution : ∀ {k Γ : Type} [Field k] [Group Γ] {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k Γ V), AbsIrrDistinct ρ → ∀ (W : Submodule k V) (hW : Stable ρ W), W ≠ ⊥ → (∀ U : Submodule k V, U ≤ W → Stable ρ U → U = ⊥ ∨ U = W) → Submodule.span k (Set.range fun g => (ρ g).restrict (hW g)) = ⊤ := by
  intro k Γ _ _ V _ _ _ ρ h W hW hne hirr
  obtain ⟨ι, _, _, Vs, hs, hI, -, hspan, -⟩ := h
  let D := LinearEquiv.ofBijective (DirectSum.coeLinearMap Vs) hI
  let p : ∀ j, V →ₗ[k] Vs j := fun j =>
    (DirectSum.component k ι (fun j => Vs j) j).comp D.symm.toLinearMap
  have hpdef : ∀ j v, p j v = D.symm v j := fun _ _ => rfl
  have hp : ∀ j g v, p j (ρ g v) = (ρ g).restrict (hs j g) (p j v) := by
    intro j g v
    have hv : v ∈ ⨆ i, Vs i := by rw [hI.submodule_iSup_eq_top]; trivial
    induction hv using Submodule.iSup_induction' with
    | mem i x hx =>
      by_cases hij : i = j
      · subst hij
        rw [hpdef, hpdef, hI.ofBijective_coeLinearMap_of_mem hx,
          hI.ofBijective_coeLinearMap_of_mem (hs i g x hx)]
        rfl
      · rw [hpdef, hpdef, hI.ofBijective_coeLinearMap_of_mem_ne hij hx,
          hI.ofBijective_coeLinearMap_of_mem_ne hij (hs i g x hx), map_zero]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
  obtain ⟨w0, hw0, hw0'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : ∃ j, p j w0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw0'
    have : D.symm w0 = 0 := DFinsupp.ext hcon
    simpa using this
  obtain ⟨j, hj⟩ := this
  exact span_eq_top_of_equivariant ρ _ (hspan j) (p j) (hp j) W hW w0 hw0 hj hirr
end GlobalTheory.Proof.span_restrict_eq_top_of_simple
