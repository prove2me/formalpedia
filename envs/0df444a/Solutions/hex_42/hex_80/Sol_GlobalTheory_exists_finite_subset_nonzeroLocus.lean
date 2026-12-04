-- Prove2me | solution 1 for GlobalTheory.exists_finite_subset_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:41.277312+00:00
-- url     : https://prove2.me/submissions/39207ec5-4ef0-42e9-a860-650b88cb8f79

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_a4.hex_60.Thm_GlobalTheory_nonzeroLocus_add_le
import Theorems.hex_47.hex_76.Thm_GlobalTheory_nonzeroLocus_secScale
import Theorems.hex_d5.hex_87.Thm_GlobalTheory_nonzeroLocus_secZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {k : Type v} [Field k] [Infinite k] [Algebra k Γ(X, ⊤)]
namespace GlobalTheory
theorem _root_.solution {W : Type*} [AddCommGroup W] [Module k W]
    (φ : W →ₛₗ[algebraMap k Γ(X, ⊤)] L.Sec) {S : Set X} (hS : S.Finite)
    (h : ∀ x ∈ S, ∃ w, x ∈ nonzeroLocus (φ w)) : ∃ w, S ⊆ nonzeroLocus (φ w) := by
  have := hS.to_subtype
  let p : S → Submodule k W := fun x =>
    { carrier := {w | x.1 ∉ nonzeroLocus (φ w)}
      add_mem' := fun {a b} ha hb hx => by
        rw [map_add] at hx
        exact (nonzeroLocus_add_le _ _ hx).elim ha hb
      zero_mem' := fun hx => by
        rw [map_zero] at hx
        exact nonzeroLocus_secZero.le hx
      smul_mem' := fun c a ha hx => by
        rw [φ.map_smulₛₗ] at hx
        exact ha ((nonzeroLocus_secScale _ _).le hx).2 }
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p fun x hx =>
    have ⟨w, hw⟩ := h x x.2
    (hx.ge (Submodule.mem_top (x := w)) :) hw
  exact ⟨w, fun x hx => not_not.1 (hw ⟨x, hx⟩)⟩
end GlobalTheory
