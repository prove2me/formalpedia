-- Prove2me | solution 1 for GlobalTheory.CuspQuot.hasCuspImage_of_disjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:05:33.652015+00:00
-- url     : https://prove2.me/submissions/2103a456-9219-4670-9655-c418f814b8a4

import Mathlib
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChiDetSplitCentre
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_50.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCuspImageOfSplitInvariant
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspQuot
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CuspQuot
theorem _root_.solution (π : CuspSub E a) {N : Submodule ℂ (Sm E a)} (hN : IsStable N) (hd : Disjoint N π.V)
    {f ψ : Sm E a} (hψ : ψ ∈ π.V) (h0 : ψ ≠ 0) (hf : f - ψ ∈ N) : HasCuspImage f := by
  obtain ⟨C, hC, hc⟩ := hd.exists_isCompl
  let p := π.V.projectionOnto C hc.symm
  have hp : ∀ (x : π.V) n, n ∈ N → p (x.1 + n) = x := fun x n hn => by
    rw [map_add, Submodule.projectionOnto_apply_left, (Submodule.projectionOnto_apply_eq_zero_iff _).2 (hC hn), add_zero]
  refine ⟨π.V ⊔ N, π, p, Submodule.mem_sup.2 ⟨ψ, hψ, _, hf, add_sub_cancel _ _⟩, fun o g hg => ?_, ?_, fun o g hg => ?_⟩
  · obtain ⟨x, hx, n, hn, rfl⟩ := Submodule.mem_sup.1 hg
    rw [map_add]
    exact Submodule.add_mem_sup (π.stable o x hx) (hN o n hn)
  · rw [← add_sub_cancel ψ f, hp ⟨ψ, hψ⟩ _ hf]
    exact fun e => h0 (congrArg Subtype.val e)
  · obtain ⟨x, hx, n, hn, rfl⟩ := Submodule.mem_sup.1 hg
    rw [map_add, hp ⟨x, hx⟩ n hn]
    exact hp (π.op o ⟨x, hx⟩) _ (hN o n hn)
end GlobalTheory.CuspQuot
