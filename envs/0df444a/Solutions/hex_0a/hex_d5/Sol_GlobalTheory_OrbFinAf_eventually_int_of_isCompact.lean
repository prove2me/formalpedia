-- Prove2me | solution 1 for GlobalTheory.OrbFinAf.eventually_int_of_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:09:56.449043+00:00
-- url     : https://prove2.me/submissions/a103c2eb-b634-423a-963d-7a5241404b5b

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompactUnitaryAdelicImageIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf
namespace GlobalTheory.OrbFinAf
theorem _root_.solution {p : ℕ} (K : Set (AfP p)) (hK : IsCompact K) :
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ a ∈ K, AfP.eval v a ∈ v.1.adicCompletionIntegers ℚ := by
  obtain ⟨s, hs⟩ := hK.elim_directed_cover
    (fun s : Finset (AwayP p) => {z : AfP p | ∀ v ∉ s, AfP.eval v z ∈ v.1.adicCompletionIntegers ℚ})
    (fun s => RestrictedProduct.isOpen_forall_imp_mem (fun v => Valued.isOpen_valuationSubring _) (p := fun v => v ∉ s))
    (fun y _ => by
      have h : {v : AwayP p | ¬ AfP.eval v y ∈ v.1.adicCompletionIntegers ℚ}.Finite := y.2
      refine Set.mem_iUnion.2 ⟨h.toFinset, fun v hv => ?_⟩
      by_contra hc
      exact hv ((Set.Finite.mem_toFinset _).2 hc))
    (fun s t => ⟨s ∪ t, fun y hy v hv => hy v fun h => hv (Finset.mem_union_left _ h),
      fun y hy v hv => hy v fun h => hv (Finset.mem_union_right _ h)⟩)
  rw [Filter.eventually_cofinite]
  refine (s.finite_toSet).subset fun v hv => ?_
  by_contra hvs
  exact hv fun a ha => hs ha v hvs
end GlobalTheory.OrbFinAf
