-- Prove2me | solution 1 for GlobalTheory.Mem.GrpCount.card_unipCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:27:51.52485+00:00
-- url     : https://prove2.me/submissions/cf416fe9-589f-4135-baad-149804b319a2

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
import Theorems.hex_34.hex_4a.Thm_GlobalTheory_Mem_GrpCount_card_unitri
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GrpCount
variable {κ : Type} [CommRing κ] {r : ℕ}
namespace GlobalTheory.Mem.GrpCount
theorem _root_.solution (a c : ℕ) : Nat.card (unipCol κ r a c) =
    Nat.card κ ^ Nat.card {p : Fin r × Fin r // p.1 < p.2 ∧ ¬ (a ≤ p.1.val ∧ p.1.val < c ∧ p.2.val = c)} := by
  refine card_unitri (fun i j => i < j ∧ ¬ (a ≤ i.val ∧ i.val < c ∧ j.val = c)) (fun _ _ h => h.1) _ fun g => ?_
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    refine ⟨fun i j hij => h0 hij, h1, fun i j hij hn => ?_⟩
    have : a ≤ i.val ∧ i.val < c ∧ j.val = c := by
      by_contra hc
      exact hn ⟨hij, hc⟩
    exact h2 i j this.1 this.2.1 this.2.2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨⟨fun i j hij => h0 i j hij, h1⟩, fun i j ha hc hj => h2 i j ?_ ?_⟩
    · show i.val < j.val; omega
    · rintro ⟨-, hn⟩; exact hn ⟨ha, hc, hj⟩
end GlobalTheory.Mem.GrpCount
