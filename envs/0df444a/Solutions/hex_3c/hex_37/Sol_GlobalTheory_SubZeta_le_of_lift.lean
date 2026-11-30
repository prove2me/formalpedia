-- Prove2me | solution 1 for GlobalTheory.SubZeta.le_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:57.388351+00:00
-- url     : https://prove2.me/submissions/85270c15-0aaa-47de-8a33-86cf3abdccfb

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon
import Theorems.hex_fe.hex_0d.Thm_GlobalTheory_SubZeta_consL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.SubZeta
theorem _root_.solution {r : ℕ} (M1 M2 : Submodule O (Fin (r+1) → O)) (g : O)
    (hI : M1.map (headL r) ≤ Ideal.span {g}) (hc : M1.comap (consL r) ≤ M2.comap (consL r))
    (w1 w2 : Fin (r+1) → O) (hw1 : w1 ∈ M1) (hw2 : w2 ∈ M2) (h1 : w1 0 = g) (h2 : w2 0 = g)
    (hd : Fin.tail w1 - Fin.tail w2 ∈ M2.comap (consL r)) : M1 ≤ M2 := by
  intro x hx
  have hx0 : x 0 ∈ Ideal.span {g} := hI (Submodule.mem_map_of_mem hx)
  obtain ⟨c, hc'⟩ := Ideal.mem_span_singleton'.mp hx0
  have hA : Fin.tail x - c • Fin.tail w1 ∈ M2.comap (consL r) := by
    apply hc
    rw [Submodule.mem_comap]
    have : consL r (Fin.tail x - c • Fin.tail w1) = x - c • w1 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [consL_apply, h1, hc']
      · simp [consL_apply, Fin.tail]
    rw [this]
    exact M1.sub_mem hx (M1.smul_mem c hw1)
  have key : x = consL r (Fin.tail x - c • Fin.tail w1) + c • consL r (Fin.tail w1 - Fin.tail w2)
      + c • w2 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [consL_apply, h2, hc']
    · simp only [consL_apply, Fin.tail, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Fin.cons_succ,
        smul_eq_mul]
      ring
  rw [key]
  exact M2.add_mem (M2.add_mem hA (M2.smul_mem c hd)) (M2.smul_mem c hw2)
end GlobalTheory.SubZeta
