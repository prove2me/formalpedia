-- Prove2me | solution 1 for ssc_d1_packet_packing
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:51.033042+00:00
-- url     : https://prove2.me/submissions/2af4f93e-1475-4244-aafd-4c171f619206

import Definitions.hex_0e.hex_7a.Def_SscPlacement
import Theorems.hex_e1.hex_1f.Thm_ssc_d1_packet_embedding
import Theorems.hex_10.hex_54.Thm_ssc_d1_packing_padding
import Theorems.hex_32.hex_ec.Thm_ssc_d1_group_ports
import Mathlib.Tactic.Ring
import Theorems.hex_65.hex_b3.Thm_ssc_d1_packet_slots


theorem solution {l r M : ℕ} (ends : Fin M → Fin l × Fin r) (a c Δ : ℕ) (hc : 0 < c)
    (leftDegree : ∀ v, (Finset.univ.filter (fun i => (ends i).1 = v)).card ≤ Δ)
    (rightDegree : ∀ v, (Finset.univ.filter (fun i => (ends i).2 = v)).card ≤ Δ)
    (sparse : 2*(c^a*c^a)^2*Δ ≤ M) (room : (c^a*c^a)*2^a ≤ M) :
    let H := 2*M/((c^a*c^a)*2^a)+1
    let labels := Ssc.D1.packingLabels ends a c hc
    ∃ place : Fin M → (Fin H × Ssc.D1.Labels a c) × Ssc.D1.SlotBits a,
      Function.Injective place ∧
      (∀ e i, labels e i =
        (if (place e).2 i then max ((place e).1.2 i).1 ((place e).1.2 i).2
         else min ((place e).1.2 i).1 ((place e).1.2 i).2,
         if (place e).2 i then min ((place e).1.2 i).1 ((place e).1.2 i).2
         else max ((place e).1.2 i).1 ((place e).1.2 i).2)) ∧
      Fintype.card (Fin H × Ssc.D1.Labels a c)*2^a ≤ 3*M ∧
      ∀ i symbol, let rows := (Finset.univ.filter (fun e => (labels e i).1 = symbol)).card
                  let cols := (Finset.univ.filter (fun e => (labels e i).2 = symbol)).card
                  rows*c ≤ 3*M ∧ cols*c ≤ 3*M ∧ (rows+cols)*c ≤ 6*M := by
  let k := c^a
  let H := 2*M/((k*k)*2^a)+1
  let f := Ssc.D1.greedyColoring ends k (pow_pos hc _)
  let labels := Ssc.D1.packingLabels ends a c hc
  have pad := ssc_d1_packing_padding ends k Δ (2^a) (pow_pos hc _) (Nat.two_pow_pos _)
    leftDegree rightDegree sparse room
  have capacity (label : Ssc.D1.Labels a c) :
      (Finset.univ.filter (fun i => labels i=label)).card ≤ H*2^a := by
    have fibers : Finset.univ.filter (fun i => labels i=label) =
        Finset.univ.filter (fun i => Ssc.D1.edgeColor ends f i = Ssc.D1.labelDigits.symm label) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Ssc.D1.labelDigits.eq_symm_apply.symm
    rw [fibers]
    exact pad.1 _
  let place := Ssc.D1.placeEdge labels capacity
  obtain ⟨injective,decoded⟩ := ssc_d1_packet_embedding labels capacity
  have size : (H*2^a)*(c*c)^a ≤ 3*M := by rw [mul_pow]; exact pad.2
  refine ⟨place, injective, ?_, ?_, fun i symbol => ssc_d1_group_ports labels (H*2^a) capacity size i symbol⟩
  · intro e i
    have back := congrFun (decoded e) i
    exact back.symm.trans ((ssc_d1_packet_slots a c H).2.1 (place e).1 (place e).2 i)
  · rw [(ssc_d1_packet_slots a c H).2.2.1]
    calc
      _ = (H*2^a)*(c*c)^a := by ring
      _ ≤ _ := size
