-- Prove2me | solution 1 for ssc_d1_greedy_schedule
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:28.118728+00:00
-- url     : https://prove2.me/submissions/dc6c4bf4-1151-49d0-8c72-394b8783e7d0

import Theorems.hex_cf.hex_df.Thm_ssc_d1_greedy_checks
import Theorems.hex_8c.hex_8e.Thm_ssc_d1_integer_degree
import Theorems.hex_fd.hex_58.Thm_ssc_d1_packing_parameters
import Theorems.hex_b8.hex_4d.Thm_ssc_d1_active_parameters


theorem solution (C : ℕ) (hC : 0<C) : ∃ s₀ : ℕ, ∀ (s depth : ℕ) {A : Type} (G : Ssc.D1.PortNetwork A),
    s₀≤s → G.Valid (Ssc.D1.degreeLimit s) → G.edges*8^depth≤C*s →
    (G.edges≤Ssc.D1.leafThreshold s (Nat.clog 2 s) → Ssc.D1.greedySchedule s depth G=none) ∧
    (Ssc.D1.leafThreshold s (Nat.clog 2 s)<G.edges → ∃ P : Ssc.D1.CallPlacement G,
      Ssc.D1.greedySchedule s depth G=some P ∧ P.Quantitative s depth ∧
        G.edges*(2*2^P.a-1)<2^(Ssc.D1.extensionDegree C s)) := by
  let threshold := max 10000 ((2*Ssc.D1.taperDenominator)^30*C^10)
  refine ⟨2^threshold,?_⟩
  intro s depth A G hs valid shrink
  refine ⟨fun leaf => by simp [Ssc.D1.greedySchedule,not_lt.mpr leaf],?_⟩
  intro active
  let L := Nat.clog 2 s
  let a := Ssc.D1.packetLogSize L depth
  let u := Ssc.D1.phaseWidth L depth
  let Δ := Ssc.D1.integerDegreeLimit s
  have degEq : Δ=Ssc.D1.degreeLimit s := (ssc_d1_integer_degree s).1
  have va : G.Valid Δ := degEq ▸ valid
  let plan := Ssc.D1.greedyPlan G a Δ va
  have ht : 10000≤threshold := le_max_left ..
  have sPos : 1<s := by
    have : 2^1≤(2:ℕ)^threshold := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have logLarge : threshold≤L := (Nat.clog_pow 2 threshold (by decide)).symm.le.trans (Nat.clog_monotone 2 hs)
  have bounds := ssc_d1_active_parameters s L G.edges C depth hC ((le_max_right ..).trans logLarge) active shrink
  obtain ⟨_,sparse,room,packet,small,_⟩ := ssc_d1_packing_parameters s L G.edges a (ht.trans logLarge)
    (Nat.pow_pred_clog_lt_self (by decide : 1<2) sPos).le (Nat.le_pow_clog (by decide : 1<2) s) active bounds.2.2.2
  have digit : u≤a := by
    dsimp [a,Ssc.D1.packetLogSize]
    rw [Finset.sum_range_succ]
    change u≤2*(_+u)
    omega
  have width : u≤G.edges := digit.trans ((Nat.lt_two_pow_self (n:=a)).le.trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0<64^a*64^a)).trans room))
  have check : plan.Pass s u Δ := ssc_d1_greedy_checks G s a u Δ va (Nat.zero_lt_of_lt active) ⟨bounds.2.1,width,digit⟩
    (degEq ▸ packet) small (degEq ▸ sparse) room
  let P := plan.checked s u Δ va check
  refine ⟨P,?_,?_,?_⟩
  · simp only [Ssc.D1.greedySchedule,if_pos active,dif_pos va,dif_pos check,P,plan,a,u,L,Δ]
  · obtain ⟨_,_,_,_,_,_,_,_,volume,_,groups⟩ := check
    refine ⟨rfl,rfl,degEq,?_,small,groups⟩
    change Fintype.card (Fin (Ssc.D1.packetCopies G.edges a) × Ssc.D1.Labels a 64)*2^a≤3*G.edges
    simpa [Ssc.D1.Labels,Fintype.card_fun] using volume
  · have cap : 2^a≤s := (Nat.le_self_pow (by decide : 1000≠0) _).trans small
    have edges : G.edges≤C*s := (Nat.le_mul_of_pos_right _ (by positivity : 0<8^depth)).trans shrink
    have bound : G.edges*(2*2^a-1)≤2*(C*s)*(s+1) := by
      calc
        _ ≤ (C*s)*(2*(s+1)) := Nat.mul_le_mul edges (by omega)
        _ = _ := by ring
    have sameWidth : P.a=a := by rcases check with ⟨_,_,_,_,_,_,_,_,_,_,_⟩; rfl
    rw [sameWidth]
    exact (Nat.lt_succ_of_le bound).trans_le (Nat.le_pow_clog (by decide : 1<2) _)
