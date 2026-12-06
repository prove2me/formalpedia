-- Prove2me | solution 1 for ssc_d1_packed_call
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:12.392913+00:00
-- url     : https://prove2.me/submissions/0d2f2058-8a4a-4ca9-809a-c39e1c9970e5

import Definitions.hex_d8.hex_0b.Def_SscParameters
import Definitions.hex_0e.hex_7a.Def_SscPlacement
import Theorems.hex_fd.hex_58.Thm_ssc_d1_packing_parameters
import Theorems.hex_b8.hex_4d.Thm_ssc_d1_active_parameters
import Theorems.hex_08.hex_19.Thm_ssc_d1_packet_packing
import Mathlib.Data.Nat.Log


theorem solution (C : ℕ) (hC : 0<C) :
    ∃ s₀ : ℕ, ∀ (s d l r M : ℕ) (ends : Fin M → Fin l × Fin r), s₀≤s →
      let logSize := Nat.clog 2 s
      let a := Ssc.D1.packetLogSize logSize d
      let Δ := ⌈(s:ℝ)^(9/10:ℝ)⌉₊
      let H := 2*M/((64^a*64^a)*2^a)+1
      let labels := Ssc.D1.packingLabels ends a 64 (by decide)
      Ssc.D1.leafThreshold s logSize < M → M*8^d≤C*s →
      (∀ v, (Finset.univ.filter (fun i => (ends i).1=v)).card ≤ Δ) →
      (∀ v, (Finset.univ.filter (fun i => (ends i).2=v)).card ≤ Δ) →
      ∃ place : Fin M → (Fin H × Ssc.D1.Labels a 64) × Ssc.D1.SlotBits a,
        Function.Injective place ∧
        (∀ e i, labels e i =
          (if (place e).2 i then max ((place e).1.2 i).1 ((place e).1.2 i).2
           else min ((place e).1.2 i).1 ((place e).1.2 i).2,
           if (place e).2 i then min ((place e).1.2 i).1 ((place e).1.2 i).2
           else max ((place e).1.2 i).1 ((place e).1.2 i).2)) ∧
        Fintype.card (Fin H × Ssc.D1.Labels a 64)*2^a≤3*M ∧ 2*2^a≤Δ ∧
        ∀ i symbol, let rows := (Finset.univ.filter (fun e => (labels e i).1=symbol)).card
                    let cols := (Finset.univ.filter (fun e => (labels e i).2=symbol)).card
                    8*(rows+cols)≤M := by
  let threshold := max 10000 ((2*Ssc.D1.taperDenominator)^30*C^10)
  refine ⟨2^threshold,?_⟩
  intro s d l r M ends hs
  let L := Nat.clog 2 s
  let a := Ssc.D1.packetLogSize L d
  let Δ := ⌈(s:ℝ)^(9/10:ℝ)⌉₊
  have ht : 10000≤threshold := le_max_left .. 
  have size : 1<s := by
    have atleast : 2^1≤(2:ℕ)^threshold := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have logLarge : threshold≤L := by
    calc
      threshold = Nat.clog 2 (2^threshold) := (Nat.clog_pow 2 threshold (by decide)).symm
      _ ≤ _ := Nat.clog_monotone 2 hs
  dsimp only
  intro active shrink ldeg rdeg
  have bounds := ssc_d1_active_parameters s L M C d hC ((le_max_right ..).trans logLarge) active shrink
  have sufficient := ssc_d1_packing_parameters s L M a (ht.trans logLarge)
    (Nat.pow_pred_clog_lt_self (by decide : 1<2) size).le (Nat.le_pow_clog (by decide : 1<2) s)
    active bounds.2.2.2
  obtain ⟨_,sparse,room,degree,_,_⟩ := sufficient
  obtain ⟨place,injective,oriented,slots,groups⟩ := ssc_d1_packet_packing ends a 64 Δ (by decide) ldeg rdeg sparse room
  refine ⟨place,injective,oriented,slots,degree,?_⟩
  intro i z
  have count := (groups i z).2.2
  have shrinkGroup (ports : ℕ) (bound : ports*64≤6*M) : 8*ports≤M := by omega
  exact shrinkGroup _ count
