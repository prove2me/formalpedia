-- Prove2me | solution 1 for CoordBoundaries.Throughput.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:40:04.260449+00:00
-- url     : https://prove2.me/submissions/f9566070-0940-4919-baea-60e5a6083157

import Mathlib
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_11.hex_ba.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Log
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Definitions.hex_fe.hex_0f.Def_CB_200
import Definitions.hex_96.hex_96.Def_CB_22
import Definitions.hex_45.hex_72.Def_CoordBoundaries_Throughput_Problem

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Top
open Alg Smp Wrap
abbrev encK : (ℕ × ℕ) ↪ List Bool := encPair encNat encUnary
abbrev encY : ((LInst × Option (ℕ × ℕ)) × List Bool) ↪ List Bool :=
  encPair (encPair encL (encOption encK)) encBits
abbrev encZ : (((LInst × Option (ℕ × ℕ)) × List Bool) × (ℕ × ℕ)) ↪ List Bool := encPair encY encK
theorem tz_tidy : ComputableTidilyInPolyTime tz encNat encUnary := by
  have hx : ComputableTidilyInPolyTime (fun k : ℕ => k ^^^ (k - 1)) encNat encNat :=
    (by fun_prop : ComputableInPolyTime (fun k : ℕ => k ^^^ (k - 1)) encNat encNat).tidy
  exact ComputableTidilyInPolyTime.binary_log_two.comp hx
theorem tzB_tidy : ComputableTidilyInPolyTime tz encNat encNat :=
  ComputableTidilyInPolyTime.unary_to_binary.comp tz_tidy
theorem kMode_eq (k : ℕ) : kMode k = (tz k).testBit 0 := by
  simp [kMode, Nat.testBit_zero]
theorem kMode_tidy : ComputableTidilyInPolyTime kMode encNat encBool := by
  have h := ComputableTidilyInPolyTime.binary_testBit tzB_tidy
    (ComputableTidilyInPolyTime.const (α := ℕ) (encIn := encNat) 0)
  simpa only [← kMode_eq] using h
theorem kQ_tidy : ComputableTidilyInPolyTime kQ encNat encNat := by
  unfold kQ
  exact ComputableTidilyInPolyTime.binary_div' tzB_tidy (ComputableTidilyInPolyTime.const 2)
theorem kH_tidy : ComputableTidilyInPolyTime kH encNat encNat := by
  unfold kH
  have h1 : ComputableTidilyInPolyTime (fun k => tz k + 1) encNat encNat :=
    ComputableTidilyInPolyTime.binary_add' tzB_tidy (ComputableTidilyInPolyTime.const 1)
  have h2 := (ComputableInPolyTime.binary_shiftRight).tidy.comp
    ((ComputableTidilyInPolyTime.id' (encIn := encNat)).prod h1)
  exact h2
section
variable {γ : Type} {enc : γ ↪ List Bool}
theorem better_tidy {L : γ → LInst} {s t : γ → LSched}
    (hL : ComputableTidilyInPolyTime L enc encL) (hs : ComputableTidilyInPolyTime s enc encS)
    (ht : ComputableTidilyInPolyTime t enc encS) :
    ComputableTidilyInPolyTime (fun x => better (L x) (s x) (t x)) enc encS :=
  better_polytime'.tidy.comp (hL.prod (hs.prod ht))
end
theorem EX_tidy : ComputableTidilyInPolyTime EX (encPair encNat (encPair encUnary encL)) encS :=
  EX_spec.1.tidy
theorem LM_tidy : ComputableTidilyInPolyTime LM (encPair encUnary (encPair encL encBits)) encS :=
  LM_spec.1.tidy
theorem MN1_tidy :
    ComputableTidilyInPolyTime MN1 (encPair encNat (encPair encUnary (encPair encL encBits))) encS :=
  MN1_spec.1.tidy
theorem MN2_tidy :
    ComputableTidilyInPolyTime MN2 (encPair encNat (encPair encUnary (encPair encL encBits))) encS :=
  MN2_spec.1.tidy
theorem body_tidy : ComputableTidilyInPolyTime
    (fun z : ((LInst × Option (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => Gpad z.2.1 z.2.2 z.1.1.1 z.1.2)
    encZ encS := by
  have hK : ComputableTidilyInPolyTime
      (fun z : ((LInst × Option (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => z.2.1) encZ encNat := by fun_prop
  have hF : ComputableTidilyInPolyTime
      (fun z : ((LInst × Option (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => z.2.2) encZ encUnary := by fun_prop
  have hL : ComputableTidilyInPolyTime
      (fun z : ((LInst × Option (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => z.1.1.1) encZ encL := by fun_prop
  have hC : ComputableTidilyInPolyTime
      (fun z : ((LInst × Option (ℕ × ℕ)) × List Bool) × (ℕ × ℕ) => z.1.2) encZ encBits := by fun_prop
  have hEX := EX_tidy.comp ((kH_tidy.comp hK).prod (hF.prod hL))
  have hLM := LM_tidy.comp (hF.prod (hL.prod hC))
  have hM1 := MN1_tidy.comp ((kQ_tidy.comp hK).prod (hF.prod (hL.prod hC)))
  have hM2 := MN2_tidy.comp ((kQ_tidy.comp hK).prod (hF.prod (hL.prod hC)))
  have hM := ComputableTidilyInPolyTime.cond (kMode_tidy.comp hK) hM2 hM1
  exact better_tidy hL (better_tidy hL hEX hLM) hM
theorem Gcore_eq (L : LInst) (o : Option (ℕ × ℕ)) (cs : List Bool) :
    Gcore L o cs = o.elim (EX (2, 3 ^ eEX 2, L)) (fun kf => Gpad kf.1 kf.2 L cs) := by
  cases o <;> rfl
theorem Gcore_tidy : ComputableTidilyInPolyTime
    (fun y : (LInst × Option (ℕ × ℕ)) × List Bool => Gcore y.1.1 y.1.2 y.2) encY encS := by
  have hv : ComputableTidilyInPolyTime
      (fun y : (LInst × Option (ℕ × ℕ)) × List Bool => y.1.2) encY (encOption encK) := by fun_prop
  have hL : ComputableTidilyInPolyTime
      (fun y : (LInst × Option (ℕ × ℕ)) × List Bool => y.1.1) encY encL := by fun_prop
  have hfb : ComputableTidilyInPolyTime
      (fun y : (LInst × Option (ℕ × ℕ)) × List Bool => EX (2, 3 ^ eEX 2, y.1.1)) encY encS :=
    EX_tidy.comp ((ComputableTidilyInPolyTime.const 2).prod
      ((ComputableTidilyInPolyTime.const _).prod hL))
  have h := @ComputableTidilyInPolyTime.optionElimWithInput _ _ encY encK _ encS
    (fun y : (LInst × Option (ℕ × ℕ)) × List Bool => y.1.2)
    (fun y : (LInst × Option (ℕ × ℕ)) × List Bool => EX (2, 3 ^ eEX 2, y.1.1))
    (fun y kf => Gpad kf.1 kf.2 y.1.1 y.2) hv hfb body_tidy
  have he : (fun y : (LInst × Option (ℕ × ℕ)) × List Bool => Gcore y.1.1 y.1.2 y.2) =
      (fun y => (y.1.2).elim (EX (2, 3 ^ eEX 2, y.1.1)) (fun kf => Gpad kf.1 kf.2 y.1.1 y.2)) := by
    funext y; exact Gcore_eq _ _ _
  rw [he]; exact h
theorem G_polytime : ComputableInPolyTime G (encPair (encList encIntBin) encBits) (encList encIntBin) := by
  apply ComputableInPolyTime.of_tidy
  have hp : ComputableTidilyInPolyTime (fun x : List ℤ × List Bool => (parseIn x.1, x.2))
      (encPair (encList encIntBin) encBits) encY :=
    (parseIn_polytime'.tidy.comp (ComputableTidilyInPolyTime.fst _ _)).prod
      (ComputableTidilyInPolyTime.snd _ _)
  exact toOut_polytime'.tidy.comp (Gcore_tidy.comp hp)
end CoordBoundaries.Throughput.Top
end

section
open Classical CongruencyTU Turing Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.Top
open Alg Smp Wrap
theorem le_maxAbs_of_mem (y : List ℤ) (z : ℤ) (hz : z ∈ y) : z.natAbs ≤ maxAbs y := by
  unfold maxAbs
  induction y with
  | nil => simp at hz
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hz with h | h
    · subst h; exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)
theorem toNat_getD_le (y : List ℤ) (i : ℕ) : (y.getD i 0).toNat ≤ maxAbs y := by
  by_cases hi : i < y.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact le_trans (by omega) (le_maxAbs_of_mem y _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega)]; simp
theorem feasB_entries (L : LInst) (s : LSched) (h : feasB L s = true) (t : ℕ × ℕ × ℕ) (ht : t ∈ s) :
    t.1 < L.2.length ∧ t.2.1 < L.1 ∧ t.2.2 + (job L t.1).1 ≤ (job L t.1).2.2 := by
  unfold feasB at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, h2⟩, _⟩ := h
  obtain ⟨⟨⟨a, b⟩, _⟩, d⟩ := h2 t ht
  exact ⟨a, b, d⟩
theorem parse_entries (y : List ℤ) (t : ℕ × ℕ × ℕ)
    (h : t.1 < (parseIn y).1.2.length ∧ t.2.1 < (parseIn y).1.1 ∧
      t.2.2 + (job (parseIn y).1 t.1).1 ≤ (job (parseIn y).1 t.1).2.2) :
    t.1 ≤ maxAbs y ∧ t.2.1 ≤ maxAbs y ∧ t.2.2 ≤ maxAbs y := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [parseIn, List.length_map, List.length_range] at h1 h2
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (le_of_lt (lt_of_lt_of_le h1 (min_le_left _ _))) (toNat_getD_le _ _)
  · exact le_trans (le_of_lt h2) (toNat_getD_le _ _)
  · have hj : job (parseIn y).1 t.1 = ((y.getD (2 + 3 * t.1) 0).toNat, (y.getD (3 + 3 * t.1) 0).toNat,
        (y.getD (4 + 3 * t.1) 0).toNat) := by
      unfold job
      simp only [parseIn]
      rw [List.getD_eq_getElem _ _ (by simpa using h1)]
      simp
    rw [hj] at h3
    exact le_trans (by simp only at h3; omega) (toNat_getD_le y (4 + 3 * t.1))
theorem feasB_Gcore_out (L : LInst) (o : Option (ℕ × ℕ)) (cs : List Bool) : feasB L (Gcore L o cs) = true := by
  cases o with
  | none => exact EX_spec.2.1 (2, 3 ^ eEX 2, L)
  | some kf => exact feasB_better' _ _ _
theorem G_out (y : List ℤ) (cs : List Bool) : ∀ z ∈ G (y, cs), z.natAbs ≤ maxAbs y := by
  intro z hz
  unfold G toOut at hz
  obtain ⟨t, ht, hzt⟩ := List.mem_flatMap.mp hz
  have hf := feasB_Gcore_out (parseIn (y, cs).1).1 (parseIn (y, cs).1).2 (y, cs).2
  obtain ⟨a, b, c⟩ := parse_entries y t (feasB_entries _ _ hf t ht)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzt
  rcases hzt with h | h | h <;> subst h <;> simpa
end CoordBoundaries.Throughput.Top
end

section
open Classical
open CoordBoundaries.Throughput in
theorem solution :
    ∃ p : Polynomial ℕ, ∀ ε : ℝ, 0 < ε →
      (∃ c : ℕ, ApproxWithin (17 / 13 + ε) (fun _ => True)
          (fun I => (max 1 I.n) ^ c * p.eval (N I))) ∧
      (∃ c : ℕ, ApproxWithin (21 / 17 + ε) (fun _ => True)
          (fun I => (max 1 (I.n * I.T)) ^ c * p.eval (N I))) := by
  obtain ⟨p, h⟩ := Wrap.approx_of_G Top.G Top.G_polytime Top.GSpec_G Top.G_out
  refine ⟨p, fun ε hε => ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := h false ε hε
    exact ⟨c, by simpa [Wrap.rho, Wrap.vOf] using hc⟩
  · obtain ⟨c, hc⟩ := h true ε hε
    exact ⟨c, by simpa [Wrap.rho, Wrap.vOf] using hc⟩
end

