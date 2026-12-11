-- Prove2me | solution 1 for NielsenSemitaLogic.StandardTM_compact_discharge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:25:01.930945+00:00
-- url     : https://prove2.me/submissions/8c2450cb-60cf-4fe1-a464-67f9a12c1347

import Mathlib
import Definitions.hex_a2.hex_8f.Def_NS_Bool3CNF
import Definitions.hex_1c.hex_32.Def_NS_Complexity
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding
import Definitions.hex_04.hex_d8.Def_NS_Charge
open NielsenSemitaLogic
theorem solution
    (h_cl : SAT3Language ∈ ClassP StandardTMModel → PEqNP StandardTMModel)
    (L : LevinCover {φ : Formula3CNF // IsSatisfiable φ})
    (h_br : UniformCollapse L → SAT3Language ∈ ClassP StandardTMModel)
    (E : SATEncoding L) (C : CompactClosure E)
    (H : HopfCharge E) (S : ContractionSpectrum E H)
    (haar : ∀ x ∈ C.F,
      (∀ φ : {φ : Formula3CNF // IsSatisfiable φ}, E.encode φ ≠ x) →
        S.eigMod x < 1) :
    PEqNP StandardTMModel ∧
      ∃ K : ℕ, (∀ φ : {φ : Formula3CNF // IsSatisfiable φ}, φ ∈ L.stage K) ∧
        IsPolyBound (runtimeAtStage K) := by
  let _ := E.top
  have hmono : Monotone E.openStage := monotone_nat_of_le_succ E.openStage_nested
  have hcov : CoversClosure E C := by
    intro x hx
    by_cases hx2 : ∃ φ, E.encode φ = x
    · obtain ⟨φ, rfl⟩ := hx2
      obtain ⟨k, hk⟩ := L.exhaustive φ
      exact Set.mem_iUnion.2 ⟨k, (E.encode_respects k φ).1 hk⟩
    · push Not at hx2
      have h := haar x hx hx2
      have hpos : 0 < 1 - S.eigMod x := by linarith
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt hpos
      exact Set.mem_iUnion.2 ⟨q, H.charge_in_stage x q
        (S.contraction_gives_charge x q (by linarith))⟩
  obtain ⟨K, hK⟩ := C.isCompact.elim_directed_cover E.openStage
    (fun k => E.openStage_isOpen k) hcov hmono.directed_le
  have hcol : UniformCollapse L :=
    ⟨K, fun φ => (E.encode_respects K φ).2 (hK (C.contains_image φ))⟩
  refine ⟨h_cl (h_br hcol), K, ?_, ?_⟩
  · exact fun φ => (E.encode_respects K φ).2 (hK (C.contains_image φ))
  · refine ⟨K * 2 ^ K, K, fun n => ?_⟩
    unfold runtimeAtStage
    have h1 : (n + 1) ^ K ≤ 2 ^ K * (n ^ K + 1) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rcases Nat.eq_zero_or_pos K with rfl | hK0
        · simp
        · simp [zero_pow hK0.ne']
          exact Nat.one_le_two_pow
      · calc (n + 1) ^ K ≤ (2 * n) ^ K := Nat.pow_le_pow_left (by omega) K
          _ = 2 ^ K * n ^ K := by rw [mul_pow]
          _ ≤ 2 ^ K * (n ^ K + 1) := Nat.mul_le_mul_left _ (by omega)
    calc K * (n + 1) ^ K ≤ K * (2 ^ K * (n ^ K + 1)) := Nat.mul_le_mul_left _ h1
      _ = K * 2 ^ K * n ^ K + K * 2 ^ K := by ring
