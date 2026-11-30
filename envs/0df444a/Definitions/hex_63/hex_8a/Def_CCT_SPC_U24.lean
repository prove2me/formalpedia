-- Prove2me | Definitions.hex_63.hex_8a.Def_CCT_SPC_U24
-- name    : CCT_SPC_U24
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:11:44.340723+00:00
-- url     : https://prove2.me/theorems/638a7735-61c9-59fb-85ca-174fb70444b7
-- title:
--   Schedule-and-packing word program, support unit 24
-- statement:
--   Support unit 24 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPR`.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_89.hex_08.Def_CCT_SPC_U23

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SPI

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SP.SPR

theorem spr_irel_eq {W : ℕ} (B : St W) (A : ISt) (h : IRel B A) : B = toBV W A := by
  obtain ⟨h1, h2, h3⟩ := h
  cases B
  simp only [toBV, St.mk.injEq]
  exact ⟨funext h1, funext fun t => funext (h2 t), funext h3⟩

theorem spr_final : PrepSpec prepProg := by
  refine ⟨10000, fun W O G r hG hr hV => ?_⟩
  set S := G.n + G.arcs.length + tcap G + 2 with hS
  have hS1 : 1 ≤ S := by omega
  set K := 1000 * S ^ 5 with hKdef
  have hK : SprK G K := le_rfl
  have hrun := spr_pre4 K G hG r hr hK _ (SprPost G r) (fun B hB => spr_branch K G hG r hr hK B hB)
  obtain ⟨t, A', E, hpost, ht⟩ := hrun

  unfold ValB at hV
  set FP := 10000 * (G.n + G.arcs.length + 1) with hFP
  have h56 : S ^ 5 ≤ S ^ 6 := Nat.pow_le_pow_right hS1 (by norm_num)
  have hKlt : K < 2 ^ (W - 1) := by
    have a : K ≤ 2 ^ 20 * (FP + 1) * S ^ 6 := by
      have : 1000 * S ^ 5 ≤ 2 ^ 20 * S ^ 6 := by
        have : (1000 : ℕ) ≤ 2 ^ 20 := by norm_num
        exact Nat.mul_le_mul this h56
      calc K = 1000 * S ^ 5 := rfl
        _ ≤ 2 ^ 20 * S ^ 6 := this
        _ ≤ 2 ^ 20 * S ^ 6 * (FP + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ = 2 ^ 20 * (FP + 1) * S ^ 6 := by ring
    exact lt_of_le_of_lt a hV
  have hW : 1 ≤ W := by
    by_contra h0
    have hW0 : W = 0 := by omega
    rw [hW0] at hV
    simp at hV

  have hl1 := (spr_K_lin G K hK).1
  unfold sprS5 at hl1
  have hbnd : (sprA0 G r).Bnd K := by
    refine ⟨fun _ => by simp [sprA0], fun _ _ => by simp [sprA0], fun j => ?_⟩
    obtain ⟨b1, b2⟩ := spr_iw_bound G hG r hr j
    simp only [sprA0]
    rw [abs_le]; constructor <;> push_cast at b2 ⊢ <;> omega
  obtain ⟨B', HE, hrel⟩ := IExec.sim (O := O) hKlt hW E hbnd (toBV W (sprA0 G r))
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  rw [spr_irel_eq B' A' hrel] at HE

  have hcap : tcap (prepG G r) ≤ G.n + G.arcs.length + tcap G := by
    rw [spr_tcap_prep]; have := spr_cap_P_le G r G.n le_rfl; omega
  have hz : Nat.clog 2 (tcap (prepG G r)) ≤ Nat.size (G.n + G.arcs.length + tcap G) :=
    (spr_clog_le_size _).trans (Nat.size_le_size hcap)
  set z := Nat.size (G.n + G.arcs.length + tcap G)
  set N := G.n + G.arcs.length + 1
  have hNz : z ≤ N * z := Nat.le_mul_of_pos_left z (by omega)
  have e : 10000 * N * (z + 2) = 10000 * (N * z) + 20000 * N := by ring
  refine ⟨t, [], A', HE, ?_, rfl, ?_, ?_⟩
  · refine ht.trans ?_
    rw [e, cC_1]
    have hm := max_le_add_of_nonneg (a := 4 + (G.n * (40 + 7) + 10))
      (b := 3000 * N + 8 * Nat.clog 2 (tcap (prepG G r))) (Nat.zero_le _) (Nat.zero_le _)
    omega
  · rw [hpost.1]; omega
  · exact hpost.2

end ChenCapacityTerminals.Exact.SPI


end


