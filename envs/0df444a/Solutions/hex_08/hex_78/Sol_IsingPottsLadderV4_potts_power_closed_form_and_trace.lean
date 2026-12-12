-- Prove2me | solution 1 for IsingPottsLadderV4.potts_power_closed_form_and_trace
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:46:51.241169+00:00
-- url     : https://prove2.me/submissions/e0bbe85c-f3b0-4fc5-8f0c-c1a47aeb50ed

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_8b.hex_68.Thm_IsingPottsLadderV4_sumFin_congr
import Theorems.hex_87.hex_ce.Thm_IsingPottsLadderV4_sumFin_scale

open IsingPottsLadderV4

theorem solution (q : Nat) (a b : Int) (n : Nat) :
    (∀ i j, i < q → j < q →
      (q : Int) * pottsApplyPow q a b (fun k => if k = j then 1 else 0) n i =
      if i = j then pottsDiagScaled q a b n else pottsOffScaled q a b n) ∧
    (q : Int) * sumFin (fun i => pottsApplyPow q a b (fun k => if k = i then 1 else 0) n i) q =
      (q : Int) * pottsDiagScaled q a b n := by
  have hrec : ∀ m,
      pottsDiagScaled q a b (m + 1) =
        a * pottsDiagScaled q a b m + ((q : Int) - 1) * b * pottsOffScaled q a b m ∧
      pottsOffScaled q a b (m + 1) =
        b * pottsDiagScaled q a b m + (a + ((q : Int) - 2) * b) * pottsOffScaled q a b m := by
    intro m
    unfold pottsDiagScaled pottsOffScaled
    simp only [Int.pow_succ]
    constructor <;> grind
  have hentry : ∀ m i j, i < q → j < q →
      (q : Int) * pottsApplyPow q a b (fun k => if k = j then 1 else 0) m i =
      if i = j then pottsDiagScaled q a b m else pottsOffScaled q a b m := by
    intro m
    induction m with
    | zero =>
      intro i j _ _
      simp only [pottsApplyPow, pottsDiagScaled, pottsOffScaled, Int.pow_zero]
      by_cases hij : i = j <;> simp [hij] <;> grind
    | succ m ih =>
      intro i j hi hj
      simp only [pottsApplyPow, pottsApply]
      rw [← sumFin_scale]
      have hrew : sumFin (fun k => (q : Int) * (pottsMat a b i k * pottsApplyPow q a b (fun l => if l = j then 1 else 0) m k)) q =
          sumFin (fun k => pottsMat a b i k * (if k = j then pottsDiagScaled q a b m else pottsOffScaled q a b m)) q := by
        apply sumFin_congr
        intro k hk
        have := ih k j hk hj
        have hassoc : (q : Int) * (pottsMat a b i k * pottsApplyPow q a b (fun l => if l = j then 1 else 0) m k) =
            pottsMat a b i k * ((q : Int) * pottsApplyPow q a b (fun l => if l = j then 1 else 0) m k) := by grind
        rw [hassoc, this]
      rw [hrew]
      -- Compute sum over k < q explicitly by splitting out k = i and k = j
      have hsplit : ∀ r, r ≤ q →
          sumFin (fun k => pottsMat a b i k * (if k = j then pottsDiagScaled q a b m else pottsOffScaled q a b m)) r =
          (r : Int) * b * pottsOffScaled q a b m +
          (if i < r then (a - b) * pottsOffScaled q a b m else 0) +
          (if j < r then (if i = j then a else b) * (pottsDiagScaled q a b m - pottsOffScaled q a b m) else 0) := by
        intro r hr
        induction r with
        | zero => simp [sumFin]
        | succ r ihr =>
          rw [sumFin, ihr (by omega)]
          dsimp only [pottsMat]
          by_cases hir : i = r
          · subst hir
            have h1 : ¬ (i < i) := by omega
            have h2 : i < i + 1 := by omega
            by_cases hij : i = j
            · subst hij
              simp only [h1, h2, ↓reduceIte]; grind
            · by_cases hjl : j < i
              · have hjl' : j < i + 1 := by omega
                simp only [h1, h2, hij, hjl, hjl', ↓reduceIte]; grind
              · have hjl' : ¬ (j < i + 1) := by omega
                simp only [h1, h2, hij, hjl, hjl', ↓reduceIte]; grind
          · by_cases hjr : r = j
            · subst hjr
              have h1 : ¬ (r < r) := by omega
              have h2 : r < r + 1 := by omega
              by_cases hil : i < r
              · have hil' : i < r + 1 := by omega
                simp only [hir, h1, h2, hil, hil', ↓reduceIte]; grind
              · have hil' : ¬ (i < r + 1) := by omega
                simp only [hir, h1, h2, hil, hil', ↓reduceIte]; grind
            · have hne_ir : ¬ (i = r) := hir
              have hne_rj : ¬ (r = j) := hjr
              by_cases hil : i < r
              · have hil' : i < r + 1 := by omega
                by_cases hjl : j < r
                · have hjl' : j < r + 1 := by omega
                  simp only [hne_ir, hne_rj, hil, hil', hjl, hjl', ↓reduceIte]; grind
                · have hjl' : ¬ (j < r + 1) := by omega
                  simp only [hne_ir, hne_rj, hil, hil', hjl, hjl', ↓reduceIte]; grind
              · have hil' : ¬ (i < r + 1) := by omega
                by_cases hjl : j < r
                · have hjl' : j < r + 1 := by omega
                  simp only [hne_ir, hne_rj, hil, hil', hjl, hjl', ↓reduceIte]; grind
                · have hjl' : ¬ (j < r + 1) := by omega
                  simp only [hne_ir, hne_rj, hil, hil', hjl, hjl', ↓reduceIte]; grind
      rw [hsplit q (Nat.le_refl q)]
      simp only [hi, hj, ↓reduceIte]
      have ⟨hd_rec, ho_rec⟩ := hrec m
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]; rw [hd_rec]; grind
      · simp only [hij, ↓reduceIte]; rw [ho_rec]; grind
  refine ⟨hentry n, ?_⟩
  rw [← sumFin_scale]
  rw [sumFin_congr _ (fun _ => pottsDiagScaled q a b n) q (fun i hi => by simpa using hentry n i i hi hi)]
  have hconst : ∀ (c : Int) (m : Nat), sumFin (fun _ => c) m = (m : Int) * c := by
    intro c m
    induction m with
    | zero => simp [sumFin]
    | succ m ih => simp only [sumFin, ih]; grind
  exact hconst (pottsDiagScaled q a b n) q
