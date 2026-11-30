-- Prove2me | solution 1 for AgnosticTNS.Aux.APX.proposition_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:43:09.780565+00:00
-- url     : https://prove2.me/submissions/67d563d8-cf9e-4ead-a3d7-95303381a3c3

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_76.hex_66.Def_AgnosticTNS_Run_IsAccurate
import Definitions.hex_4e.hex_1b.Def_AgnosticTNS_Run_psiHat
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Theorems.hex_ca.hex_fb.Thm_AgnosticTNS_Aux_APX_proposition_4_7_general
open Matrix

namespace AgnosticTNS.APXcut

lemma cut_prefix_card (n k : ℕ) :
    (cut (SimpleGraph.pathGraph n) (Finset.univ.filter fun v : Fin n => v.val ≤ k)).card ≤ 1 := by
  classical
  rw [Finset.card_le_one]
  have key : ∀ e ∈ cut (SimpleGraph.pathGraph n) (Finset.univ.filter fun v : Fin n => v.val ≤ k),
      ∃ u v : Fin n, u.val = k ∧ v.val = k + 1 ∧ (e.1 : Sym2 (Fin n)) = s(u, v) := by
    intro e he
    unfold cut at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, hu, v, hv, he⟩ := he
    have hadj : (SimpleGraph.pathGraph n).Adj u v := by
      have := e.2; rw [he] at this; exact this
    rw [SimpleGraph.pathGraph_adj] at hadj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hu hv
    exact ⟨u, v, by omega, by omega, he⟩
  intro a ha b hb
  obtain ⟨u, v, hu, hv, hab⟩ := key a ha
  obtain ⟨u', v', hu', hv', hbb⟩ := key b hb
  apply Subtype.ext
  rw [hab, hbb]
  have e1 : u = u' := Fin.ext (by omega)
  have e2 : v = v' := Fin.ext (by omega)
  rw [e1, e2]

lemma rr_le (n : ℕ) (χ : ℕ) (hχ : 1 ≤ χ) (Ls : LearningSequence n) (κ : ℕ)
    (hS : ∀ i, Ls.S i = Finset.univ.filter fun v : Fin n => v.val ≤ i.val + κ) (i : Fin Ls.L) :
    rr (SimpleGraph.pathGraph n) χ Ls i ≤ χ := by
  unfold rr
  rw [hS i]
  have h := cut_prefix_card n (i.val + κ)
  interval_cases h' : (cut (SimpleGraph.pathGraph n)
      (Finset.univ.filter fun v : Fin n => v.val ≤ i.val + κ)).card
  · simpa using hχ
  · simp

end AgnosticTNS.APXcut

open AgnosticTNS in
theorem solution {n d : ℕ} (hd : 2 ≤ d) (χ : ℕ) (hχ : 1 ≤ χ)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d (SimpleGraph.pathGraph n) χ)
    (κ : ℕ) (hκ : κ = max 1 (Nat.clog d χ)) (Ls : LearningSequence n)
    (hL : Ls.L = max (n - κ) 1)
    (hS : ∀ i, Ls.S i = Finset.univ.filter fun v : Fin n => v.val ≤ i.val + κ)
    (hF : ∀ i, Ls.F i = Finset.univ.filter fun v : Fin n =>
      if i.val = 0 then v.val ≤ κ else v.val = i.val + κ)
    (hI : ∀ i j, j ∈ Ls.I i ↔ j.val + 1 = i.val)
    (run : Run d n Ls) (hrun : run.IsValid (fun _ => κ) (fun _ => χ))
    (hR : ∀ i, κ < (Mset Ls run.R i).card →
      run.R i = (Mset Ls run.R i).filter fun v => i.val < v.val)
    (η : ℝ) (hη0 : 0 ≤ η) (hη : η ≤ 1 / (8 * n))
    (hacc : run.IsAccurate (fun _ => κ) (vecMulVec ψ (star ψ)) (fun _ => η) η) :
    WildeQIT.traceNorm (vecMulVec ψ (star ψ) -
        vecMulVec (run.psiHat (fun _ => κ)) (star (run.psiHat (fun _ => κ)))) ≤
      2 * Real.sqrt (2 * n * η) + 4 * Real.sqrt η := by
  have hΛ : ∀ i, rr (SimpleGraph.pathGraph n) χ Ls i ≤ (fun _ => χ) i :=
    fun i => AgnosticTNS.APXcut.rr_le n χ hχ Ls κ hS i
  have hn : 1 ≤ n := by
    obtain ⟨v, -⟩ := Ls.S_nonempty Ls.root
    exact Nat.one_le_iff_ne_zero.2 fun h => (h ▸ v).elim0
  have hLn : Ls.L ≤ n := by rw [hL]; omega
  have hLpos : 0 < Ls.L := Ls.L_pos
  have hLnR : (Ls.L : ℝ) ≤ n := by exact_mod_cast hLn
  have hLR : (0 : ℝ) < Ls.L := by exact_mod_cast hLpos
  have hη' : η ≤ 1 / (8 * Ls.L) := hη.trans
    (one_div_le_one_div_of_le (by positivity) (by linarith))
  have key := AgnosticTNS.Aux.APX.proposition_4_7_general hd _ χ Ls η hη0 hη' ψ hψ run _ _
    hΛ hrun hacc
  have hs : Real.sqrt (2 * Ls.L * η) ≤ Real.sqrt (2 * n * η) :=
    Real.sqrt_le_sqrt (by nlinarith)
  linarith
