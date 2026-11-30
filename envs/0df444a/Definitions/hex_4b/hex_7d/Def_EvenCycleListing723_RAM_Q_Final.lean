-- Prove2me | Definitions.hex_4b.hex_7d.Def_EvenCycleListing723_RAM_Q_Final
-- name    : EvenCycleListing723_RAM_Q_Final
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T08:54:59.632323+00:00
-- url     : https://prove2.me/theorems/4b7dfcfc-81fc-47a3-a9fc-27bc4e9ad1cb
-- title:
--   Limits and assembly of the light-language run
-- statement:
--   Choice of the value bound $B=K_k(n+2)^{2k+2}$, word and space limits, and the complete light-language correctness theorem.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_96.hex_51.Def_EvenCycleListing723_RAM_Q_Main
import Definitions.hex_9b.hex_c2.Def_EvenCycleListing723_RAM_P_InitA
import Definitions.hex_e4.hex_fb.Def_EvenCycleListing723_RAM_P_GraphOps
import Definitions.hex_a7.hex_37.Def_EvenCycleListing723_RAM_P_Layers
import Definitions.hex_92.hex_17.Def_EvenCycleListing723_RAM_P_Fam
import Definitions.hex_52.hex_fe.Def_EvenCycleListing723_RAM_P_Emit
import Definitions.hex_a8.hex_04.Def_EvenCycleListing723_RAM_P_Dfs
import Definitions.hex_1a.hex_58.Def_EvenCycleListing723_RAM_P_ClearBall
import Definitions.hex_3f.hex_6b.Def_EvenCycleListing723_RAM_Plumb4

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ECL
open Light EvenCycleListing723.Main M
open Classical

/-! ## The limits for a given input size -/

def KB (kk : ℕ) : ℕ := KC kk + sC kk ^ (2 ^ (sC kk - 1)) + 4 * kk + 2000

def Bn (kk n : ℕ) : ℕ := KB kk * (n + 2) ^ (2 * kk + 2)

def limF (kk n : ℕ) : Limits := ⟨4096 * (Bn kk n : ℤ) ^ 4, 4096 * Bn kk n ^ 3 + 1, sC kk + nDig kk + 12⟩

theorem clog_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le

theorem Bn_ge (kk n : ℕ) (hk : 2 ≤ kk) : KB kk * (n + 2) ^ (2 * kk + 2) = Bn kk n := rfl

theorem ctx_conds (kk n : ℕ) (hk : 2 ≤ kk) :
    LimOK (limF kk n) (Bn kk n) ∧ (KC kk : ℤ) ≤ Bn kk n ∧ (n : ℤ) * n + 100 ≤ Bn kk n ∧
    ((Nat.clog 2 n) ^ (sC kk - 1) * sC kk ^ (2 ^ (sC kk - 1)) : ℤ) * (n + 1) + 1000 ≤ Bn kk n ∧
    (((n ^ (2 * kk) : ℕ) : ℤ) * (2 * kk) + 2 * kk + 2 ≤ Bn kk n) := by
  have hp : 1 ≤ (n + 2) ^ (2 * kk + 2) := Nat.one_le_pow _ _ (by omega)
  have hKB : KC kk + sC kk ^ (2 ^ (sC kk - 1)) + 4 * kk + 2000 ≤ Bn kk n := by
    unfold Bn KB; exact Nat.le_mul_of_pos_right _ hp
  have hB1 : 1 ≤ Bn kk n := by omega
  have hsC : sC kk ≤ 2 * kk + 2 := by unfold sC; omega
  have e1 : (n + 2) ^ 2 ≤ (n + 2) ^ (2 * kk + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (n + 2) ^ sC kk ≤ (n + 2) ^ (2 * kk + 2) := Nat.pow_le_pow_right (by omega) hsC
  have e3 : n ^ (2 * kk) ≤ (n + 2) ^ (2 * kk + 2) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
  have hcl : Nat.clog 2 n ^ (sC kk - 1) * (n + 1) ≤ (n + 2) ^ sC kk := by
    have h1 : Nat.clog 2 n ^ (sC kk - 1) ≤ (n + 2) ^ (sC kk - 1) :=
      Nat.pow_le_pow_left (by have := clog_le_self n; omega) _
    have h2 : (n + 2) ^ (sC kk - 1) * (n + 2) = (n + 2) ^ sC kk := by
      rw [← pow_succ]; congr 1; unfold sC; omega
    calc _ ≤ (n + 2) ^ (sC kk - 1) * (n + 2) := Nat.mul_le_mul h1 (by omega)
      _ = _ := h2
  have hBdef : Bn kk n = KB kk * (n + 2) ^ (2 * kk + 2) := rfl
  set P := (n + 2) ^ (2 * kk + 2)
  set S := sC kk ^ (2 ^ (sC kk - 1))
  have hKBP : ∀ x, x ≤ KB kk → x * P ≤ Bn kk n := fun x hx => by
    rw [hBdef]; exact Nat.mul_le_mul_right _ hx
  have hP1 : 1 ≤ P := hp
  refine ⟨⟨by exact_mod_cast hB1, ?_, by simp [limF]⟩, ?_, ?_, ?_, ?_⟩
  · simp only [limF]; push_cast; omega
  · have := hKB; exact_mod_cast (show KC kk ≤ Bn kk n by omega)
  · have : n * n + 100 ≤ Bn kk n := by
      have h1 : n * n ≤ (n + 2) ^ 2 := by nlinarith
      have h2 := hKBP 2000 (by unfold KB; omega)
      nlinarith
    exact_mod_cast this
  · have : Nat.clog 2 n ^ (sC kk - 1) * S * (n + 1) + 1000 ≤ Bn kk n := by
      calc Nat.clog 2 n ^ (sC kk - 1) * S * (n + 1) + 1000
          = S * (Nat.clog 2 n ^ (sC kk - 1) * (n + 1)) + 1000 := by ring
        _ ≤ S * P + 1000 * P := by gcongr; exact hcl.trans e2; omega
        _ = (S + 1000) * P := by ring
        _ ≤ _ := hKBP _ (by unfold KB; omega)
    exact_mod_cast this
  · have : n ^ (2 * kk) * (2 * kk) + 2 * kk + 2 ≤ Bn kk n := by
      calc n ^ (2 * kk) * (2 * kk) + 2 * kk + 2 = n ^ (2 * kk) * (2 * kk) + (2 * kk + 2) := by ring
        _ ≤ P * (2 * kk) + (2 * kk + 2) * P :=
            Nat.add_le_add (Nat.mul_le_mul_right _ e3) (Nat.le_mul_of_pos_right _ hP1)
        _ = (4 * kk + 2) * P := by ring
        _ ≤ _ := hKBP _ (by unfold KB; omega)
    exact_mod_cast this


/-- The context for input size `n`. -/
def ctxOf (kk : ℕ) (hk : 2 ≤ kk) (n : ℕ) : Ctx where
  kk := kk
  n := n
  lim := limF kk n
  B := Bn kk n
  hk := hk
  hl := (ctx_conds kk n hk).1
  hKC := (ctx_conds kk n hk).2.1
  hnB := (ctx_conds kk n hk).2.2.1
  hNF := (ctx_conds kk n hk).2.2.2.1

theorem main_full (kk : ℕ) (hk : 2 ≤ kk) (n : ℕ) (G : SimpleGraph (Fin n)) :
    Ends (limF kk n) (prog kk) 0 (.call 0 [.var 1, .var 2] 0) ⟨frame [0, 0, 0], memOf (graphInput G)⟩
      (mainCost (ctxOf kk hk n) G) (MainPost (ctxOf kk hk n) G) := by
  set c := ctxOf kk hk n
  have hone : ∀ (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n) ci O, S_oneCol c G F A u ci O :=
    fun F A u ci => oneCol_ok c G F A u ci (assign_ok c G F A u ci) (prune_ok c G F A u ci)
      (buildOut_ok c G F A u ci) (runDfs_ok c G F A u ci (dfs_ok c G F A u ci
        (fun O q => complete_ok c F ci O u q))) (clearCol_ok c)
  have hproc : ∀ (F : ℕ → ℕ → ℕ) A u O, S_process c G F A u O :=
    fun F A u => process_ok c G F A u (bfs_ok c G A u) (fun ci O => hone F A u ci O) (clearBall_ok c)
  have hrounds : S_rounds c G (famF c.kk (Lof c.n)) :=
    rounds_ok c G _ (findRoot_ok c G) (hproc _) (delete_ok c G) (T_round_ok G c.kk)
  exact main_ok c G (initL_ok c) (initBits_ok c) (initFam_ok c) (initAdj_ok c G) hrounds
    (ctx_conds kk n hk).2.2.2.2 (by simp [c, ctxOf, limF])

end ECL


