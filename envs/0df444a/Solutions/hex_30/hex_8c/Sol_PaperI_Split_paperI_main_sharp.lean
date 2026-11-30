-- Prove2me | solution 1 for PaperI.Split.paperI_main_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:02:03.600526+00:00
-- url     : https://prove2.me/submissions/774bfd07-b04d-43e8-a12e-e9d43e5f296e

module
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Theorems.hex_11.hex_e5.Thm_PaperI_assembly_sharp
public import Theorems.hex_c6.hex_89.Thm_PaperI_Split_q_add_b1_le_card
public import Theorems.hex_bc.hex_fb.Thm_PaperI_Split_one_le_p_of_one_le_b1
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
public import Theorems.hex_ba.hex_ba.Thm_PaperI_Split_Mcov_lower
public import Theorems.hex_e7.hex_a1.Thm_PaperI_Split_edgeCount_eq
public import Theorems.hex_da.hex_f6.Thm_PaperI_Split_n_eq
public import Theorems.hex_4f.hex_78.Thm_PaperI_Split_nu3star_ge_Vcom
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution : G.Phi ≤ (G.n : ℝ) ^ 2 / 6 + (G.n : ℝ) / 2 := by
  have h1 := G.nu3star_ge_Vcom
  have h2 := G.Mcov_lower
  have h3 := G.edgeCount_eq
  have hRq : ((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ)
      = (2 * (G.p : ℝ) ^ 2 - 2 * (G.p : ℝ) * (G.q : ℝ) - (G.q : ℝ) ^ 2) / 12 := by
    simp only [Rq]; push_cast; ring
  have hchoose : (Nat.choose G.p 2 : ℝ) = (G.p : ℝ) * ((G.p : ℝ) - 1) / 2 := by
    rw [Nat.cast_choose_two]
  have hPhi : G.Phi ≤ (Nat.choose G.p 2 : ℝ) + (G.b1 : ℝ)
      - 2 * (((Rq (G.p : ℚ) (G.q : ℚ) : ℚ) : ℝ) - (G.p : ℝ) / 2) := by
    have hd : G.Phi = (G.edgeCount : ℝ) - 2 * G.nu3star := rfl
    linarith [h1, h2, h3, hd]
  rw [hchoose, hRq] at hPhi
  -- (8.3): hPhi now says  Φ ≤ (p+q)²/6 + p/2 + b₁  (up to `ring`)
  have hqb1 := G.q_add_b1_le_card
  have hkey := assembly_sharp G.p G.q G.b1 (Fintype.card G.ι - G.q - G.b1)
    G.one_le_p_of_one_le_b1
  have hsum : G.p + G.q + G.b1 + (Fintype.card G.ι - G.q - G.b1) = G.n := by
    rw [G.n_eq]; omega
  have hcast : (G.p : ℝ) + (G.q : ℝ) + (G.b1 : ℝ)
      + ((Fintype.card G.ι - G.q - G.b1 : ℕ) : ℝ) = (G.n : ℝ) := by exact_mod_cast hsum
  rw [hcast] at hkey
  nlinarith [hPhi, hkey]
end PaperI.Split
