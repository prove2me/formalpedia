-- Prove2me | solution 1 for KKPSpectral.BN.F_adjMatrix_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:54:03.661159+00:00
-- url     : https://prove2.me/submissions/d20acd6a-dd9e-4eeb-8a83-9d236e46b668

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_df.hex_3a.Thm_KKPSpectral_BN_lambda2_eq_lambdaSecond
public import Theorems.hex_a9.hex_55.Thm_KKPSpectral_BN_lambda1_eq_lambdaMax
public import Theorems.hex_a3.hex_4f.Thm_KKPSpectral_BN_lambda2_nonneg
public import Theorems.hex_df.hex_3b.Thm_KKPSpectral_BN_lambdaSecond_le_lambdaMax
public import Theorems.hex_33.hex_d2.Thm_KKPSpectral_BN_F_eq
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution [Nontrivial V] (hG : G ≠ ⊤) :
    F (G.isHermitian_adjMatrix ℝ) = lambda1 G ^ 2 + lambda2 G ^ 2 := by
  let hA := G.isHermitian_adjMatrix ℝ
  have h2 : 0 ≤ lambdaSecond hA := by
    simpa [lambda2_eq_lambdaSecond] using lambda2_nonneg G hG
  have h1 : lambdaSecond hA ≤ lambdaMax hA := lambdaSecond_le_lambdaMax hA
  rw [F_eq, lambda1_eq_lambdaMax, lambda2_eq_lambdaSecond, max_eq_left (h2.trans h1),
    max_eq_left h2]
end BN
