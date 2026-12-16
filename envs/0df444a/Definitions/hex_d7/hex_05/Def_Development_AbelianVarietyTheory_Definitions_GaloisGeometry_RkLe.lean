-- Prove2me | Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:41:28.872024+00:00
-- url     : https://prove2.me/theorems/d7055c1b-2930-5bf9-9dbb-c32df1fb4e6b
-- title:
--   Rk Le
-- statement:
--   Definitions and structural lemmas for Rk Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/RkLe.lean

import Mathlib
import Definitions.hex_f7.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Realises
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_13.hex_29.Thm_SumOrbCW_NN_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TwV.DelA
open Formalism.BasicNotions NumberField Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG
open Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)
theorem rkT {j : ℕ} (hN : RankTie X D j) : (X.Pj (j + 1)).m + 1 = D.R.N (j + 1) := (rankJ X (j + 1)).trans hN.2.symm
theorem rk_le {j : ℕ} (hN : RankTie X D j) : D.R.N j ≤ D.R.N (j + 1) := by
  rw [hN.1, hN.2]; exact NN_le X j
def zT {n : ℕ} (f : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) (τ : D.what₂.Tau) : Matrix (Fin n) (Fin n) ℂ :=
  if IsOddPos (pos.symm τ).2 then ((f τ)⁻¹).transpose.submatrix id Fin.rev else f τ
def dfr {j : ℕ} (hN : RankTie X D j) (d : D.what₂.Tau → Matrix (Fin (D.R.N j)) (Fin (D.R.N (j + 1))) ℂ)
    (f' : D.what₂.Tau → Matrix (Fin (D.R.N (j + 1))) (Fin (D.R.N (j + 1))) ℂ) (τ : D.what₂.Tau) : Matrix (Fin (D.R.N j)) (Fin (D.R.N j)) ℂ :=
  (d τ * f' τ).submatrix id (Fin.castLE (rk_le X D hN))
def evD {Kc : Type} [Field Kc] [Algebra X.G.Kf Kc] (ι : ℂ →+* Kc) {j : ℕ} (hN : RankTie X D j)
    (d : D.what₂.Tau → Matrix (Fin (D.R.N j)) (Fin (D.R.N (j + 1))) ℂ)
    (f' : D.what₂.Tau → Matrix (Fin (D.R.N (j + 1))) (Fin (D.R.N (j + 1))) ℂ) : DA X Kc j →+* Kc :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.eval fun y : Var (X.Pj (j + 1)) =>
      ι (zT X D pos f' (pos ⟨y.1, y.2.1⟩) (Fin.cast (rkT X D hN) y.2.2.1) (Fin.cast (rkT X D hN) y.2.2.2)))
    (fun z : X.ZA j => ι (d (pos ⟨z.1, z.2.1⟩) (Fin.cast hN.1.symm z.2.2.1) (Fin.cast hN.2.symm z.2.2.2)))
def valZ (i : ℕ) {n : ℕ} (h : (X.Pj i).m + 1 = n) (R : XR (X.Pj i) ℂ) (f : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  MvPolynomial.eval (fun y : Var (X.Pj i) => zT X D pos f (posJ X D pos i ⟨y.1, y.2.1⟩) (Fin.cast h y.2.2.1) (Fin.cast h y.2.2.2)) R
def eT (i : ℕ) (τ : D.what₂.Tau) : ℤ := eAt (X.Pj i) ((posJ X D pos i).symm τ).1 ((posJ X D pos i).symm τ).2
def cT1 (j : ℕ) (τ : D.what₂.Tau) : ℤ := cMu X j (pos.symm τ).1 (pos.symm τ).2
end GlobalTheory.TwV.DelA
end


