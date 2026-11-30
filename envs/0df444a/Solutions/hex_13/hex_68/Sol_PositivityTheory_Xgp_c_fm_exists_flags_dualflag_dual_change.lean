-- Prove2me | solution 1 for PositivityTheory.Xgp.c_fm_exists_flags_dualflag.dual_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:42:11.027584+00:00
-- url     : https://prove2.me/submissions/c3ccf444-16f4-457f-aa35-11d2729b9ff0

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_e3.hex_1e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsDualflag
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
namespace PositivityTheory.Xgp.c_fm_exists_flags_dualflag
section Pure
variable {G M N : Type} [Field G] [AddCommGroup M] [Module G M] [AddCommGroup N] [Module G N] {r : ℕ}
private theorem colFrame_colFrame_lemma {V : Type} [AddCommGroup V] [Module G V] (e : Fin r → V)
    (A B : Matrix (Fin r) (Fin r) G) : colFrame (colFrame e A) B = colFrame e (A * B) := by
  funext b
  simp only [colFrame, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => ?_
  ring_nf
private theorem colFrame_inj_lemma_2 {c : Fin r → M} (hc : LinearIndependent G c)
    {A A' : Matrix (Fin r) (Fin r) G} (h : colFrame c A = colFrame c A') : A = A' := by
  ext a b
  have hb := congrFun h b
  have hs : ∑ k, (A k b - A' k b) • c k = 0 := by
    simp only [colFrame] at hb
    simp only [sub_smul, Finset.sum_sub_distrib, hb, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hc _ hs a)
end Pure
end PositivityTheory.Xgp.c_fm_exists_flags_dualflag
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_fm_exists_flags_dualflag
variable {G M N : Type} [Field G] [AddCommGroup M] [Module G M] [AddCommGroup N] [Module G N] {r : ℕ}
namespace PositivityTheory.Xgp.c_fm_exists_flags_dualflag
theorem _root_.solution {c : Fin r → M} (hc : LinearIndependent G c) (w : Fin r → N)
    {F u B : Matrix (Fin r) (Fin r) G} (hF : IsUnit F.det) (hu : IsUnit u.det)
    (h : colFrame c u = colFrame (colFrame c F) B) :
    colFrame w Fᵀ⁻¹ = colFrame (colFrame w uᵀ⁻¹) Bᵀ := by
  rw [colFrame_colFrame_lemma] at h ⊢
  have huFB : u = F * B := colFrame_inj_lemma_2 hc (h.trans (colFrame_colFrame_lemma c F B).symm |>.trans (by rw [colFrame_colFrame_lemma]))
  have hB : IsUnit B.det := by
    rw [huFB, Matrix.det_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  congr 1
  rw [huFB, Matrix.transpose_mul, Matrix.mul_inv_rev, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (by rwa [Matrix.det_transpose]), Matrix.mul_one]
end PositivityTheory.Xgp.c_fm_exists_flags_dualflag
