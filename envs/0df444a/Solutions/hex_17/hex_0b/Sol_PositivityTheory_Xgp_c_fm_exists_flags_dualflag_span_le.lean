-- Prove2me | solution 1 for PositivityTheory.Xgp.c_fm_exists_flags_dualflag.span_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:47:57.052132+00:00
-- url     : https://prove2.me/submissions/b4ac9e70-7b25-4f0c-b3fb-641bf369fe9a

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_e3.hex_1e.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCFmExistsFlagsDualflag
import Theorems.hex_db.hex_c3.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_indep_colFrame
import Theorems.hex_13.hex_68.Thm_PositivityTheory_Xgp_c_fm_exists_flags_dualflag_dual_change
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
private theorem coeff_lemma_3 {f : Fin r → M} (hf : LinearIndependent G f) (B : Matrix (Fin r) (Fin r) G)
    (d : Fin r → G) (k : Fin r) (h : ∑ l, B l k • f l = ∑ l, d l • f l) : ∀ l, B l k = d l := by
  intro l
  have hs : ∑ l, (B l k - d l) • f l = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hf _ hs l)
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
theorem _root_.solution {c : Fin r → M} (hc : LinearIndependent G c) (w : Fin r → N) (R : Subring G)
    {F u : Matrix (Fin r) (Fin r) G} (hF : IsUnit F.det) (hu : IsUnit u.det)
    (h : Submodule.span R (Set.range (colFrame c u)) = Submodule.span R (Set.range (colFrame c F))) :
    Submodule.span R (Set.range (colFrame w Fᵀ⁻¹)) ≤ Submodule.span R (Set.range (colFrame w uᵀ⁻¹)) := by
  set B := F⁻¹ * u with hBdef
  have huFB : u = F * B := by
    rw [hBdef, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hF, Matrix.one_mul]
  have h' : colFrame c u = colFrame (colFrame c F) B := by
    rw [colFrame_colFrame_lemma, ← huFB]
  have hf : LinearIndependent G (colFrame c F) := indep_colFrame hc hF
  have hR : ∀ l k : Fin r, B l k ∈ R := by
    intro l k
    have hk : colFrame c u k ∈ Submodule.span R (Set.range (colFrame c F)) := by
      rw [← h]
      exact Submodule.subset_span ⟨k, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hk
    obtain ⟨d, hdx⟩ := hk
    have hcoef := coeff_lemma_3 hf B (fun l => (d l : G)) k ((congrFun h' k).symm.trans hdx.symm)
    rw [hcoef l]
    exact (d l).2
  rw [dual_change hc w hF hu h']
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  change ∑ a, Bᵀ a k • colFrame w uᵀ⁻¹ a ∈ _
  refine Submodule.sum_mem _ fun a _ => ?_
  exact Submodule.smul_mem (Submodule.span R (Set.range (colFrame w uᵀ⁻¹))) (⟨B k a, hR k a⟩ : R)
    (Submodule.subset_span ⟨a, rfl⟩)
end PositivityTheory.Xgp.c_fm_exists_flags_dualflag
