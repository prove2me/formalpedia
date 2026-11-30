-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DegProd.isLatOf_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:44.737239+00:00
-- url     : https://prove2.me/submissions/7b0ec224-d62b-4574-aae6-e6786d4120ff

import Mathlib
import Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
import Definitions.hex_4e.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SplitHermitianGeneratorsExistStatement
import Definitions.hex_a6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyHodgeLatticeDataStatement
import Definitions.hex_b9.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntersectionHiddenSecondStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_df.hex_06.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BundleDegreeEqSumValuations
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
import Definitions.hex_a0.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationBoundedFrame
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_65.hex_7d.Thm_PositivityTheory_HtPt_Cb_scl_apply
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] PositivityTheory.HtPt.Cb.scl_apply
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.DegZ
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DegProd
open Module
variable {O : Type} [CommRing O] {J : Type} [Fintype J] (b : Basis J ℤ O)
  {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
  (ρ : O →+* Module.End K V) (χ : O →+* K)
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegProd
theorem _root_.solution {C : ACurve K} (i : C.I) {r : ℕ} {x : Fin r → V}
    (bq : Basis (Fin r) K (V ⧸ eigSpan ρ χ)) (L : AddSubgroup V) (hχ : ∀ a, C.v i (χ a) ≤ 1)
    (hbq : ∀ (c : Fin r × J → K) (j : Fin r),
      bq.repr ((eigSpan ρ χ).mkQ (∑ q, c q • ρ (b q.2) (x q.1))) j = ∑ k, c (j, k) * χ (b k))
    (hL : ∀ y, y ∈ L ↔ ∃ c : Fin r × J → K, (∀ q, C.v i (c q) ≤ 1) ∧ y = ∑ q, c q • ρ (b q.2) (x q.1)) :
    IsLatOf C i bq (L.map (eigSpan ρ χ).mkQ.toAddMonoidHom) := by
  classical
  delta GlobalTheory.CompanionTheory.Ar.Crv.IsLatOf
  intro w
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨c, hc, rfl⟩ := (hL y).1 hy
    intro j
    show C.v i (bq.repr ((eigSpan ρ χ).mkQ (∑ q, c q • ρ (b q.2) (x q.1))) j) ≤ 1
    rw [hbq c j]
    refine Valuation.map_sum_le _ fun k _ => ?_
    rw [map_mul]
    exact mul_le_one' (hc (j, k)) (hχ (b k))
  · intro hw
    have h1 : χ 1 = ∑ k, ((b.repr 1 k : ℤ) : K) * χ (b k) := by
      conv_lhs => rw [← b.sum_repr 1]
      simp [map_sum, zsmul_eq_mul]
    refine ⟨∑ q : Fin r × J, (((b.repr 1 q.2 : ℤ) : K) * bq.repr w q.1) • ρ (b q.2) (x q.1),
      (hL _).2 ⟨fun q : Fin r × J => ((b.repr 1 q.2 : ℤ) : K) * bq.repr w q.1, fun q => ?_, rfl⟩, ?_⟩
    · show C.v i (((b.repr 1 q.2 : ℤ) : K) * bq.repr w q.1) ≤ 1
      rw [map_mul]
      refine mul_le_one' ?_ (hw q.1)
      have h := hχ ((b.repr 1 q.2 : ℤ) : O)
      rwa [map_intCast] at h
    · show (eigSpan ρ χ).mkQ _ = w
      refine bq.repr.injective (Finsupp.ext fun j => ?_)
      rw [hbq (fun q : Fin r × J => ((b.repr 1 q.2 : ℤ) : K) * bq.repr w q.1) j]
      calc ∑ k, ((b.repr 1 k : ℤ) : K) * bq.repr w j * χ (b k)
          = bq.repr w j * ∑ k, ((b.repr 1 k : ℤ) : K) * χ (b k) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by ring
        _ = bq.repr w j := by rw [← h1, map_one, _root_.mul_one]
end GlobalTheory.CompanionTheory.Ar.Flat.DegProd
