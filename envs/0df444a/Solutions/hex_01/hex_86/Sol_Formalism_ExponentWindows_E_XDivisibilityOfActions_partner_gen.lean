-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.partner_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:34.61397+00:00
-- url     : https://prove2.me/submissions/ae13b7dd-8ad3-427b-a59a-8cba79faf7de

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_c7.hex_70.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_frame_core
import Theorems.hex_cd.hex_2d.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_inv_core
import Theorems.hex_19.hex_97.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_cst_single
import Theorems.hex_ac.hex_f7.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_sum_single
import Theorems.hex_2b.hex_aa.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_flSat_pow
import Theorems.hex_6a.hex_ba.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_exists_div
import Theorems.hex_5d.hex_35.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_sat_pull_eq
import Theorems.hex_e1.hex_97.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_phiIt_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
namespace Formalism.ExponentWindows.E
namespace XDivisibilityOfActions
theorem _root_.solution {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type}
    [AddCommGroup V] [Module (PowerSeries O) V] {L : Lat B n V} {c : ZMod n} {ell : ℕ}
    {Λ : PowerSeries O} {r : ℕ} (S : LevelData L c ell Λ r) {j M g sig : ℕ} {e : Fin r → V}
    (hj : j ≤ ell) (hG : B.Good j M g) (hT : B.Trunc j M g sig)
    (he : Submodule.span (PowerSeries O) (Set.range e) = L.N (c - (ell : ZMod n)))
    (h9 : L.GamN (c - (ell : ZMod n))) (hH : L.H (c - (ell : ZMod n)) M)
    (hI : L.Hinv (c - (ell : ZMod n)) M e) (hP : Function.Bijective fun v : V => Λ • v)
    (hA : S.LocalizesConst M e) (hF : S.FlP (B.ff' ell j M g)) (hS : S.FlSat) : S.Partner sig := by
  set c' := c - (ell : ZMod n) with hc'
  set f' := B.ff' ell j M g with hf'
  obtain ⟨θ, hθ, hθ'⟩ := exists_div (L := L) (c := c) (ell := ell) hP
  have heN : ∀ k, e k ∈ L.N c' := fun k => by
    rw [← he]; exact Submodule.subset_span ⟨k, rfl⟩

  have hcon : ∀ (x : V) (K : ℕ) (k : Fin r) (hx : x ∈ L.N c'),
      L.γ c' x - x ∈ sm (X ^ M) (L.N c') → x - B.lc ^ K • e k ∈ sm X (L.N c') → ∀ s < ell,
      S.loc s (θ ⟨L.phiIt c' ell x, phiIt_mem_pull L ell hx⟩) - B.lc ^ K • S.locL s (bv O k) ∈
        S.Fl s := by
    intro x K k hx h1 h2 s hs
    have := hA x (fun m => if k = m then (B.ℓ : O) ^ K else 0)
      (θ ⟨L.phiIt c' ell x, phiIt_mem_pull L ell hx⟩) hx h1 (by rw [sum_single]; exact h2)
      (hθ _) s hs
    rwa [cst_single, map_smul] at this
  constructor
  ·
    have key : ∀ m : Fin r, ∃ z : Fin r → PowerSeries O, ∀ s < ell,
        S.locL s z - B.lc ^ sig • S.loc s (θ ⟨L.phiIt c' ell (e m), phiIt_mem_pull L ell (heN m)⟩) ∈
          S.Fl s := by
      intro m
      obtain ⟨K, K₀, Z, D, R, hD, hR, hid⟩ := inv_core L hj hG hT hI m
      refine ⟨Z, fun s hs => ?_⟩
      have hid' : B.lc ^ sig • B.lc ^ (K + K₀) •
          (⟨L.phiIt c' ell (e m), phiIt_mem_pull L ell (heN m)⟩ : ↥(L.pull c' ell)) =
          B.lc ^ K • ∑ k, Z k • (⟨L.phiIt c' ell (D k), phiIt_mem_pull L ell (hD k).1⟩ :
            ↥(L.pull c' ell)) + f' • (⟨R, hR⟩ : ↥(L.pull c' ell)) := by
        apply Subtype.ext
        simpa using hid
      have h1 := congrArg (fun p => S.loc s (θ p)) hid'
      simp only [map_add, map_smul, map_sum] at h1
      apply flSat_pow S hS hs (K + K₀)
      have hZ : S.locL s Z = ∑ k, Z k • S.locL s (bv O k) :=
        LinearMap.pi_apply_eq_sum_univ (S.locL s) Z
      have h2 : B.lc ^ (K + K₀) • (S.locL s Z - B.lc ^ sig • S.loc s
          (θ ⟨L.phiIt c' ell (e m), phiIt_mem_pull L ell (heN m)⟩)) =
          -(B.lc ^ K • ∑ k, Z k • (S.loc s (θ ⟨L.phiIt c' ell (D k), phiIt_mem_pull L ell (hD k).1⟩)
            - B.lc ^ K₀ • S.locL s (bv O k))) - f' • S.loc s (θ ⟨R, hR⟩) := by
        rw [smul_sub, smul_comm (B.lc ^ (K + K₀)) (B.lc ^ sig), h1, hZ]
        simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, pow_add]
        have : ∀ k, B.lc ^ K * B.lc ^ K₀ * Z k = B.lc ^ K * (Z k * B.lc ^ K₀) := fun k => by ring
        simp only [this]
        abel
      rw [h2]
      refine Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_))) (hF s hs _)
      exact hcon (D k) K₀ k (hD k).1 (hD k).2.2 (hD k).2.1 s hs
    choose z hz using key
    intro w
    have hw : Λ • (w : V) ∈ L.pull c' ell := w.2
    have hw2 := hw
    rw [sat_pull_eq L he] at hw2
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw2
    have hwe : w = θ (∑ m, cf m • (⟨L.phiIt c' ell (e m), phiIt_mem_pull L ell (heN m)⟩ :
        ↥(L.pull c' ell))) := by
      rw [← hθ' w hw]
      congr 1
      apply Subtype.ext
      simpa using hcf.symm
    refine ⟨∑ m, cf m • z m, fun s hs => ?_⟩
    rw [hwe]
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ _ (hz m s hs)
  ·
    have key : ∀ k : Fin r, ∃ Q : ↥(L.pull c' ell), ∀ s < ell,
        S.loc s (θ Q) - B.lc ^ sig • S.locL s (bv O k) ∈ S.Fl s := by
      intro k
      obtain ⟨K, x, Q, R, hx, h1, h2, hQ, hR, hid⟩ := frame_core L hj hT h9 hH (heN k)
      refine ⟨⟨Q, hQ⟩, fun s hs => ?_⟩
      have hid' : B.lc ^ sig • (⟨L.phiIt c' ell x, phiIt_mem_pull L ell hx⟩ : ↥(L.pull c' ell)) =
          B.lc ^ K • (⟨Q, hQ⟩ : ↥(L.pull c' ell)) + f' • (⟨R, hR⟩ : ↥(L.pull c' ell)) :=
        Subtype.ext hid
      have h3 := congrArg (fun p => S.loc s (θ p)) hid'
      simp only [map_add, map_smul] at h3
      apply flSat_pow S hS hs K
      have h4 : B.lc ^ K • (S.loc s (θ ⟨Q, hQ⟩) - B.lc ^ sig • S.locL s (bv O k)) =
          B.lc ^ sig • (S.loc s (θ ⟨L.phiIt c' ell x, phiIt_mem_pull L ell hx⟩) -
            B.lc ^ K • S.locL s (bv O k)) - f' • S.loc s (θ ⟨R, hR⟩) := by
        rw [smul_sub, smul_sub, h3, smul_comm (B.lc ^ K) (B.lc ^ sig)]
        abel
      rw [h4]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hcon x K k hx h1 h2 s hs)) (hF s hs _)
    choose Q hQ using key
    intro y
    refine ⟨θ (∑ k, y k • Q k), fun s hs => ?_⟩
    have hy : S.locL s y = ∑ k, y k • S.locL s (bv O k) :=
      LinearMap.pi_apply_eq_sum_univ (S.locL s) y
    rw [hy]
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [smul_comm, ← smul_sub]
    exact Submodule.smul_mem _ _ (hQ k s hs)
end XDivisibilityOfActions
end Formalism.ExponentWindows.E
