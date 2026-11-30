-- Prove2me | solution 1 for GlobalTheory.MomDisc.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:08.617308+00:00
-- url     : https://prove2.me/submissions/eb6e97bd-a16e-4e1c-ad67-983181615116

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
import Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
import Theorems.hex_ed.hex_46.Thm_GlobalTheory_MomDisc_dist_eq
import Theorems.hex_60.hex_b0.Thm_GlobalTheory_T_weierstrassP_superlattice_half_period_prod
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MomDisc
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomDisc
theorem _root_.solution (M : Mdl q) (L' : PeriodPair) (N : ℕ) (hOk : M.Ok) (hc : Nat.Coprime (2 * N) q)
    (hLL : M.L.lattice ≤ L'.lattice) (hN : ∀ x ∈ L'.lattice, (N : ℂ) * x ∈ M.L.lattice)
    (T : Finset ℂ) (T1 : ∀ t ∈ T, t ∈ L'.lattice ∧ t ∉ M.L.lattice)
    (T2 : ∀ t ∈ T, ∀ t' ∈ T, t - t' ∈ M.L.lattice → t = t')
    (T3 : ∀ x ∈ L'.lattice, x ∈ M.L.lattice ∨ ∃ t ∈ T, x - t ∈ M.L.lattice)
    {w w' : ℂ} (hw2 : 2 * w ∈ M.L.lattice) (hw'2 : 2 * w' ∈ M.L.lattice) (hw : w ∉ L'.lattice)
    (hw' : w' ∉ L'.lattice) (hd : w - w' ∉ L'.lattice) :
    ‖M.ι (L'.weierstrassP w' - L'.weierstrassP w)‖ = ‖M.ι (M.c ^ 2)‖ ∧
      ‖M.ι (M.L.weierstrassP w' - M.L.weierstrassP w)‖ = ‖M.ι (M.c ^ 2)‖ := by
  have hc0 : M.c ≠ 0 := by
    have h := hOk
    unfold GlobalTheory.MomOne.Mdl.Ok at h
    exact h.1
  have hγ : ‖M.ι (M.c ^ 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr ((map_ne_zero M.ι).mpr (pow_ne_zero 2 hc0))
  have hp : ((2 * N : ℕ) : ℂ) * w' ∈ M.L.lattice := by
    have h := hN _ (hLL hw'2)
    convert h using 1; push_cast; ring
  have hpw : ((2 * N : ℕ) : ℂ) * w ∈ M.L.lattice := by
    have h := hN _ (hLL hw2)
    convert h using 1; push_cast; ring
  have hw'L : w' ∉ M.L.lattice := fun h => hw' (hLL h)
  have hwL : w ∉ M.L.lattice := fun h => hw (hLL h)
  have hA : ∀ t ∈ T, ‖M.ι (M.L.weierstrassP w' - M.L.weierstrassP t)‖ = ‖M.ι (M.c ^ 2)‖ := by
    intro t ht
    have ht1 := (T1 t ht).1
    have hpt : ((2 * N : ℕ) : ℂ) * t ∈ M.L.lattice := by
      have h := add_mem (hN t ht1) (hN t ht1)
      convert h using 1; push_cast; ring
    refine dist_eq M hOk hc hp hpt hw'L (T1 t ht).2 ?_ ?_
    · intro h
      apply hw'
      have h' := sub_mem (hLL h) ht1
      convert h' using 1; ring
    · intro h
      apply hw'
      have h' := add_mem (hLL h) ht1
      convert h' using 1; ring
  have hB : ∀ t ∈ T, ‖M.ι (M.L.weierstrassP w' - M.L.weierstrassP (w + t))‖ =
      ‖M.ι (M.c ^ 2)‖ := by
    intro t ht
    have ht1 := (T1 t ht).1
    have hpt : ((2 * N : ℕ) : ℂ) * (w + t) ∈ M.L.lattice := by
      have h := add_mem (hN _ (hLL hw2)) (add_mem (hN t ht1) (hN t ht1))
      convert h using 1; push_cast; ring
    refine dist_eq M hOk hc hp hpt hw'L ?_ ?_ ?_
    · intro h
      apply hw
      have h' := sub_mem (hLL h) ht1
      convert h' using 1; ring
    · intro h
      apply hd
      have h' := sub_mem (sub_mem (hLL h) ht1) (hLL hw'2)
      convert h' using 1; ring
    · intro h
      apply hd
      have h' := sub_mem (neg_mem (hLL h)) ht1
      convert h' using 1; ring
  have hC : ‖M.ι (M.L.weierstrassP w' - M.L.weierstrassP w)‖ = ‖M.ι (M.c ^ 2)‖ := by
    refine dist_eq M hOk hc hp hpw hw'L hwL ?_ ?_
    · intro h
      apply hd
      have h' := sub_mem (hLL h) (hLL hw'2)
      convert h' using 1; ring
    · intro h
      apply hd
      have h' := neg_mem (hLL h)
      convert h' using 1; ring
  have hprod := GlobalTheory.T.weierstrassP_superlattice_half_period_prod M.L L' T w hLL T1 T2 T3 hw2 hw w' hw'
  have hn := congrArg (fun z => ‖M.ι z‖) hprod
  simp only [map_mul, map_prod, norm_mul, norm_prod] at hn
  rw [Finset.prod_congr rfl hA, Finset.prod_congr rfl hB, hC, Finset.prod_const] at hn
  exact ⟨mul_right_cancel₀ (pow_ne_zero _ hγ) hn, hC⟩
end GlobalTheory.MomDisc
