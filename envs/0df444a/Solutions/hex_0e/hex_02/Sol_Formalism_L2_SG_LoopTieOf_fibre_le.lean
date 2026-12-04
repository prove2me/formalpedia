-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.fibre_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:07:30.786149+00:00
-- url     : https://prove2.me/submissions/b26473b1-983b-45f6-b08e-9f5becfa92b5

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_a3.hex_c1.Thm_P2M_Formalism_L2_SG_LoopTieOf_wRow_nonneg__2b1bb7350093
import Theorems.hex_32.hex_98.Thm_Formalism_L2_SG_LoopTieOf_lam_eq_of_row
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
namespace Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Pins
variable {D : D7} {X : HidaSetting D}
variable (Y : Full X)
variable {Y} (hF : FinX Y) (hI : SIso D.s (sOf hF))
end Pins
section Cmp
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
private theorem norm_tO_vec_eq_wt_mul_ampL {u u' : D.what₂.Word} (s : TT Y u u') :
    ‖(Y.tO u u').vec s‖ = Formalism.L2.SG.TermOp.wt s * ampL s := by
  classical
  have key : ∀ i, (Y.tO u u').vec s i = if i = (⟨s.lam, s.mem⟩, ⟨s.lam', s.mem'⟩) then
      ((Formalism.L2.SG.TermOp.wt s : ℝ) : ℂ) • Formalism.L2.SG.PackageTie.hsEmb
        (Formalism.L2.SG.TermOp.ampN (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') s) else 0 := fun i => rfl
  have hwt : 0 ≤ Formalism.L2.SG.TermOp.wt s := Real.sqrt_nonneg _
  rw [PiLp.norm_eq_of_L2, Finset.sum_eq_single (⟨s.lam, s.mem⟩, ⟨s.lam', s.mem'⟩)]
  · rw [key, if_pos rfl, Real.sqrt_sq (norm_nonneg _), norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hwt]
    rfl
  · intro b _ hb
    rw [key, if_neg hb, norm_zero]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h
end Cmp
section Classes
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
end Classes
section Cut
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
end Cut
section Fam
variable {eps : ℝ} (Fm : FamP eps) (C1 : ℝ) (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i))
  (Yt : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word),
    LoopTie (Fm.D x i) (Fm.L x i) (At x hx i) u u' C1)
  (Cc : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), ConcAt (Fm.D x i) (At x hx i))
end Fam
section Parts
open MeasureTheory
variable {D : D7} {X : HidaSetting D} {Y : Full X}
end Parts
end Formalism.L2.SG.LoopTieOf
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution (T : TermTie D) (hJ : JtPin hF hI T) (hW : WRowPin hF hI T) (hC : FibreCount Y)
    {u u' : D.what₂.Word} (p : D.s.Pair u u') (S : Finset (TT Y u u' × TT Y u u'))
    (hS : ∀ x ∈ S, ∃ h : rowL x.1 = rowL x.2, hI.eP u u' p = pairOf x h) :
    ∑ x ∈ S, ‖(Y.tO u u').vec x.1‖ * ‖(Y.tO u u').vec x.2‖ ≤ Formalism.MainNotions.BridgeLemma.wP T p := by
  classical
  have hq1 : ((hI.eP u u' p).l1).toTerm = hI.eT u u' (D.s.pfst p) := by
    rw [hI.pfst]
    exact (hI.eP u u' p).2.choose.2
  have hw0 : 0 ≤ T.wRow p := by
    rw [hW u u' p _ hq1]
    exact wRow_nonneg' _ _
  have hwP : 0 ≤ Formalism.MainNotions.BridgeLemma.wP T p :=
    mul_nonneg hw0 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have ee : ∀ x ∈ S, x.1.toTerm = hI.eT u u' (D.s.pfst p) ∧ x.2.toTerm = hI.eT u u' (D.s.psnd p) ∧
      rowL x.1 = rowL x.2 := by
    intro x hx
    obtain ⟨h, hp⟩ := hS x hx
    refine ⟨?_, ?_, h⟩
    · rw [hI.pfst, hp]
      rfl
    · rw [hI.psnd, hp]
      rfl
  have key : ∀ x ∈ S, ‖(Y.tO u u').vec x.1‖ * ‖(Y.tO u u').vec x.2‖ =
      Formalism.MainNotions.BridgeLemma.wP T p * wRow D (X.Fu u') x.1.lam' := by
    intro x hx
    obtain ⟨e1, e2, h⟩ := ee x hx
    have a1 : Formalism.MainNotions.BridgeLemma.aT T (D.s.pfst p) = ampL x.1 := by
      unfold Formalism.MainNotions.BridgeLemma.aT
      rw [hJ u u' _ x.1 e1]
      exact Real.sqrt_sq (norm_nonneg _)
    have a2 : Formalism.MainNotions.BridgeLemma.aT T (D.s.psnd p) = ampL x.2 := by
      unfold Formalism.MainNotions.BridgeLemma.aT
      rw [hJ u u' _ x.2 e2]
      exact Real.sqrt_sq (norm_nonneg _)
    obtain ⟨hl, hl'⟩ := lam_eq_of_row h
    rw [norm_tO_vec_eq_wt_mul_ampL, norm_tO_vec_eq_wt_mul_ampL, Formalism.MainNotions.BridgeLemma.wP, a1, a2, hW u u' p x.1 e1]
    have hw2 : Formalism.L2.SG.TermOp.wt x.2 = Formalism.L2.SG.TermOp.wt x.1 := by
      unfold Formalism.L2.SG.TermOp.wt
      rw [hl, hl']
    have hs : Formalism.L2.SG.TermOp.wt x.1 * Formalism.L2.SG.TermOp.wt x.1 =
        wRow D (X.Fu u) x.1.lam * wRow D (X.Fu u') x.1.lam' :=
      Real.mul_self_sqrt (mul_nonneg (wRow_nonneg' (X.Fu u) x.1.lam) (wRow_nonneg' (X.Fu u') x.1.lam'))
    rw [hw2]
    linear_combination (ampL x.1 * ampL x.2) * hs
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
  calc Formalism.MainNotions.BridgeLemma.wP T p * ∑ x ∈ S, wRow D (X.Fu u') x.1.lam'
      ≤ Formalism.MainNotions.BridgeLemma.wP T p * 1 :=
        mul_le_mul_of_nonneg_left (hC u u' (hI.eT u u' (D.s.pfst p)) (hI.eT u u' (D.s.psnd p)) S ee) hwP
    _ = Formalism.MainNotions.BridgeLemma.wP T p := mul_one _
end Formalism.L2.SG.LoopTieOf
