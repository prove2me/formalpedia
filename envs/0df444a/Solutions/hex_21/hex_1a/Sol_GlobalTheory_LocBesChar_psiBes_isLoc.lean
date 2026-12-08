-- Prove2me | solution 1 for GlobalTheory.LocBesChar.psiBes_isLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:25:37.549926+00:00
-- url     : https://prove2.me/submissions/65447e6e-1954-407c-8c4d-671f75bad7d8

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e6.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsHermitianAuxiliaryVectorSystemBesselVectors
import Definitions.hex_ff.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselCharacterLocalElementEqSimpleEntrySum
import Theorems.hex_c9.hex_27.Thm_GlobalTheory_LocBesChar_psiE_supp
import Theorems.hex_45.hex_a6.Thm_GlobalTheory_LocBesChar_hA_supp
import Theorems.hex_c9.hex_85.Thm_GlobalTheory_LocBesChar_map_mt_inv
import Theorems.hex_99.hex_29.Thm_P2M_GlobalTheory_LocBesChar___simple_997ad1194998
import Theorems.hex_90.hex_0d.Thm_GlobalTheory_LocBesChar_scal_lo
import Theorems.hex_9a.hex_63.Thm_GlobalTheory_LocBesChar_scal_hi
import Theorems.hex_4c.hex_58.Thm_GlobalTheory_LocBesChar_col_eq
import Theorems.hex_7c.hex_54.Thm_Formalism_L2_DIV_KerChain_col_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8a.hex_09.Thm_GlobalTheory_LocFrame_cA_hA
import Theorems.hex_c3.hex_67.Thm_GlobalTheory_LocFrame_ent_inv
import Theorems.hex_47.hex_86.Thm_GlobalTheory_LocFrame_isHermitianAuxiliaryVectorSystem_besselVectors
import Theorems.hex_56.hex_4a.Thm_GlobalTheory_LocFrame_simpleSum_eq_sum_ent
import Theorems.hex_29.hex_ee.Thm_GlobalTheory_LocFrame_simpleSum_eq_sum_hA
import Theorems.hex_68.hex_a6.Thm_GlobalTheory_LocMod_Witness_xi_ne
import Theorems.hex_df.hex_7e.Thm_GlobalTheory_Per_cA_hA
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocBesChar
open GlobalTheory.LocFrame (hA hQ besselAuxiliaryVectors IsHermitianAuxiliaryVectorSystem ent colN)
open Finset (range)
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {n : Type} [Fintype n] [DecidableEq n] {c : ℕ}
namespace GlobalTheory.LocBesChar
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k) (ψ : AddChar (AF D.host.F) ℂ) (ψk : AddChar k Circle), p.IsChar ψ ψk → ∀ (σ : ℕ) (B : BesLev D σ) (s : k) (n : Type) [Fintype n] [DecidableEq n] (c : ℕ) (FA : Frame k B.A.rank n) (FV : Frame k B.V.rank (n ⊕ Fin c)), p.IsBesFrame B s FA FV → ∀ (g : GA D B.V) (q : GL (n ⊕ Fin c) k), q ∈ N k n c (σ + 1) → p.IsLoc FV g q → psiBes ψ B.d 1 (vecB B.o B.ζ) g = (ψk (GlobalTheory.RootEx.simpleSum q) : ℂ) := by
  intro D k _ _ _ _ p ψ ψk hψ σ B s n _ _ c FA FV hF g q hq hg
  obtain rfl := hF.1
  have H := GlobalTheory.LocFrame.isHermitianAuxiliaryVectorSystem_besselVectors B.d B.o B.line
  have hx := Witness.xi_ne p
  rw [psiBes, map_one, one_mul, GlobalTheory.LocFrame.simpleSum_eq_sum_hA, psiE_supp p hψ, GlobalTheory.LocFrame.simpleSum_eq_sum_ent]
  · congr 2
    rw [div_eq_iff hx, show 2 * σ + 1 - 1 = σ + σ by omega, Finset.sum_range_add, add_mul, map_sum, map_sum, map_sum,
      Finset.sum_mul, ← Finset.sum_range_reflect (fun i => ent q (σ + i)), Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have h1 := π_simple p H hF.2.1 (col_eq p hF) hg.2 (i := i) (by omega) (scal_lo p B s hi')
      rw [show σ + σ - i = 2 * σ + 1 - 1 - i by omega, h1, mul_comm]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have h1 := π_simple p H hF.2.1 (col_eq p hF) (map_mt_inv p FV hg.2) (i := σ + (σ - 1 - i)) (by omega)
        (scal_hi p B s (by omega) (by omega))
      rw [show 2 * σ + 1 - 1 - (σ + (σ - 1 - i)) = i + 1 by omega, show σ + (σ - 1 - i) + 1 = σ + σ - i by omega,
        GlobalTheory.LocFrame.ent_inv hq] at h1
      rw [GlobalTheory.LocFrame.cA_hA, h1]
      ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => hA_supp hg.1 ?_
    have hi' := Finset.mem_range.1 hi
    rw [H.pair i (by omega) _ (by omega), if_neg (by omega)]
end GlobalTheory.LocBesChar
