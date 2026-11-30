-- Prove2me | solution 1 for GlobalTheory.DegCnt.NF.geometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:25:54.192431+00:00
-- url     : https://prove2.me/submissions/64012a9a-7058-4323-883f-ccaad5269a4a

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_aa.hex_6b.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExistsHasLeadingCoeffOfMemSpanBelow
import Definitions.hex_af.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameBlockAppend
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Theorems.hex_ea.hex_45.Thm_GlobalTheory_DegCnt_NFGeom_Dl_ne
import Theorems.hex_f4.hex_7e.Thm_GlobalTheory_DegCnt_NFGeom_full
import Theorems.hex_67.hex_01.Thm_P2M_GlobalTheory_DegCnt_NFGeom_mem_perp__b010c7cdb5ee
import Theorems.hex_50.hex_11.Thm_GlobalTheory_DegCnt_NFGeom_mem_perp_sup
import Theorems.hex_6a.hex_2e.Thm_GlobalTheory_DegCnt_NFGeom_Pi_eq
import Theorems.hex_e5.hex_94.Thm_GlobalTheory_DegCnt_NFGeom_isLift
import Theorems.hex_ca.hex_cd.Thm_GlobalTheory_DegCnt_NFGeom_uPerp_eq
import Theorems.hex_2d.hex_12.Thm_GlobalTheory_DegCnt_NFGeom_Wn_eq
import Theorems.hex_92.hex_dc.Thm_GlobalTheory_DegCnt_NFGeom_Wt_pos
import Theorems.hex_50.hex_c4.Thm_GlobalTheory_DegCnt_NFGeom_isCompl
import Theorems.hex_45.hex_9b.Thm_GlobalTheory_DegCnt_NFGeom_finrank_Wt
import Theorems.hex_96.hex_0b.Thm_Formalism_HermitianLatticeCounting_P_jointSpan_comm
import Theorems.hex_ca.hex_eb.Thm_Formalism_HermitianLatticeCounting_P_pairing_jointSpan_isotropicMeet


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open Formalism.HermitianLatticeCounting.P
noncomputable section
open GlobalTheory GlobalTheory.DegCnt
open NumberField
open scoped Pointwise ENNReal Classical
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V} {r : ℕ} (N : _root_.GlobalTheory.DegCnt.NF H r)
namespace GlobalTheory.DegCnt
namespace _root_.GlobalTheory.DegCnt.NF
theorem _root_.solution : ∀ (K V : Type) [Field K]
    [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : _root_.Formalism.HermitianLatticeCounting.S6.HermSpace K V), _root_.Formalism.HermitianLatticesTheory.IsCMUnram K →
    ∀ (r : ℕ) (N : _root_.GlobalTheory.DegCnt.NF H r),
      _root_.Formalism.HermitianLatticeCounting.S6.NFFull N.F N.F' N.j
          N.j_le N.c ∧
        _root_.Formalism.HermitianLatticeCounting.S6.IsLift N.F N.F' N.Wt ∧
        IsCompl N.Wt N.Pi ∧
        Module.finrank K N.Wt + 2 * r + 1 = Module.finrank K V ∧
        N.Wn =
          N.Wt ⊔ Submodule.span K {N.F.z} ∧
        _root_.GlobalTheory.HermLat.uPerp N.F N.F' =
          N.Wn ⊔ _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' ∧
        _root_.GlobalTheory.HermLat.wSp N.F N.F' =
          N.Wt ⊔ _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' ∧
        _root_.GlobalTheory.HermLat.wSp N.F' N.F =
          _root_.GlobalTheory.HermLat.wSp N.F N.F' ∧
        _root_.GlobalTheory.Mass.PD
          (_root_.GlobalTheory.Mass.hRes H.B.flip N.Wt) ∧
        1 ≤ N.T ∧
        N.nD N.j ≠ 0 ∧
        N.Pi =
          _root_.Formalism.HermitianLatticeCounting.S6.V0 N.F N.F' ⊔ N.Ist := by
  intro K V _ _ _ _ _ _ _ _ H _ r N
  have hfull := _root_.GlobalTheory.DegCnt.NFGeom.full N
  have hWt : _root_.GlobalTheory.HermLat.wSp N.F N.F' =
      N.Wt ⊔ _root_.Formalism.HermitianLatticeCounting.S6.II N.F N.F' := by
    apply le_antisymm
    · intro w hw
      unfold _root_.GlobalTheory.HermLat.wSp at hw
      rw [_root_.GlobalTheory.DegCnt.NFGeom.mem_perp'] at hw
      have hL := _root_.GlobalTheory.DegCnt.NFGeom.isLift N
      unfold _root_.Formalism.HermitianLatticeCounting.S6.IsLift at hL
      exact hL.2.2 w hw
    · refine sup_le (fun w hw => ?_) (fun x hx => ?_)
      · unfold _root_.GlobalTheory.DegCnt.NF.Wt at hw
        rw [_root_.GlobalTheory.DegCnt.NFGeom.mem_perp_sup] at hw
        unfold _root_.GlobalTheory.HermLat.wSp
        exact hw.1
      · unfold _root_.GlobalTheory.HermLat.wSp
        rw [_root_.GlobalTheory.DegCnt.NFGeom.mem_perp']
        exact _root_.Formalism.HermitianLatticeCounting.P.pairing_jointSpan_isotropicMeet _ _ hx
  refine ⟨hfull, _root_.GlobalTheory.DegCnt.NFGeom.isLift N,
    _root_.GlobalTheory.DegCnt.NFGeom.isCompl N, _root_.GlobalTheory.DegCnt.NFGeom.finrank_Wt N,
    _root_.GlobalTheory.DegCnt.NFGeom.Wn_eq N,
    _root_.GlobalTheory.DegCnt.NFGeom.uPerp_eq N, hWt, ?_, ?_, ?_, ?_,
    _root_.GlobalTheory.DegCnt.NFGeom.Pi_eq N⟩
  · unfold _root_.GlobalTheory.HermLat.wSp
    rw [_root_.Formalism.HermitianLatticeCounting.P.jointSpan_comm]
  · unfold _root_.GlobalTheory.Mass.PD
    intro τ x hx
    have hx' : (x : V) ≠ 0 := fun h => hx (Subtype.ext h)
    exact _root_.GlobalTheory.DegCnt.NFGeom.Wt_pos N τ x.2 hx'
  · by_contra h
    push_neg at h
    have hT0 : N.T = 0 := by omega
    apply N.F.hT
    rw [N.hT, hT0, Nat.cast_zero]
  · unfold _root_.GlobalTheory.DegCnt.NF.nD
    rw [dif_pos (N.j_le.trans (Nat.le_succ r))]
    have hI : (Ideal.absNorm N.𝔡 : ℝ) ≠ 0 := by
      exact_mod_cast mt Ideal.absNorm_eq_zero_iff.1 N.𝔡_ne
    refine mul_ne_zero ?_ ?_
    · rw [abs_ne_zero]
      exact_mod_cast Algebra.norm_ne_zero_iff.2 (_root_.GlobalTheory.DegCnt.NFGeom.Dl_ne N)
    · first
        | exact zpow_ne_zero _ hI
        | exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hI)) _).ne'
end _root_.GlobalTheory.DegCnt.NF
end GlobalTheory.DegCnt
