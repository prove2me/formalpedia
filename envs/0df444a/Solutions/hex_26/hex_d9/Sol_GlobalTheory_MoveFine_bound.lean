-- Prove2me | solution 1 for GlobalTheory.MoveFine.bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T09:35:17.369877+00:00
-- url     : https://prove2.me/submissions/cf8f9463-c6ff-43fa-b0cb-76e47b026acf

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_c5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Cint
import Definitions.hex_cf.hex_db.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NoLeak
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFactsStatement
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBoundStatement
import Definitions.hex_40.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerLatticeLocallyConstantDataStatement
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFineSubgroupMovesAtLattice
import Theorems.hex_58.hex_79.Thm_GlobalTheory_MoveFine_disj
import Theorems.hex_5d.hex_04.Thm_GlobalTheory_MoveFine_spanTo_mono
import Theorems.hex_34.hex_af.Thm_GlobalTheory_MoveFine_split_Mof
import Theorems.hex_67.hex_1d.Thm_GlobalTheory_MoveFine_thO
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_MoveFine_th_ne
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_b0.hex_2d.Thm_GlobalTheory_FrameLevel_main
import Theorems.hex_6e.hex_f3.Thm_GlobalTheory_HL_FrameOnto_spanTo_mono
import Theorems.hex_a0.hex_e0.Thm_GlobalTheory_HL_TermBasic_spanTo_mono
import Theorems.hex_4c.hex_98.Thm_GlobalTheory_HL_TermBasic_sub_mem
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_45.hex_80.Thm_GlobalTheory_T_hermitian_double_coset_term_basic_facts
import Theorems.hex_29.hex_ed.Thm_GlobalTheory_T_term_exponents_nonneg_and_defect_group_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IdxInt MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.MoveFine
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
variable [IsNonarchimedeanLocalField F] [CharZero F]
namespace GlobalTheory.MoveFine
theorem _root_.solution (d : S.Datum) (Λ : Submodule L.O S.V) (hT : S.IsTerm d Λ) (J : ℕ) (hJ : J ≤ r + 1)
    (x x' : S.V) (hx : x ∈ S.spanTo S.f J) (hx' : x' ∈ S.spanTo S.f' J) (hb : S.InTh Λ (x + x')) :
    algebraMap F E ((S.ϖ : F) ^ S.a) • x ∈ Λ ∧ algebraMap F E ((S.ϖ : F) ^ S.a) • x' ∈ Λ := by
  obtain ⟨-, -, -, hf, hf', -⟩ := GlobalTheory.T.hermitian_double_coset_term_basic_facts L r k S d Λ hT
  obtain ⟨y, hy, e⟩ := hb
  replace hx := spanTo_mono S _ hJ hx
  replace hx' := spanTo_mono S _ hJ hx'
  have hyM : y ∈ S.sat Λ := by
    refine ⟨hy, ?_⟩
    have : y = algebraMap F E S.th⁻¹ • (x + x') := by
      rw [e, ← mul_smul, ← map_mul, inv_mul_cancel₀ (th_ne S), map_one, one_smul]
    rw [this]
    exact S.ME.smul_mem _ (Submodule.add_mem_sup hx hx')
  have hm := (GlobalTheory.T.term_exponents_nonneg_and_defect_group_bound L r k S d Λ hT).2.2.2.2.2.2.2.2.1 y hyM
  obtain ⟨z, z', h1, h2, h3, h4, e'⟩ := split_Mof S Λ _ _ _ _
    (fun i => (hf (r + 1) le_rfl _).2 (Submodule.subset_span ⟨i, i.2, rfl⟩))
    (fun i => (hf' (r + 1) le_rfl _).2 (Submodule.subset_span ⟨i, i.2, rfl⟩)) (th_ne S) (thO S) _ hm
  rw [smul_comm, ← e, smul_add] at e'
  obtain ⟨k1, k2⟩ := disj S (GlobalTheory.FrameBasic.main L r k S).1 (_ • x - z) (_ • x' - z')
    (Submodule.sub_mem _ (Submodule.smul_mem _ (algebraMap F E ((S.ϖ : F) ^ S.a)) hx) h2)
    (Submodule.sub_mem _ (Submodule.smul_mem _ (algebraMap F E ((S.ϖ : F) ^ S.a)) hx') h4)
    (by rw [sub_add_sub_comm, e', sub_self])
  rw [sub_eq_zero.1 k1, sub_eq_zero.1 k2]
  exact ⟨h1, h3⟩
end GlobalTheory.MoveFine
