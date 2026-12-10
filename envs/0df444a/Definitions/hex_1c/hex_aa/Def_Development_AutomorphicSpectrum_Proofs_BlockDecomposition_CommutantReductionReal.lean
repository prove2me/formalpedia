-- Prove2me | Definitions.hex_1c.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantReductionReal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantReductionReal
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T09:49:22.546456+00:00
-- url     : https://prove2.me/theorems/1caac4b4-93fe-52ef-b953-ed52508f8c5e
-- title:
--   Commutant Reduction Real
-- statement:
--   Definitions and structural lemmas for Commutant Reduction Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutantReductionReal.lean

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_40.hex_75.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_bd
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_d0.hex_2a.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_bd
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_5b.hex_2a.Thm_Formalism_L2_Fam_ThC_UTri_sup
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_f1.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_center_UD_le
import Theorems.hex_68.hex_60.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_central_letters
import Theorems.hex_73.hex_a9.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_evB_intertwine
import Theorems.hex_cb.hex_0d.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_glHom_comm
import Theorems.hex_66.hex_eb.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_glHom_single
import Theorems.hex_eb.hex_50.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_levRel_xl
import Theorems.hex_9e.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_mem_of_eb
import Theorems.hex_45.hex_ab.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_qdet_map
import Theorems.hex_04.hex_3d.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_xl_apply
import Theorems.hex_2a.hex_ab.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_xs_same
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.REAL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.PairMult.CenScal (UD Ds eb mi eu xl xl_apply xs_same levRel_xl leftMulLetter negRightMulLetterShift central_letters evB_intertwine
  mem_of_eb center_UD_le glHom glHom_comm glHom_single qdet_map)
namespace GlobalTheory.CompanionTheory.BlockCapelliWords
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open UniversalEnvelopingAlgebra
variable {n : ℕ}
theorem blkE_injective (lev : Fin n → ℕ) (j : ℕ) : Function.Injective (blkE lev j) :=
  ((blk lev j).orderEmbOfFin rfl).injective
theorem lev_blkE (lev : Fin n → ℕ) (j : ℕ) (i : Fin (blk lev j).card) : lev (blkE lev j i) = j := by
  have h : blkE lev j i ∈ blk lev j := (blk lev j).orderEmbOfFin_mem rfl i
  exact (Finset.mem_filter.1 h).2
theorem exists_blkE (lev : Fin n → ℕ) (a : Fin n) : ∃ i, blkE lev (lev a) i = a := by
  refine ⟨((blk lev (lev a)).orderIsoOfFin rfl).symm ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩, ?_⟩
  exact congrArg Subtype.val (((blk lev (lev a)).orderIsoOfFin rfl).apply_symm_apply
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)
abbrev numLev (lev : Fin n → ℕ) : ℕ := univ.sup lev + 1
abbrev bd (lev : Fin n → ℕ) : Fin (numLev lev) → ℕ := fun i => (blk lev i).card
def blkEquiv (lev : Fin n → ℕ) : (Σ i, Fin (bd lev i)) ≃ Fin n :=
  Equiv.ofBijective (fun p => blkE lev p.1 p.2) (by
    constructor
    · rintro ⟨i, p⟩ ⟨k, q⟩ h
      have h' : blkE lev i p = blkE lev k q := h
      have hik : i = k := Fin.ext ((lev_blkE lev i p).symm.trans ((congrArg lev h').trans (lev_blkE lev k q)))
      subst hik
      rw [blkE_injective lev i h']
    · intro a
      obtain ⟨i, hi⟩ := exists_blkE lev a
      exact ⟨⟨⟨lev a, Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a))⟩, i⟩, hi⟩)
def kpWord : FreeAlgebra ℂ (Bool × Fin n × Fin n) →ₐ[ℂ] FreeAlgebra ℂ (Bool × Fin n × Fin n) :=
  FreeAlgebra.lift ℂ fun p => if p.1 then FreeAlgebra.ι ℂ (true, p.2) - FreeAlgebra.ι ℂ (false, p.2)
    else FreeAlgebra.ι ℂ (true, p.2) + FreeAlgebra.ι ℂ (false, p.2)
def capLetter (lev : Fin n → ℕ) (p : ℕ × ℂ) : UD (bd lev) :=
  if h : p.1 < numLev lev then
    mi (bd lev) ⟨p.1, h⟩ (qdet (eu (bd lev ⟨p.1, h⟩)) (p.2 + ((bd lev ⟨p.1, h⟩ : ℂ) - 1) / 2))
  else 1
def capWord (lev : Fin n → ℕ) : FreeAlgebra ℂ (ℕ × ℂ) →ₐ[ℂ] UD (bd lev) := FreeAlgebra.lift ℂ (capLetter lev)
end GlobalTheory.CompanionTheory.BlockCapelliWords


