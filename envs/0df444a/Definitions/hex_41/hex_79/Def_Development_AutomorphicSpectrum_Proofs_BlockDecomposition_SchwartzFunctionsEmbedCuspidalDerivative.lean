-- Prove2me | Definitions.hex_41.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionsEmbedCuspidalDerivative
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzFunctionsEmbedCuspidalDerivative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:02:31.586126+00:00
-- url     : https://prove2.me/theorems/41791642-e8fe-5415-9a6d-3c655341e3e9
-- title:
--   Schwartz Functions Embed Cuspidal Derivative
-- statement:
--   Definitions and structural lemmas for Schwartz Functions Embed Cuspidal Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzFunctionsEmbedCuspidalDerivative.lean

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_2b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueSequenceHolds
import Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
import Definitions.hex_15.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgCommutationHoldsStatement
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Definitions.hex_ca.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeTwistedIso
import Definitions.hex_10.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_3c.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeZeroWhittakerKernel
import Definitions.hex_88.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistedKernelTopStatement
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalIsGenericStatement
import Definitions.hex_db.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquivariantFunctionalsEqDualAnnihilator
import Definitions.hex_4e.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipBEqUnipotent
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FixedEqFixedVectors
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_94.hex_3b.Def_GroundTheory_AutomorphicForms_ContragredientTranspose
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_0c.hex_a7.Thm_GlobalTheory_CompanionTheory_MirFourier_isCompact_polyBall
import Theorems.hex_6e.hex_49.Thm_GlobalTheory_CompanionTheory_MirFourier_isOpen_polyBall
import Theorems.hex_88.hex_96.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_periodic
import Theorems.hex_19.hex_a4.Thm_GlobalTheory_CompanionTheory_MirLevi_restr_support
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_HasQExpansion_sub
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4b.hex_76.Thm_GlobalTheory_NbVec_IntE_sub
import Theorems.hex_df.hex_3e.Thm_GlobalTheory_OpTrace_IsTraceClass_comp_left
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.BZShellOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.LocGL GlobalTheory.BZSeg
def glCast {a b : ℕ} (c : a = b) (g : GL (Fin a) k) : GL (Fin b) k := c ▸ g
open GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirLevi GlobalTheory.CompanionTheory.BZOnto.PerpSmall
theorem isOpen_shiftBall (n : ℕ) (s : kˣ) (p : Fin n → k) :
    IsOpen {v : Fin n → k | Multiplicative.ofAdd (v - p) ∈ polyBall (k := k) n s} :=
  (isOpen_polyBall n s).preimage (continuous_ofAdd.comp (continuous_id.sub continuous_const))
theorem restr_lc {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ (LH k n) E)
    (f : cIndSpace (LH k n) ρ) : IsLocallyConstant (restr ρ f) := by
  obtain ⟨s, hs⟩ := restr_periodic ρ f
  refine (IsLocallyConstant.iff_exists_open _).2 fun v => ⟨_, isOpen_shiftBall n s v, ?_, fun y hy => ?_⟩
  · show Multiplicative.ofAdd (v - v) ∈ polyBall (k := k) n s
    rw [sub_self, ofAdd_zero]; exact one_mem _
  have hy' : Multiplicative.ofAdd (y - v) ∈ polyBall (k := k) n s := hy
  have e : v + (y - v) = y := by abel
  exact (congrArg (restr ρ f) e).symm.trans (hs v (y - v) hy')
theorem restr_cs {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ (LH k n) E)
    (f : cIndSpace (LH k n) ρ) : HasCompactSupport (restr ρ f) := by
  obtain ⟨S, hS⟩ := restr_support ρ f
  refine HasCompactSupport.intro ((isCompact_polyBall n S).image continuous_toAdd) fun v hv => ?_
  by_contra h
  exact hv ⟨Multiplicative.ofAdd v, hS v h, rfl⟩
def restrS {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ (LH k n) E) :
    cIndSpace (LH k n) ρ →ₗ[ℂ] SchF k n E where
  toFun f := ⟨restr ρ f, restr_lc ρ f, restr_cs ρ f⟩
  map_add' _ _ := Subtype.ext (map_add (restr ρ) _ _)
  map_smul' c f := Subtype.ext (map_smul (restr ρ) c f)
def schMap {d : ℕ} {E E' : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E'] (ι : E →ₗ[ℂ] E') :
    SchF k d E →ₗ[ℂ] SchF k d E' where
  toFun f := ⟨fun y => ι (f.1 y), f.2.1.comp ι, f.2.2.comp_left (map_zero ι)⟩
  map_add' f f' := Subtype.ext (funext fun y => map_add ι _ _)
  map_smul' c f := Subtype.ext (funext fun y => map_smul ι c _)
end GlobalTheory.CompanionTheory.BZShellOpen
end


