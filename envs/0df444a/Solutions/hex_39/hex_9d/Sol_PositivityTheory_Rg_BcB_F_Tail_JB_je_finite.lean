-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.JB.je_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:07:41.643544+00:00
-- url     : https://prove2.me/submissions/fe7b5779-ffff-4cf6-a17b-d55942e9aa20

import Definitions.hex_0b.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PairDoubleCosetFiniteSupport
import Definitions.hex_e3.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_RunFinOf
import Definitions.hex_1e.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdIrrEquivOfOrdered
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothColRep
import Definitions.hex_12.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_PJEigB
import Theorems.hex_84.hex_fd.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_gap_base
import Theorems.hex_45.hex_3a.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_gap_base_add_single
import Theorems.hex_3f.hex_0d.Thm_PositivityTheory_Rg_BcB_F_Tail_JB_probe_inj
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_FinWeilO_coe_smul
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_8a.hex_26.Thm_GlobalTheory_Mass_IsFinProj_injOn
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_32.hex_b5.Thm_P2M_Formalism_BasicNotions_Examples__CD_Chart_injOn_8b27bc3b6990
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_44.hex_04.Thm_PositivityTheory_Rg_BcB_F_Tail_hkW_apply
import Theorems.hex_ec.hex_b1.Thm_PositivityTheory_Rg_BcB_F_Tail_pair_double_coset_bi_invariant
import Theorems.hex_71.hex_f5.Thm_PositivityTheory_Rg_BcB_F_Tail_pair_double_coset_finite_support
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.Tail.JB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
namespace PositivityTheory.Rg.BcB.F.Tail.JB
theorem _root_.solution (w : Pl E) (ϖ : (w.adicCompletion E)ˣ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GLw a w × GLw b w) V) [FiniteDimensional ℂ (GlobalTheory.PRep.fixed ρ (I2 a b w))] :
    {p : (Fin a → ℂˣ) × (Fin b → ℂˣ) | JE w ϖ ρ p.1 p.2}.Finite := by
  let pt : Option (Fin a ⊕ Fin b) → (Fin a → ℤ) × (Fin b → ℤ)
    | none => (x0 a, x0 b)
    | some (Sum.inl i) => (x0 a + Pi.single i 1, x0 b)
    | some (Sum.inr j) => (x0 a, x0 b + Pi.single j 1)
  have hpt : ∀ (o : Option (Fin a ⊕ Fin b)) (p : (Fin a → ℂˣ) × (Fin b → ℂˣ)),
      probe w p o = ev2 w p.1 p.2 (pt o).1 (pt o).2 := by
    intro o p
    rcases o with _ | i | j <;> rfl
  have hgap : ∀ o, Gap (pt o).1 ∧ Gap (pt o).2 := by
    intro o
    rcases o with _ | i | j
    · exact ⟨gap_base a, gap_base b⟩
    · exact ⟨gap_base_add_single i, gap_base b⟩
    · exact ⟨gap_base a, gap_base_add_single j⟩
  let T : Option (Fin a ⊕ Fin b) → Module.End ℂ (GlobalTheory.PRep.fixed ρ (I2 a b w)) := fun o =>
    hkW ρ (I2 a b w) (dc2 w ϖ (pt o).1 (pt o).2) (pair_double_coset_finite_support w ϖ _ _) (pair_double_coset_bi_invariant w ϖ _ _)
  refine Set.Finite.of_finite_image (f := probe w) ?_ (probe_inj w).injOn
  refine (Set.Finite.pi (t := fun o => {μ | (T o).HasEigenvalue μ})
    fun o => Module.End.finite_hasEigenvalue (T o)).subset ?_
  rintro _ ⟨p, ⟨v, hv, hne, hev⟩, rfl⟩ o _
  show (T o).HasEigenvalue (probe w p o)
  rw [hpt o p]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨v, hv⟩) ⟨Module.End.mem_eigenspace_iff.2 ?_, ?_⟩
  · apply Subtype.ext
    rw [Submodule.coe_smul]
    show ((hkW ρ (I2 a b w) _ _ _ ⟨v, hv⟩ : GlobalTheory.PRep.fixed ρ (I2 a b w)) : V) = _
    rw [hkW_apply]
    exact hev _ _ (hgap o).1 (hgap o).2
  · intro h0
    exact hne (congrArg Subtype.val h0)
end PositivityTheory.Rg.BcB.F.Tail.JB
