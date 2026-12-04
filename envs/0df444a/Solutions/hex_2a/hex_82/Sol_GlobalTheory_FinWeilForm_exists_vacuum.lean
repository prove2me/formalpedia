-- Prove2me | solution 1 for GlobalTheory.FinWeilForm.exists_vacuum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:45:20.813839+00:00
-- url     : https://prove2.me/submissions/19910188-9269-4f30-821c-c25283ebc3bb

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_4e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCharacter
import Definitions.hex_fe.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceHalfHeisenbergInvariantForm
import Definitions.hex_4b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurLemmaThetaFunctionsOrientedPair
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_78.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLatticesStatement
import Definitions.hex_e5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocalStatement
import Definitions.hex_a1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicUnitaryCharacterTrivialAtNonsplitPlaceStatement
import Definitions.hex_fb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteWeilRepEqLatticeIntertwinerMulCharacter
import Theorems.hex_d4.hex_94.Thm_GlobalTheory_FinWeilForm_placeIdem_smul_self
import Theorems.hex_83.hex_10.Thm_GlobalTheory_FinWeilForm_exists_theta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_da.hex_ce.Thm_Formalism_MainNotions_Lnk_latF
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_58.hex_74.Thm_GlobalTheory_FinWeilO_coe_opF
import Theorems.hex_67.hex_b5.Thm_GlobalTheory_FinWeilO_exists_half_of_nonSplit
import Theorems.hex_b7.hex_89.Thm_GlobalTheory_FinWeilO_phase_two
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_11.hex_15.Thm_GlobalTheory_HeisenbergGaussianSeries_exists_theta
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_74.hex_dd.Thm_GlobalTheory_PlaceModel_latO_le_top
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts GlobalTheory.FinWeil GlobalTheory.FinWeilO GlobalTheory.FockCompare GlobalTheory.VacUnique GlobalTheory.RatAut
open scoped TensorProduct Kronecker ComplexOrder Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinWeilForm
open GlobalTheory.SplitDetChar GlobalTheory.SplitScalar
variable {D : D7} {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {χS χT : (AE D)ˣ →* Circle}
namespace GlobalTheory.FinWeilForm
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {w : 𝓞 D.host.E} {lam : ℕ →* ℂ}
    {Om : GA D S × GA D T →* Module.End ℂ (thetaSub ψ S T)} (h : IsLatRep hψ.1 ΛS ΛT w lam Om) :
    ∃ f, f ≠ 0 ∧ IsThetaFunO ψ S T f ∧ ∀ v η, NonSplitAt D v η →
      ∀ u ∈ (latO S T ΛS ΛT fun w => w = v), heisO ψ S T u f = f := by
  obtain ⟨f, f0, hf⟩ := exists_theta hψ S T
  obtain ⟨e, he, e0⟩ : ∃ e, Fixes (opF hψ.1 S T w) (latF S T ΛS ΛT) e ∧ e ≠ 0 := by
    by_contra hn
    push_neg at hn
    have : (⊤ : Submodule ℂ (thetaSub ψ S T)) ≤ ⊥ := by
      rw [← h.span, Submodule.span_le]
      rintro _ ⟨x, e, he, rfl⟩
      rw [hn e he, map_zero]
      exact zero_mem _
    exact f0 (congrArg Subtype.val ((Submodule.mem_bot ℂ).1 (this (Submodule.mem_top (x := ⟨f, hf⟩)))))
  refine ⟨e, fun h0 => e0 (Subtype.ext h0), e.2, fun v η hv u hu => ?_⟩
  obtain ⟨b, hb, hb'⟩ := exists_half_of_nonSplit hv
  have hu' := GlobalTheory.PlaceModel.latO_le_top _ hu
  let a : XF S T := XF.mk u (latO_fin hu')
  have ha : a ∈ latF S T ΛS ΛT := hu'
  have e0 : algebraMap (AF D.host.F) (AE D) η • u = u := placeIdem_smul_self hv.1 hu
  have e1 : a = 2 • (b • a) := by
    rw [two_nsmul, ← add_smul, ← two_mul, hb']
    exact XF.ext e0.symm
  have e2 : b • a ∈ latF S T ΛS ΛT := GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ b hb _ ha
  have h1 := congrArg Subtype.val (he a ha)
  rw [coe_opF] at h1
  have h2 : phase ψ w a = 1 := by rw [e1]; exact phase_two h.sd w e2
  rwa [h2, one_smul] at h1
end GlobalTheory.FinWeilForm
