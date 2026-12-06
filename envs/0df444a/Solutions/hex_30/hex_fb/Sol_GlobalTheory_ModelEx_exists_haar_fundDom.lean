-- Prove2me | solution 1 for GlobalTheory.ModelEx.exists_haar_fundDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:24:17.033478+00:00
-- url     : https://prove2.me/submissions/f4cc3e42-8502-4dbd-be73-7eadb31ad306

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxCoordinatesTensorHermitian
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumAnyDarbouxCoordinatesStatement
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_fd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopologyStatement
import Definitions.hex_fd.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyRationalUnitaryStatement
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Theorems.hex_4e.hex_ea.Thm_GlobalTheory_FundDomDiscrete_exists_isFundamentalDomain
import Theorems.hex_04.hex_d4.Thm_GlobalTheory_T_discreteTopology_rational_unitary
import Theorems.hex_2d.hex_18.Thm_GlobalTheory_T_unitary_adelic_group_topology


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ModelEx
namespace GlobalTheory.ModelEx
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E), ∃ (μ : MeasureTheory.Measure (UA σ J)) (𝓕 : Set (UA σ J)),
      μ.IsHaarMeasure ∧ MeasureTheory.IsFundamentalDomain (ratU σ J) 𝓕 μ := by
  intro F E _ _ _ _ _ σ n J
  obtain ⟨h1, h2, h3, h4⟩ := GlobalTheory.T.unitary_adelic_group_topology F E σ n J
  haveI := h1; haveI := h2; haveI := h3; haveI := h4
  haveI := GlobalTheory.T.discreteTopology_rational_unitary F E σ n J
  haveI : BorelSpace (UA σ J) := ⟨rfl⟩
  obtain ⟨𝓕, h𝓕⟩ := GlobalTheory.FundDomDiscrete.exists_isFundamentalDomain (ratU σ J) (MeasureTheory.Measure.haar)
  exact ⟨MeasureTheory.Measure.haar, 𝓕, inferInstance, h𝓕⟩
end GlobalTheory.ModelEx
