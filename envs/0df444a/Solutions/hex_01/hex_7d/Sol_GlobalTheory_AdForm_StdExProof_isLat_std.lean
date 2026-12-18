-- Prove2me | solution 1 for GlobalTheory.AdForm.StdExProof.isLat_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:39:09.702431+00:00
-- url     : https://prove2.me/submissions/73beb301-f9b7-4e63-b839-c18ff854b6d7

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_d4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointFrameCharacter
import Definitions.hex_dd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointsLieOverDistinctPlaces
import Definitions.hex_11.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IncAMulMemIntAt
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
import Definitions.hex_c3.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PadicResidueFieldCardAndPrimeIrreducibleStatement
import Definitions.hex_16.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotSqDvdOfRationalPrimeSplitsCompletelyStatement
import Definitions.hex_c7.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacesDvdNormIffUnderPrimesDvdStatement
import Definitions.hex_88.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardPairsExistAtLevelPrime
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_10.hex_d2.Thm_Formalism_FourierDecayAlt_P_A5x7_int_iff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_19.hex_18.Thm_Formalism_L2_Ker_Seam_int_iff
import Theorems.hex_e6.hex_6b.Thm_Formalism_L2_Th1_H_mem_stdLat
import Theorems.hex_ee.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_int_iff
import Theorems.hex_49.hex_cd.Thm_GlobalTheory_FinPl_Model_mem_latV_std


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.AdForm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.AdForm.StdExProof
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.AdForm.StdExProof
theorem _root_.solution (p : SplitPt D k) (S : HSp D) (β : Frame p S (Fin S.rank)) (hb : β.b = 1) (L : Lat S)
    (hL : ∀ z, z ∈ L ↔ z ∈ intVec D _) : β.IsLat L (stdLat k (Fin S.rank)) := by
  intro x
  have hL' : ∀ z : Fin S.rank → D.host.E, z ∈ L ↔ ∀ i, ∃ b : 𝓞 D.host.E, (b : D.host.E) = z i := fun z => by
    rw [hL z]
    exact ⟨fun h i => ⟨⟨z i, h i⟩, rfl⟩, fun h i => by obtain ⟨b, hb⟩ := h i; exact hb ▸ b.2⟩
  rw [hb, Matrix.one_mulVec, GlobalTheory.FinPl.Model.mem_latV_std S L hL' p.v, mem_stdLat]
  refine forall_congr' fun i => ?_
  rw [p.int_iff]
  exact ⟨fun h => ⟨GlobalTheory.FinPl.FrameLat.sec_mem_idAt p _, h⟩, fun h => h.2⟩
end GlobalTheory.AdForm.StdExProof
