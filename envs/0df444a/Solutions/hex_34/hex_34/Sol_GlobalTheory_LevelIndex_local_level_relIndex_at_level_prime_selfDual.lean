-- Prove2me | solution 1 for GlobalTheory.LevelIndex.local_level_relIndex_at_level_prime_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:20:25.3237+00:00
-- url     : https://prove2.me/submissions/ad542e44-260b-4c74-98f4-9f7b0121659b

import Mathlib
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualStabiliserIndex
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_50.hex_3b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Tjcosets
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsFrameCm
import Definitions.hex_6d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexConjLevelVL
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_04.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingEquivAdicCompletionMemIntegersIff
import Definitions.hex_5d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemIntVIffOfSplitting
import Definitions.hex_ca.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitStabGLIffMemRange
import Definitions.hex_f3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexCongPre
import Definitions.hex_ec.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsUnitriGlEquiv
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabilizerIndex
import Definitions.hex_e8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMemProjEqOnFinset
import Definitions.hex_03.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalLevelRelIndexAtLevelPrimeSelfDual
import Theorems.hex_8c.hex_e1.Thm_GlobalTheory_LevelIndex_mem_pull
import Theorems.hex_27.hex_3c.Thm_GlobalTheory_LevelIndex_relIndex_pull
import Theorems.hex_50.hex_16.Thm_GlobalTheory_LevelIndex_card_residue
import Theorems.hex_31.hex_07.Thm_GlobalTheory_LevelIndex_congPre_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5c.hex_bb.Thm_Formalism_LogVandermondeBounds_StandardLattice_exists_row
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_5b.Thm_GlobalTheory_CongIndex_relIndex_congPre
import Theorems.hex_52.hex_c0.Thm_GlobalTheory_OverCompare_IsFrame_exists_row
import Theorems.hex_11.hex_66.Thm_GlobalTheory_OverCompare_IsRow_mem_stabFun_iff
import Theorems.hex_8d.hex_03.Thm_GlobalTheory_OverCompare_IsRow_ne_zero_iff
import Theorems.hex_b1.hex_d1.Thm_GlobalTheory_Proof_StabilizerIndex_index_stabRow
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.MainNotions.StandardLattice
open scoped TensorProduct
open GlobalTheory GlobalTheory.LevelIndex
open GlobalTheory.IndefiniteRowSideFullHecke.SelfDualStabiliserIndex GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] (sp : Spaces R F E)
variable {sp}
variable {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} (L : ColLevel R F E sp gp C A clsLat)
namespace GlobalTheory.LevelIndex
theorem _root_.solution {N : Submodule (𝓞 E) (Fin R.k → E)}
    (v : HeightOneSpectrum (𝓞 F)) (hs : Nat.card (𝓞 F ⧸ v.asIdeal) = A.T)
    (hv : (A.T : 𝓞 F) ∈ v.asIdeal) {φ} (h : LocalAtT L N v hv φ) :
    (((L.Uloc v).relIndex (levelVL sp.cm.sig sp.gram0 v N) : ℕ) : ℝ) =
      (A.T : ℝ) ^ R.k - 1 := by
  obtain ⟨-, -, -, -, -, hex, -, ⟨b, hb, hlev⟩, f, -, -, -, hf, -, -, hUf⟩ := h
  have hb' : GlobalTheory.OverCompare.IsFrame (partOf (prP φ) (locLat v N)) b := hb
  obtain ⟨r, hr⟩ := hb'.exists_row f
  have hst := hr.mem_stabFun_iff hb'
  generalize bc (n := Fin R.k) (prP φ) = p at hlev hst hex hUf
  have hsur : ∀ y, ∃ g ∈ UPts sp.cm.sig sp.gram0 (v.adicCompletion F), p g = y := fun y => by
    obtain ⟨g, hg, -⟩ := hex y
    exact ⟨g.1, g.2, hg⟩
  have hK : levelVL sp.cm.sig sp.gram0 v N =
      pull (UPts sp.cm.sig sp.gram0 (v.adicCompletion F)) p b
        (bc (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))).range := by
    ext g
    rw [mem_pull]
    exact ⟨fun hg => ⟨hg.1, (hlev g hg.1).1 hg⟩, fun hg => (hlev g hg.1).2 hg.2⟩
  have hU : L.Uloc v = pull (UPts sp.cm.sig sp.gram0 (v.adicCompletion F)) p b
      (congPre (algebraMap (v.adicCompletionIntegers F) (v.adicCompletion F))
        (IsLocalRing.maximalIdeal _) (GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.stabRow r)) := by
    ext g
    rw [mem_pull, hUf, hst]
    exact ⟨fun hg => ⟨hg.1.1, hg.2⟩, fun hg => ⟨(hlev g hg.1).2 (congPre_le _ _ _ hg.2), hg.2⟩⟩
  rw [hK, hU, relIndex_pull hsur, GlobalTheory.CongIndex.relIndex_congPre _ _ _ (FaithfulSMul.algebraMap_injective _ _)]
  exact GlobalTheory.Proof.StabilizerIndex.index_stabRow _ _ _ A.T_prime ((card_residue v).trans hs) r
    ((hr.ne_zero_iff hb').1 hf)
end GlobalTheory.LevelIndex
