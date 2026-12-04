-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.mem_KDq_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:28:56.315755+00:00
-- url     : https://prove2.me/submissions/bbe6eaf8-cb13-42b8-b2ea-dd383b9c7e4f

import Mathlib
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_de.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryDeterminantKernelOpenAndFactor
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e3.hex_b2.Thm_GlobalTheory_Mem_Chr_IdlFact_finite_valAt_ne_one
import Theorems.hex_03.hex_54.Thm_GlobalTheory_Mem_DetClass_compAt_locF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr
open ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin unif ordF OverP)
open Formalism.HermitianLatticesTheory (localization₂ gmap)
open GlobalTheory.CharValCompare (IsFr)
open GlobalTheory.TopStep (IsLiftFr)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) (SG SQ : Finset (HeightOneSpectrum (𝓞 H.E)))
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (a : Ideles H.E) (h : ∀ v : HeightOneSpectrum (𝓞 H.F), ∃ k : (H.F)ˣ, ∀ w : HeightOneSpectrum (𝓞 H.E),
    w.under (𝓞 H.F) = v → Valued.v (compAt w a / algebraMap H.E _ (algebraMap H.F H.E k)) = 1 ∧
      ((∃ i, OverP H (H.g i) w) ∨ AtQ H SQ w → Valued.v (compAt w a / algebraMap H.E _ (algebraMap H.F H.E k) - 1) < 1)) :
    a ∈ KDq H SQ := by
  classical
  choose κ hκ using h
  have hfin := (finite_level H SQ).union (IdlFact.finite_valAt_ne_one a)
  set S := hfin.toFinset.image fun w => w.under (𝓞 H.F) with hS
  set b := a / ∏ v ∈ S, locF (L := H.E) H.F v (κ v) with hb
  have hc : ∀ w, compAt w b = if w.under (𝓞 H.F) ∈ S then
      compAt w a / algebraMap H.E _ (algebraMap H.F H.E (κ (w.under (𝓞 H.F)))) else compAt w a := fun w => by
    rw [hb, map_div, map_prod, Finset.prod_congr rfl fun v _ => compAt_locF H.F w v (κ v), Finset.prod_ite_eq]
    split_ifs
    · rfl
    · exact div_one _
  have hmem : ∀ w, ((∃ i, OverP H (H.g i) w) ∨ AtQ H SQ w) ∨ IdlFact.valAt w a ≠ 1 → w.under (𝓞 H.F) ∈ S := fun w hw =>
    Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hw)
  have hl : ∀ w, (∃ i, OverP H (H.g i) w) ∨ AtQ H SQ w → Valued.v (compAt w b - 1) < 1 := fun w hw => by
    rw [hc, if_pos (hmem w (Or.inl hw))]
    exact (hκ _ w rfl).2 hw
  have hbK : b ∈ KDq H SQ := by
    refine mem_KDq_of_congQ H SQ ⟨fun w => ?_, fun i w hw => hl w (Or.inl ⟨i, hw⟩), fun w hw => hl w (Or.inr hw)⟩
    show Valued.v (compAt w b) = 1
    rw [hc]
    split_ifs with h1
    · exact (hκ _ w rfl).1
    · by_contra hne
      exact h1 (hmem w (Or.inr hne))
  rw [← div_mul_cancel a (∏ v ∈ S, locF (L := H.E) H.F v (κ v))]
  exact mul_mem hbK (prod_mem fun v _ => locF_mem_KDq H SQ v _)
end GlobalTheory.Mem.Col2
