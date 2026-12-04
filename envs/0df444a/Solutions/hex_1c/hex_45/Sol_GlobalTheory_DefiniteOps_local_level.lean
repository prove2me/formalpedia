-- Prove2me | solution 1 for GlobalTheory.DefiniteOps.local_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:24:24.262265+00:00
-- url     : https://prove2.me/submissions/48048f2d-f4a1-4296-920c-14c66d39d29e

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicInnerDoubleCosetOpAdjoint
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_2e.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReprMemOfBasisRational
import Definitions.hex_a3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DcOpCommOfCommute
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVectorStatement
import Definitions.hex_39.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeCombinationsCommuteFixedVectorsStatement
import Definitions.hex_3e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalHeckeConjPlaceEqDualLabelStatement
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealizationFamilyNormalOperators
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_6d.hex_5b.Thm_GlobalTheory_IdemSupport_commute_of_suppF
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_b6.hex_26.Thm_GlobalTheory_LevSplit_lev_split
import Theorems.hex_68.hex_48.Thm_GlobalTheory_SplitHeckeAdj_chi_eq
import Theorems.hex_5f.hex_e2.Thm_GlobalTheory_SplitHeckeAdj_fin_lift
import Theorems.hex_36.hex_8a.Thm_GlobalTheory_SplitHeckeAdj_idem_mul_one_sub
import Theorems.hex_50.hex_26.Thm_GlobalTheory_SplitHeckeAdj_mem_J


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteOps
open GlobalTheory.SplitHeckeAdj GlobalTheory.IdemSupport
variable {D : D7}
variable (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E))
  (L : LevDat D.host.E ℂ V.rank) (hβ : IsBaseFrame V β Λ 1) (P : Pl D.host.E)
  (hoff : ∀ PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ P ∧ ¬ Formalism.IndefR.Lev.IsConjPl PP P)
include hβ hoff
namespace GlobalTheory.DefiniteOps
theorem _root_.solution {e f : AE D} (hP : IsPrimeIdem P e f) :
    (∀ k ∈ (levEnv V β L).J, ∃ k₁ ∈ (levEnv V β L).J, ∃ k₂ ∈ (levEnv V β L).J,
        k₁ ∈ (suppGroup V f).map (fin V) ∧ k = k₁ * k₂ ∧ ∀ l ∈ (suppGroup V f).map (fin V), Commute k₂ l) ∧
      (∀ k : (levEnv V β L).J, (k : Bridge.Gf V) ∈ (suppGroup V f).map (fin V) → (levEnv V β L).χ k = 1) ∧
      ∀ g, g ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f k} ↔ g ∈ suppGroup V f ∧ fin V g ∈ (levEnv V β L).J := by
  have h01 := (supported_group_and_prime_idempotents V).2.2.1 P e f hP
  have hff := h01.1
  have hN := h01.2.2.1
  have h1 : ((1 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
    rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top
  have h03 := (GlobalTheory.LevSplit.lev_split V β Λ 1 (flag1L L) hβ).2 P e f hP h1 hoff
  have hK := h03.1
  have hχ := h03.2.1
  have hsp := h03.2.2
  refine ⟨fun k hk => ?_, ?_, fun g => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := fin_lift V k
    obtain ⟨k₁, h₁, k₂, h₂, s₁, s₂, rfl⟩ := hsp g ((mem_J V β L hg).1 hk)
    refine ⟨fin V k₁, (mem_J V β L h₁.1).2 h₁, fin V k₂, (mem_J V β L h₂.1).2 h₂, ⟨k₁, s₁, rfl⟩, map_mul _ _ _, ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    exact (commute_of_suppF V (idem_mul_one_sub f hff) hl s₂).symm.map (fin V)
  · rintro ⟨k, hk⟩ ⟨g, hg, hgk⟩
    obtain rfl : fin V g = k := hgk
    exact Units.ext ((chi_eq V β L hk).trans (hχ g ((mem_J V β L (hN g hg)).1 hk) hg))
  · exact ⟨fun h => ⟨h.2, (mem_J V β L (hN g h.2)).2 ((hK g h.2).2 h.1)⟩,
      fun h => ⟨(hK g h.1).1 ((mem_J V β L (hN g h.1)).1 h.2), h.1⟩⟩
end GlobalTheory.DefiniteOps
