-- Prove2me | solution 1 for GlobalTheory.Orb.exists_isTestArchG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:53:54.588251+00:00
-- url     : https://prove2.me/submissions/db1ee653-84ac-48e4-bf57-71a75c472ccb

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Theorems.hex_ef.hex_c3.Thm_GlobalTheory_Orb_IsPseudoCoeff_exists_smul
import Theorems.hex_a3.hex_fd.Thm_GlobalTheory_Orb_isPseudoCoeff_dsRep_iff
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_c1.hex_6d.Thm_GlobalTheory_AdelicU_IsRestrGroup_exists_smul
import Theorems.hex_c5.hex_7b.Thm_GlobalTheory_AdelicU_placeOf_bijective
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AdelicU GlobalTheory.OpTrace NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.AutomorphicL2Unitary (IsTopIrreducible)
open scoped ENNReal NNReal Topology ComplexConjugate ContDiff InnerProductSpace Matrix
noncomputable section
open GlobalTheory GlobalTheory.Orb
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S)
namespace GlobalTheory.Orb
theorem _root_.solution
    (h : ∀ ρ, haveI := (M.ds ρ).1
      ∃ (μ : Measure (Formalism.REAL.UJ (M.ε ρ))) (_ : μ.IsHaarMeasure) (f : Formalism.REAL.UJ (M.ε ρ) → ℂ),
        IsPseudoCoeff (ujMat (M.ε ρ)) μ (ujRep (M.ds ρ).2.2.1) f)
    (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)) [∀ w, (μa w).IsHaarMeasure] : ∃ fa, IsTestArchG M μa fa := by
  have h1 : ∀ ρ, haveI := (M.ds ρ).1
      ∃ f, IsPseudoCoeff (matAt V ρ) (μa (placeOf D ρ)) (dsRep M ρ) f := fun ρ => by
    haveI := (M.ds ρ).1
    obtain ⟨μ, _, f, hf⟩ := h ρ
    obtain ⟨c, -, hc⟩ := hf.exists_smul ((μa (placeOf D ρ)).map (frameEquiv M ρ))
    exact ⟨_, (isPseudoCoeff_dsRep_iff M ρ _ _).1 hc⟩
  choose f hf using h1
  let p := Equiv.ofBijective _ (placeOf_bijective D)
  refine ⟨Equiv.piCongrLeft (fun w => GArch D.sp.cm.sig V.gram w → ℂ) p f, fun ρ => ?_⟩
  exact (Equiv.piCongrLeft_apply_apply (fun w => GArch D.sp.cm.sig V.gram w → ℂ) p f ρ).symm ▸ hf ρ
end GlobalTheory.Orb
