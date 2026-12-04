-- Prove2me | solution 1 for GlobalTheory.Mem.UnipCocompact.radicals_cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:28:14.165592+00:00
-- url     : https://prove2.me/submissions/b3600cfb-935c-4ae2-b3d3-a51348c0b38a

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Theorems.hex_c6.hex_5f.Thm_GlobalTheory_Mem_UnipCocompact_closure_radSet_cocompact
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2d.hex_31.Thm_GlobalTheory_AutFunCompare_GQ_eq
import Theorems.hex_0f.hex_c0.Thm_GlobalTheory_AutFunCompare_NI_eq
import Theorems.hex_fa.hex_cb.Thm_GlobalTheory_AutFunCompare_mem_unipRad_colSpan
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.UnipCocompact
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.UnipCocompact
theorem _root_.solution : ∀ (D : D7) (B : HSp D) (ρ : ℕ) (e : Matrix (Fin B.rank) (Fin ρ) D.host.E), IsIsoSub B e → (∃ K : Set (NFlag B e), IsCompact K ∧ ∀ n, ∃ γ ∈ NFlagQ B e, ∃ k ∈ K, n = γ * k) ∧ (∃ K : Set (NI B e), IsCompact K ∧ ∀ n, ∃ γ ∈ NIQ B e, ∃ k ∈ K, n = γ * k) := by
  intro D B ρ e he
  have key : ∀ (d : Fin ρ → ℕ) (H : Subgroup (GA D B)), H = Subgroup.closure (radSet D.sp.cm B e d) →
      ∃ K : Set H, IsCompact K ∧ ∀ n, ∃ γ ∈ (GQ B).subgroupOf H, ∃ k ∈ K, n = γ * k := by
    rintro d _ rfl
    rw [GlobalTheory.AutFunCompare.GQ_eq]
    exact closure_radSet_cocompact D.sp.cm B e he.1 he.2 d
  refine ⟨key Fin.val _ rfl, key (fun _ => 0) _ ?_⟩
  have hs : (NI B e : Set (GA D B)) = radSet D.sp.cm B e fun _ => 0 := by
    ext g
    rw [GlobalTheory.AutFunCompare.NI_eq, SetLike.mem_coe, GlobalTheory.AutFunCompare.mem_unipRad_colSpan]
    refine and_congr ⟨fun h i => ⟨0, fun _ _ => rfl, ?_⟩, fun h => ?_⟩ Iff.rfl
    · rw [Matrix.mulVec_zero]
      exact funext fun k => congrFun (congrFun h k) i
    · ext k i
      obtain ⟨a, ha, h'⟩ := h i
      rw [show a = 0 from funext fun j => ha j le_rfl, Matrix.mulVec_zero] at h'
      exact congrFun h' k
  rw [← hs, Subgroup.closure_eq]
end GlobalTheory.Mem.UnipCocompact
