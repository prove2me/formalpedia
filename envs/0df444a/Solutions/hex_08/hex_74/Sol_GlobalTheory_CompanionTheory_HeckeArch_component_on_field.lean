-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeArch.component_on_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:45.435866+00:00
-- url     : https://prove2.me/submissions/5fcc4093-2a58-4a2c-bbf5-318a67d08235

import Mathlib
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_15.hex_c4.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalFinite
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Definitions.hex_32.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousIdeleCircle
import Definitions.hex_28.hex_c9.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsArch
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_01.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCMTypeOfEmbeddingsCardEqFinrank
import Definitions.hex_d3.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CmHeckeCharacterInfinityType
import Theorems.hex_fc.hex_c9.Thm_GlobalTheory_CompanionTheory_HeckeArch_infiniteEmbedding_eq
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_fa.hex_88.Thm_GlobalTheory_CompanionTheory_HeckeBridge_coe_toIdele
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_InfTypeLocal_infType_iff_local
import Theorems.hex_5a.hex_41.Thm_GroundTheory_Global_HeckeCharacter_infiniteComponent_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds GlobalTheory.HeckeEps GlobalTheory.CompanionTheory.HeckeBridge GroundTheory.Global GroundTheory.LocalField GroundTheory.Global.IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar)
open Formalism.L2.Host (unif atFin unif_spec)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeArch
open InfinitePlace.Completion
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.CompanionTheory.HeckeArch
theorem _root_.solution (χ : HChar E) (hu : IsUnitary χ) {I : Type} [Fintype I] {φ : I → E →+* ℂ}
    (hφ : Function.Bijective fun i => InfinitePlace.mk (φ i)) (n : I → ℤ)
    (hn : Formalism.L2.Host.HChar.HasInf χ φ n) (i : I) (k : Eˣ) :
    (((toHecke χ hu).infiniteComponent (InfinitePlace.mk (φ i)) (Formalism.L2.Host.atInf _ k) : Circle) : ℂ) =
      (φ i (k : E) / ((‖φ i (k : E)‖ : ℝ) : ℂ)) ^ n i := by
  have h := (GlobalTheory.InfTypeLocal.infType_iff_local E I φ hφ χ.1 χ.2.1 n).1 hn i k
  rw [HeckeCharacter.infiniteComponent_apply, coe_toIdele, infiniteEmbedding_eq]
  exact h
end GlobalTheory.CompanionTheory.HeckeArch
