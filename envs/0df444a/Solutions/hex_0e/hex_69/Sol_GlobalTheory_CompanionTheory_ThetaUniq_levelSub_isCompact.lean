-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaUniq.levelSub_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:55.303633+00:00
-- url     : https://prove2.me/submissions/4fada773-5340-4de7-ac17-c5e107dde2fb

import Mathlib
import Definitions.hex_26.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualImports
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_07.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DenseHasCompactSupport
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Theorems.hex_2f.hex_3e.Thm_GroundTheory_LocalField_IsCharacter_nsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory Complex
open scoped Real TensorProduct Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaUniq
namespace GlobalTheory.CompanionTheory.ThetaUniq
theorem _root_.solution (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (N : ℕ) :
    IsCompact (levelSub F κ N : Set (κ → FiniteAdeleRing (𝓞 F) F)) := by
  have h : IsCompact ((fun u : FiniteAdeleRing (𝓞 F) F => N • u) ''
      (GroundTheory.Global.integralFiniteAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))) :=
    (GroundTheory.Global.isCompact_integralFiniteAdeles (K := F)).image (continuous_id.nsmul N)
  convert isCompact_univ_pi fun _ : κ => h using 1
  ext x
  constructor
  · intro hx i _
    obtain ⟨u, hu, e⟩ := hx i
    exact ⟨u, hu, e.symm⟩
  · intro hx i
    obtain ⟨u, hu, e⟩ := hx i (Set.mem_univ i)
    exact ⟨u, hu, e.symm⟩
end GlobalTheory.CompanionTheory.ThetaUniq
