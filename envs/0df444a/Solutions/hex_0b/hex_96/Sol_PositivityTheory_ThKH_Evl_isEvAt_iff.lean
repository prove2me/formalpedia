-- Prove2me | solution 1 for PositivityTheory.ThKH.Evl.isEvAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:57:44.595485+00:00
-- url     : https://prove2.me/submissions/0d5d709d-b64b-422c-9684-278d9be363a6

import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_1f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTensorSkewHermitianLatticeOpenCompact
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_f6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_LagrangianStabilizerCharacterTrivial
import Definitions.hex_28.hex_ba.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_EvlBridge
import Theorems.hex_d2.hex_91.Thm_PositivityTheory_ThKH_Evl_acts_iff
import Theorems.hex_f3.hex_6a.Thm_PositivityTheory_ThKH_Evl_at_mul
import Theorems.hex_fb.hex_ce.Thm_GlobalTheory_LatVac_at_liftV
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKH PositivityTheory.ThKH.Evl
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.LatVac (liftV psiAt locCo evFin_liftV at_liftV)
open PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
variable {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) {v : Pl F} {m : ℕ}
namespace PositivityTheory.ThKH.Evl
theorem _root_.solution {Cy : Matrix (Fin d) (Fin m) (AE F E)} (h : IsLagAt σ W v Cy) (ψ : AddChar (AF F) ℂ)
    (l : Fn F n d v →ₗ[ℂ] ℂ) :
    IsEvAt M ψ v Cy l ↔ ∀ w ∈ lagr M v Cy, ∀ φ ∈ SB _, l (schr (psiAt ψ v) w φ) = l φ := by
  constructor
  · rintro hl _ ⟨z, rfl⟩ φ hφ
    exact hl z φ hφ _ ((acts_iff M.co ψ (at_mul h.supp z) hφ).2 rfl)
  · intro hl z φ hφ φ₁ h₁
    rw [(acts_iff M.co ψ (at_mul h.supp z) hφ).1 h₁]
    exact hl _ ⟨z, rfl⟩ φ hφ
end PositivityTheory.ThKH.Evl
