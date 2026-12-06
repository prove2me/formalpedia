-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CrisTransition.red_galBase_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:36:07.624674+00:00
-- url     : https://prove2.me/submissions/35459161-d900-4479-9ef3-65db01035ae7

import Mathlib
import Definitions.hex_80.hex_8c.Def_P2M_SchFnPtTw_f300f6c82fe8
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ac.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_RedGalBase
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_02.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReductionCommutesGaloisAction
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Theorems.hex_56.hex_ef.Thm_GroundTheory_PAdicHodge_ACris_acrisZero_eq_adjoin
import Theorems.hex_34.hex_2e.Thm_GroundTheory_PAdicHodge_AInf_fontaineTheta_gal_smul
import Theorems.hex_49.hex_c3.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_ker_fontaineTheta_eq_span_p_sub_teichmuller
import Theorems.hex_89.hex_cb.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_ofCompatible
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace PAlg
variable (A B C : PAlg l)
variable {A B C}
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace PAlg
variable (A B C : PAlg l)
end PAlg
end CrystallineSemistableComparison
end
end
section
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable (l : ℕ) [Fact l.Prime]
attribute [local instance] PAlg.ring PAlg.perf
variable {l}
namespace PAlg
variable (A : PAlg l)
variable {A} {B : PAlg l}
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace PAlg
variable (A B C : PAlg l)
variable {A B C}
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace PAlg
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
section Away
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
end Away
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
section Away
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
end Away
end CrystallineSemistableComparison
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
open Ideal WittVector IsLocalRing
namespace GroundTheory.PAdicHodge
section Cp
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
end Cp
end GroundTheory.PAdicHodge
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace PAlg
variable (A B C : PAlg l)
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
section Away
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
end Away
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace PAlg
variable (A B C : PAlg l)
variable {A B C}
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
namespace PAlg
variable (A B C : PAlg l)
variable {A B C}
end PAlg
end CrystallineSemistableComparison
end
end
section
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
namespace ACris
section Galois
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "θ" => WittVector.fontaineTheta (normInteger ℂ_[p]) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
end Galois
end ACris
end GroundTheory.PAdicHodge
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace PAlg
end PAlg
end CrystallineSemistableComparison
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisTransition
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {O : Type} [CommRing O] (F : Fn O) (κ : O →+* OC l)
theorem solution (σ : Gal(PadicAlgCl l/K)) {m n : ℕ} (h : n ≤ m) (r : (base l).Acr m) :
    (base l).red h (galBase σ m r) = galBase σ n ((base l).red h r) := by
  exact ((pdOk_twId σ _).red_acr h _).trans (congrArg (twAcr σ _ n) ((pdOk_hom (baseTw σ)).red_acr h r))
