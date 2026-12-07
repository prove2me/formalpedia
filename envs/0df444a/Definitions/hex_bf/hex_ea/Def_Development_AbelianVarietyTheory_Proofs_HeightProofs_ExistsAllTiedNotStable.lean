-- Prove2me | Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAllTiedNotStable
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAllTiedNotStable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:21:25.614482+00:00
-- url     : https://prove2.me/theorems/bfea97d2-c9e6-5b09-b350-0f4c22fb2f7b
-- title:
--   Exists All Tied Not Stable
-- statement:
--   Definitions and structural lemmas for Exists All Tied Not Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAllTiedNotStable.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_2d.hex_e6.Def_Formalism_LocalToGlobal_BesselHermitianTheta_NoncompactGapAtLeastRange
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_9f.hex_bc.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BlattnerShiftsSignedParameters
import Definitions.hex_82.hex_e1.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_IsTypeAtCentral
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AutomorphicFormUniformLimitDiscreteSeriesSeriesStatement
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.FinitePartTypes Matrix
open scoped TensorProduct ContDiff
namespace GlobalTheory.TypeAtCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Pred
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (τ : D.what₂.Tau)
abbrev GoodAt (S : SPar) : Prop := GoodPar V.rank (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 S
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : SPar}
  {σ : Matrix (Fin V.rank) (Fin V.rank) ℂ → (H →L[ℂ] H)} {lam : Fin V.rank → ℝ} {ε : Fin V.rank → Bool}
  {P : Matrix (Fin V.rank) (Fin V.rank) ℂ}
end Pred
variable {D : D7} {X : ThetaX D}
def Good (V : HSp D) (S : D.what₂.Tau → SPar) : Prop := ∀ τ, GoodAt V τ (S τ)
def VanishOffGood (X : ThetaX D) : Prop := ∀ V : HSp D, V.SigOK → ∀ S, ¬ Good V S → X.typ V S = ⊥
def Agree (T : ThetaTied D X) : Prop :=
  ∀ θ, IsInfFam (D := D) θ → ∀ V : HSp D, V.SigOK → ∀ S, Good V S → ∀ F : X.AF V,
    (∀ τ, IsTypeAt θ V τ (S τ) (T.ev V F)) ↔ ∀ τ, HasTypeAt θ V τ (S τ) (T.ev V F)
def TypAll (T : ThetaTied D X) : Prop :=
  AllSome (IsInfFam (D := D)) fun θ => ∀ V : HSp D, V.SigOK → ∀ S, Good V S →
    ∀ F, F ∈ X.typ V S ↔ ∀ τ, IsTypeAt θ V τ (S τ) (T.ev V F)
def ThetaDatumGood (T : ThetaTied D X) : Prop :=
  AllSome (IsInfFam (D := D)) fun θ => ∀ V : HSp D, V.SigOK → ∀ S, Good V S →
    ∀ F, F ∈ X.typ V S ↔ ∀ τ, HasTypeAt θ V τ (S τ) (T.ev V F)
open Classical in

def retype (X : ThetaX D) (J : ∀ V, Submodule ℂ (X.AF V)) : ThetaX D :=
  { X with typ := fun V S => if Good V S then X.typ V S else J V }
def allThetaData_retype {A : TH.ProvA} (h : AllTied D X A) (J : ∀ V, Submodule ℂ (X.AF V)) : AllTied D (retype X J) A where
  T := { h.T with }
  sm := h.sm
  ty := ⟨h.ty.1, fun θ hθ V hV S hS => by
    have e : (retype X J).typ V S = X.typ V S := if_pos hS
    rw [e]
    exact h.ty.2 θ hθ V hV S hS⟩
  W := { h.W with om_tw := { h.W.om_tw with } }
  unr := h.unr
  kf := { h.kf with }
  phiUp := h.phiUp
  B := { h.B with }
  real := h.real
  prov := h.prov
def thirdPar (D : D7) (t : ℕ) (ht : Odd t) (ht' : D.R.r + 5 ≤ t) : TPar D where
  t := t
  t_odd := ht
  t_ge := ht'
  u := fun _ _ => 1 / 3
  v := fun _ _ => 1 / 3
  b := fun _ _ => 1 / 3
  e := fun _ _ => 1 / 3
  eta := fun _ => 1 / 2
  eta_half := fun _ => Or.inl rfl
def StableGood (X : ThetaX D) : Prop :=
  ∀ (P : TPar D) (j : ℕ), j ≤ D.R.m → Good (X.Ys P.t j) (P.Dpar j) →
    (∀ g F, Formalism.MainNotions.CayleySignature.IsDv X P j F → Formalism.MainNotions.CayleySignature.IsDv X P j (X.actF _ g F)) ∧
    ∀ τ, ∀ h ∈ Formalism.QuantumDeterminants.UH (gramAt D (X.Ys P.t j) τ), ∀ F, Formalism.MainNotions.CayleySignature.IsDv X P j F →
      Formalism.MainNotions.CayleySignature.IsDv X P j (X.actR _ τ h F)
def Hypotheses₂ : Prop :=
  GlobalTheory.Published.DiscreteSeriesUpqExists ∧ GlobalTheory.Published.DiscreteSeriesUpqUnique ∧ GlobalTheory.Published.HarishChandraModules ∧
    GlobalTheory.Published.CasselmanWallach
end GlobalTheory.TypeAtCompare
end


