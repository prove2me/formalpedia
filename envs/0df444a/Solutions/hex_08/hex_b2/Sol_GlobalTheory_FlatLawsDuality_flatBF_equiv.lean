-- Prove2me | solution 1 for GlobalTheory.FlatLawsDuality.flatBF_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:03:44.925232+00:00
-- url     : https://prove2.me/submissions/5ec94822-219a-4170-a0dd-dd3dca0135eb

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_72.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsPreserveThetaFunctionsStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_15.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatSchwartzEquivariantStatement
import Definitions.hex_66.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatIntertwinesWeilActionStatement
import Definitions.hex_d0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatSchwartzTargetUnipotentConjBesselCharacterStatement
import Definitions.hex_da.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumDescendsToWittCoreStatement
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlaces
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_1a.hex_ed.Thm_GlobalTheory_T_besselToJacobiFlatSchwartz_equivariant
import Theorems.hex_b7.hex_f7.Thm_GlobalTheory_T_weilDatum_descends_to_wittCore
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatLawsDuality
namespace GlobalTheory.FlatLawsDuality
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (ρ : ℕ) (B : BesLev D ρ) (J : JacLev D ρ) (s : StepBF ψ B J) (f : WO B.V J.W → ℂ), IsThetaFunO ψ B.V J.W f → ∀ n ∈ flagN J.d, ∀ h : GA D J.W₀, flatBF s (s.om (1, n * J.d.emb0 h) f) = star (psiFlag ψ J.d n) • opA ψ J.d B.o B.ζ s.om₀ n h (flatBF s f) := by
  intro D ψ ρ B J s f hf n hn h
  obtain ⟨om', hom'⟩ := (GlobalTheory.T.weilDatum_descends_to_wittCore D ψ B.V J.W s.χV s.χW s.om s.weil).1 B.V₀ ρ B.d
  have e := GlobalTheory.T.besselToJacobiFlatSchwartz_equivariant D ψ ρ B J s om' hom' f hf 1 n hn h
  have e1 : embA B.d B.o 1 = 1 := map_one _
  have e2 : B.o.emb (1, 1) = 1 := map_one _
  rw [e1, e2] at e
  rw [e, show s.om₀ (1, 1) = 1 from map_one _, Module.End.one_apply]
end GlobalTheory.FlatLawsDuality
