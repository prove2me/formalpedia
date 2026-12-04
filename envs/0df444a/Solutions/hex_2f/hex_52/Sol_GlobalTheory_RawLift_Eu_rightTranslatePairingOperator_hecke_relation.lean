-- Prove2me | solution 1 for GlobalTheory.RawLift.Eu.rightTranslatePairingOperator_hecke_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:30:45.91416+00:00
-- url     : https://prove2.me/submissions/a77c84cc-bf90-419e-9398-36c60ea5e2ef

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ec.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivialLevelCosetRepresentativeMemLevel
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RightTranslateOperatorMulLocalOperatorHasSum
import Theorems.hex_a2.hex_e7.Thm_GlobalTheory_RawLift_Eu_rightTranslatePairingOperator_spec
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
open Classical
noncomputable section
open GlobalTheory GlobalTheory.RawLift GlobalTheory.RawLift.Eu
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.RawLift.Eu
theorem _root_.solution {R : RealDat D A Ks} {i : Fin D.R.m} (hTL : TransLaws R i) {v : HeightOneSpectrum (𝓞 D.host.F)}
    {f : AE D} (hf : IsFinIdem D v f) {α : GA D (Wc D i)} (hα : SuppF (Wc D i) f α) (C : Finset (GA D (Wc D i)))
    (hCs : ∀ δ ∈ C, SuppF (Wc D i) f δ)
    (hC : IsCosetRep (Wc D i) {k | k ∈ levW R i ∧ SuppF (Wc D i) f k} α C) {γ : GA D (Wc D i)}
    (hγ : γ ∈ GfC (Wc D i)) :
    Bop R i γ * ∑ δ ∈ C, Bop R i δ = ∑ δ ∈ C, Bop R i (γ * δ) := by
  have hCG : ∀ δ ∈ C, δ ∈ GfC (Wc D i) := fun δ hδ => (hC.1 δ hδ).1
  apply ContinuousLinearMap.ext; intro y
  obtain ⟨y', -, hy'⟩ := hTL.2.1 v f hf α hα C hCs hC y
  have e1 : y' = ∑ δ ∈ C, Bop R i δ y := by
    apply ext_inner_left ℂ; intro x
    rw [inner_sum, ← hTL.2.2.2.2.2 x y', hy' 1 (GfC (Wc D i)).one_mem x]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    rw [one_mul, rightTranslatePairingOperator_spec hTL (hCG δ hδ)]
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ← e1]
  apply ext_inner_left ℂ; intro x
  rw [inner_sum, ← rightTranslatePairingOperator_spec hTL hγ, hy' γ hγ x]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  rw [rightTranslatePairingOperator_spec hTL (mul_mem hγ (hCG δ hδ))]
end GlobalTheory.RawLift.Eu
