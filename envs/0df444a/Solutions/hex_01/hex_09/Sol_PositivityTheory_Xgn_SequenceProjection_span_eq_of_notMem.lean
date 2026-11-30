-- Prove2me | solution 1 for PositivityTheory.Xgn.SequenceProjection.span_eq_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:32:08.925598+00:00
-- url     : https://prove2.me/submissions/492ac4ae-6e45-4332-b501-6dc5a02f18ad

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_af.hex_10.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceDifferentialsExist
import Definitions.hex_3a.hex_26.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceProjectionExists
import Theorems.hex_42.hex_b5.Thm_PositivityTheory_Xgn_SequenceProjection_inv_mem
import Theorems.hex_3d.hex_da.Thm_PositivityTheory_Xgn_SequenceProjection_pow_mem
import Theorems.hex_ee.hex_b6.Thm_P2M_PositivityTheory_Xgn_SequenceProjection_om__le_d80dd58f6739

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceProjection
open GlobalTheory.CompanionTheory.Ar.HT
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {V : Type} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower A K V]
  (D : HTChart A K c p R N V)
namespace PositivityTheory.Xgn.SequenceProjection
theorem _root_.solution (hinj : Function.Injective (algebraMap A K)) (𝔮 : Ideal A) [h : 𝔮.IsPrime]
    (hp : (p : A) ∉ 𝔮) :
    Submodule.span (locAt K 𝔮) (D.om' : Set V) = Submodule.span (locAt K 𝔮) (D.om : Set V) := by
  refine le_antisymm (Submodule.span_mono (om'_le D)) (Submodule.span_le.2 fun x hx => ?_)
  obtain ⟨h0, h1⟩ := inv_mem hinj 𝔮 (v := (p : A) ^ R) fun hh => hp (h.mem_of_pow_mem _ hh)
  have h2 := Submodule.smul_mem (Submodule.span (locAt K 𝔮) (D.om' : Set V)) ⟨_, h1⟩
    (Submodule.subset_span (pow_mem D hx))
  have e : (⟨_, h1⟩ : locAt K 𝔮) • ((p : A) ^ R) • x = x := by
    change (algebraMap A K ((p : A) ^ R))⁻¹ • ((p : A) ^ R) • x = x
    rw [← algebraMap_smul K ((p : A) ^ R) x, smul_smul, inv_mul_cancel₀ h0, one_smul]
  rw [e] at h2
  exact h2
end PositivityTheory.Xgn.SequenceProjection
