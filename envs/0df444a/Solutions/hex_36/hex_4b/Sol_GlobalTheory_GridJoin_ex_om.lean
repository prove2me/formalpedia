-- Prove2me | solution 1 for GlobalTheory.GridJoin.ex_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:25:33.796168+00:00
-- url     : https://prove2.me/submissions/524ec1af-e0c5-411d-9fad-2774b1b77ac9

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
section Move
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
private theorem isThetaFunO_reLat_reLat_eq {S U : HSp D} (L : Submodule (𝓞 D.host.E) S.V) (h1 : Submodule.IsLattice D.host.E L)
    (h2 : Formalism.HermitianLatticesTheory.IsUnimodular S.hT L) (L' : Submodule (𝓞 D.host.E) U.V) (h1' : Submodule.IsLattice D.host.E L')
    (h2' : Formalism.HermitianLatticesTheory.IsUnimodular U.hT L') :
    IsThetaFunO ψ (reLat S L h1 h2) (reLat U L' h1' h2') = IsThetaFunO ψ S U :=
  funext fun _ => propext ⟨fun h => { h with }, fun h => { h with }⟩
end Move
end GlobalTheory.GridJoin
namespace GlobalTheory.GridJoin
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts}
end GlobalTheory.GridJoin
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
open GlobalTheory.ChiGrid GlobalTheory.VolRatioCompare
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts}
variable {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
namespace GlobalTheory.GridJoin
theorem _root_.solution {S S' U U' : HSp D} (h : SameSp S S') (h' : SameSp U U')
    (ω : GA D S × GA D U →* Module.End ℂ (WO S U → ℂ)) : ∃ ω' : GA D S' × GA D U' →* Module.End ℂ (WO S' U' → ℂ),
      HEq ω' ω ∧ ∀ χ χ', IsWeilDatumO ψ S U χ χ' ω → IsWeilDatumO ψ S' U' χ χ' ω' := by
  obtain ⟨L, h1, h2, rfl⟩ := h
  obtain ⟨L', h1', h2', rfl⟩ := h'
  have hE := isThetaFunO_reLat_reLat_eq (ψ := ψ) L h1 h2 L' h1' h2'
  refine ⟨ω, HEq.rfl, fun _ _ hω => ?_⟩
  cases hω
  constructor <;> (try rw [hE]) <;> assumption
end GlobalTheory.GridJoin
