-- Prove2me | Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T08:26:46.764416+00:00
-- url     : https://prove2.me/theorems/2f4d851b-f46b-53ac-8f8d-443dab951fd3
-- title:
--   Exists Countable Model
-- statement:
--   Definitions and structural lemmas for Exists Countable Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsCountableModel.lean

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_3a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableClosed
import Definitions.hex_bb.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CompRel
import Definitions.hex_4b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValuesStatement
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesOverSubfieldStatement
import Definitions.hex_d8.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionPairDescentAlgClosedSubfieldStatement
import Definitions.hex_4a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullbackStatement
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_7b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAddInjective
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_df.hex_31.Thm_GlobalTheory_HomCalc_comp_rel
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
namespace GlobalTheory.FieldPull
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull GlobalTheory.TorusExt GlobalTheory.QkPullEquiv
attribute [local instance] gtGroup
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
section Exact
variable {R R' R'' F F' F'' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [CommRing R''] [IsDomain R'']
  [Field F] [Field F'] [Field F''] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F']
  [Algebra (FractionRing R'') F'']
def Exact (f : F →+* F') (A : ArcF D R F) (A' : ArcF D R' F') : Prop :=
  ∃ I : NumD.Hom f A.N A'.N, f A.ρ = A'.ρ ∧ (∀ n, 0 < n → f (A.I.ζ n) = A'.I.ζ n) ∧
    (∀ a y, I.e (A.act a y) = A'.act a (I.e y)) ∧
    ∀ n a, 0 < n → (A'.q n a).1.1.toAdd = I.e (A.q n a).1.1.toAdd ∧ I.Rel (A.q n a).1.2 (A'.q n a).1.2
theorem Exact.comp {f : F →+* F'} {g : F' →+* F''} {A : ArcF D R F} {A' : ArcF D R' F'} {A'' : ArcF D R'' F''}
    (h : Exact f A A') (h' : Exact g A' A'') : Exact (g.comp f) A A'' := by
  obtain ⟨I, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨I', k₁, k₂, k₃, k₄⟩ := h'
  exact ⟨HomCalc.comp I I', (congrArg g h₁).trans k₁, fun n hn => (congrArg g (h₂ n hn)).trans (k₂ n hn),
    fun a y => (congrArg I'.e (h₃ a y)).trans (k₃ a _), fun n a hn =>
      ⟨(k₄ n a hn).1.trans (congrArg I'.e (h₄ n a hn).1), HomCalc.comp_rel (h₄ n a hn).2 (k₄ n a hn).2⟩⟩
end Exact
section Pull
variable {R K F : Type} [CommRing R] [IsDomain R] [Field K] [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing K) F] {φ : R →+* K}
end Pull
end GlobalTheory.FieldPull
end


