-- Prove2me | solution 1 for PositivityTheory.HtPt.Ge.TwDer.rel_exists_open
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:49:30.244154+00:00
-- url     : https://prove2.me/submissions/618d3a6b-ba8e-4d77-aa80-2ccc26085350

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_28.hex_5c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeCanon
import Definitions.hex_c5.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderValueEval
import Definitions.hex_0d.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianAdicTorsionOneStatement
import Definitions.hex_ef.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumber
import Definitions.hex_8e.hex_5f.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValuationRingOfIntegers
import Theorems.hex_5f.hex_e3.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_one_left_eq
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_spec_alg_comp
import Theorems.hex_a6.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_spec_fst_comp
import Theorems.hex_56.hex_83.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_unit_j
import Theorems.hex_93.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_BT_Tan_zsec_surj
import Theorems.hex_e6.hex_40.Thm_P2M_GlobalTheory_CompanionTheory_Ar_BT_Tan_unit_i__f3465d9ec129
import Theorems.hex_fd.hex_6a.Thm_P2M_PositivityTheory_HtPt_Ge_Tan_unit_i__d04289062189
import Theorems.hex_65.hex_dd.Thm_PositivityTheory_HtPt_Ge_Tan_one_left_eq
import Theorems.hex_1c.hex_33.Thm_PositivityTheory_HtPt_Ge_Tan_spec_alg_comp
import Theorems.hex_e0.hex_85.Thm_PositivityTheory_HtPt_Ge_Tan_spec_fst_comp
import Theorems.hex_58.hex_ba.Thm_PositivityTheory_HtPt_Ge_Tan_unit_j
import Theorems.hex_80.hex_b2.Thm_PositivityTheory_HtPt_Ge_Tan_zsec_surj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge PositivityTheory.HtPt.Ge.TwDer
open GlobalTheory.CompanionTheory PositivityTheory.HtPt.Ge.Tan
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tan GlobalTheory.CompanionTheory.Ar.LieEx GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : QFGroup R T)
  {S : Scheme.{0}} {G : Over S} [GrpObj G] {x : Spec (CommRingCat.of R) ⟶ S} {N : ℕ} {i : Γ.G.left ⟶ G.left}
  {j : Γ.G.left ⟶ Spec (CommRingCat.of (Γ.btOrder ⊤))} (U : Γ.G.left.Opens)
  {V : Type} [AddCommGroup V] [Module R V] [Module Rᵐᵒᵖ V] [IsCentralScalar R V]
theorem solution (ht : Γ.IsTorsionAlong G x N i) (hj : Γ.IsEmb (Γ.btOrder ⊤) j)
    (hU : ∀ z, η[Γ.G].left z ∈ U) [IsOpenImmersion (U.ι ≫ j)]
    (ψ : omega (Γ.btOrder ⊤) →ₗ[R] V) :
    ∃ v : ob x V ⟶ G, zsec x ≫ v = 1 ∧ v ^ N = 1 ∧ TanRel Γ i j ψ v := by
  set f₀ := Spec.map (CommRingCat.ofHom (derRing (ev1 Γ) ψ).toRingHom) with hf₀
  have hr : Set.range f₀ ⊆ Set.range (U.ι ≫ j) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z', rfl⟩ := _root_.PositivityTheory.HtPt.Ge.Tan.zsec_surj (R := R) (V := V) z
    have e := _root_.PositivityTheory.HtPt.Ge.Tan.spec_fst_comp Γ ψ
    rw [← _root_.PositivityTheory.HtPt.Ge.Tan.unit_j Γ hj] at e
    have e2 : f₀ (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R V).toRingHom) z') = j (η[Γ.G].left z') := by
      exact congrArg (fun k : Spec (CommRingCat.of R) ⟶ _ => k z') e
    refine ⟨⟨_, hU z'⟩, ?_⟩
    exact e2.symm
  let y' := IsOpenImmersion.lift (U.ι ≫ j) f₀ hr
  have y'j : y' ≫ U.ι ≫ j = f₀ := IsOpenImmersion.lift_fac (U.ι ≫ j) f₀ hr
  let y := y' ≫ U.ι
  have yj : y ≫ j = f₀ := by simpa [y] using y'j
  have y1 : y ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (algebraMap R (TrivSqZeroExt R V))) := by
    rw [← hj.isOver, ← Category.assoc, yj]
    exact _root_.PositivityTheory.HtPt.Ge.Tan.spec_alg_comp Γ ψ
  let v : ob x V ⟶ G := Over.homMk (y ≫ i) (by
    change (y ≫ i) ≫ G.hom = _ ≫ x
    rw [Category.assoc, ht.isOver, ← Category.assoc, y1])
  refine ⟨v, ?_, ?_, y, y1, yj, rfl⟩
  · have rη : Set.range η[Γ.G].left ⊆ Set.range U.ι := by
      rintro _ ⟨z, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact hU z
    have hl := IsOpenImmersion.lift_fac U.ι η[Γ.G].left rη
    have e0 : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R V).toRingHom) ≫ y' =
        IsOpenImmersion.lift U.ι η[Γ.G].left rη := by
      rw [← cancel_mono (U.ι ≫ j), Category.assoc, y'j, ← Category.assoc (IsOpenImmersion.lift U.ι η[Γ.G].left rη), hl,
        _root_.PositivityTheory.HtPt.Ge.Tan.unit_j Γ hj]
      exact _root_.PositivityTheory.HtPt.Ge.Tan.spec_fst_comp Γ ψ
    have e1 : (zsec x : Over.mk x ⟶ ob x V).left ≫ y = η[Γ.G].left := by
      change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R V).toRingHom) ≫ y' ≫ U.ι = _
      rw [← Category.assoc, e0, hl]
    apply Over.OverMorphism.ext
    rw [_root_.PositivityTheory.HtPt.Ge.Tan.one_left_eq, Over.comp_left]
    change (zsec x : Over.mk x ⟶ ob x V).left ≫ y ≫ i = x ≫ _
    rw [← Category.assoc, e1, _root_.PositivityTheory.HtPt.Ge.Tan.unit_i' Γ ht]
  · exact (ht.kernel (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (TrivSqZeroExt R V))))) v).2
      ⟨Over.homMk y y1, rfl⟩
