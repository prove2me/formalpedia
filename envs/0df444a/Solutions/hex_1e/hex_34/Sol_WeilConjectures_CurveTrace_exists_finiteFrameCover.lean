-- Prove2me | solution 1 for WeilConjectures.CurveTrace.exists_finiteFrameCover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:29.690789+00:00
-- url     : https://prove2.me/submissions/dfdfc495-21b7-40db-a9ad-bb81e4bc8442

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Module.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_1a.hex_47.Def_WeilConjectures_CurveTrace_LccCover
import Definitions.hex_8a.hex_1d.Def_WeilConjectures_CurveTrace_LccFrameTorsor
import Definitions.hex_82.hex_f3.Def_WeilConjectures_CurveTrace_LccTrivializationHeavy
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk
import Definitions.hex_cb.hex_c1.Def_WeilConjectures_Etale_LocallyConstantFunctions
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_e4.hex_e2.Def_WeilConjectures_Etale_TorsorSpec
import Definitions.hex_fa.hex_fc.Def_WeilConjectures_TraceFormula_FiniteEtaleTrivialization
import Definitions.hex_91.hex_a8.Def_WeilConjectures_TraceFormula_FinitenessCoverAffineRepr
import Definitions.hex_a8.hex_0e.Def_WeilConjectures_TraceFormula_FinitenessCoverConv
import Definitions.hex_a7.hex_73.Def_WeilConjectures_TraceFormula_FinitenessCoverFrame
import Definitions.hex_d7.hex_66.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy1
import Definitions.hex_46.hex_42.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy2
import Definitions.hex_da.hex_27.Def_WeilConjectures_TraceFormula_FinitenessCoverGlueHeavy
import Definitions.hex_7c.hex_ca.Def_WeilConjectures_TraceFormula_FinitenessCoverIsom
import Definitions.hex_af.hex_43.Def_WeilConjectures_TraceFormula_FinitenessCoverRel
import Theorems.hex_b1.hex_75.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frame_of_iso
import Theorems.hex_a1.hex_4e.Thm_WeilConjectures_TraceFormula_Finiteness_zG_injective
import Theorems.hex_7a.hex_8c.Thm_WeilConjectures_TraceFormula_Finiteness_zG_surjective
set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor
  WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
  [Finite M₀] (hL : WeilConjectures.TraceFormula.Finiteness.LocFramed L M₀)

include hL in

theorem _root_.WeilConjectures.TraceFormula.Finiteness.relRepr_global : Nonempty (WeilConjectures.TraceFormula.Finiteness.RelRepr L M₀ (WeilConjectures.Etale.topEtale X)) :=
  ⟨⟨WeilConjectures.TraceFormula.Finiteness.PG hL, WeilConjectures.Etale.Torsor.toTop _, WeilConjectures.TraceFormula.Finiteness.zG hL, WeilConjectures.TraceFormula.Finiteness.isFrame_zG hL, fun t₁ t₂ _ h ↦ WeilConjectures.TraceFormula.Finiteness.zG_injective hL t₁ t₂ h,
    fun w f hf ↦ by
      obtain ⟨t, ht⟩ := WeilConjectures.TraceFormula.Finiteness.zG_surjective hL f hf
      exact ⟨t, WeilConjectures.Etale.Torsor.toTop_unique _ _, ht⟩,
    (inferInstance : IsFinite (WeilConjectures.TraceFormula.Finiteness.pG hL))⟩⟩

end WeilConjectures.TraceFormula.Finiteness

end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor
  WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false

set_option backward.isDefEq.respectTransparency false

set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}


lemma _root_.WeilConjectures.TraceFormula.Finiteness.exists_frame_of_pullbackIso {M₀ : Type u} [AddCommGroup M₀] {M : Ab.{u + 1}}
    (eM : M ≅ WeilConjectures.TraceFormula.Finiteness.abOf M₀) {W : Scheme.{u}} (w : W ⟶ X) [AlgebraicGeometry.Etale w]
    (ψ : (FiniteFields.Etale.smallEtalePullback w).obj L ≅ WeilConjectures.TraceFormula.Finiteness.cst W M) :
    ∃ f : M₀ →+ WeilConjectures.TraceFormula.Finiteness.Γs L (Scheme.Etale.mk w), WeilConjectures.TraceFormula.Finiteness.IsFrame f :=
  WeilConjectures.TraceFormula.Finiteness.exists_frame_of_iso (Scheme.Etale.mk w)
    ((WeilConjectures.Etale.restrIsoPullback w).app L ≪≫ ψ ≪≫ (constantSheaf _ _).mapIso eM ≪≫ WeilConjectures.Etale.LocConstU.constIsoLC _)

end WeilConjectures.TraceFormula.Finiteness

end

end

section

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite

open WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

open WeilConjectures.Etale.Torsor

open WeilConjectures.Etale.LocConstU

namespace WeilConjectures.CurveTrace.FrameCover

universe u

variable {X : Scheme.{u}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type u} [AddCommGroup M] [Finite M] {U : X.Etale}

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable (R : WeilConjectures.TraceFormula.Finiteness.RelRepr L M U) {W : X.Etale} (t : W ⟶ R.P)

end WeilConjectures.CurveTrace.FrameCover

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace FiniteFrameCover

variable {X : Scheme.{0}} {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X}
  {M : Type} [AddCommGroup M]

variable [Finite M]


theorem _root_.WeilConjectures.CurveTrace.FiniteFrameCover.nonempty_of_locFramed (h : WeilConjectures.TraceFormula.Finiteness.LocFramed L M) : Nonempty (WeilConjectures.CurveTrace.FiniteFrameCover L M) := by
  obtain ⟨R⟩ := WeilConjectures.TraceFormula.Finiteness.relRepr_global h
  refine ⟨⟨R, ⟨?_⟩⟩⟩
  intro x
  obtain ⟨W, f, hf, w, hw⟩ := h x
  obtain ⟨t, -, -⟩ := R.surj (WeilConjectures.Etale.Torsor.toTop W) f hf
  refine ⟨t.left w, ?_⟩
  exact (congrArg (fun k : W.left ⟶ X ↦ k w) (MorphismProperty.Over.w t)).trans hw

end FiniteFrameCover

theorem _root_.solution {X : Scheme.{0}} [IsNoetherian X] [ConnectedSpace X]
    {L : FiniteFields.Etale.SmallEtaleAbelianSheaf X} (hL : FiniteFields.Etale.IsFiniteLocallyConstant L) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Finite M), Nonempty (WeilConjectures.CurveTrace.FiniteFrameCover L M) := by
  let t := WeilConjectures.CurveTrace.TrivializingCover.chooseOfLcc hL
  have : Finite (ToType t.M) := t.finiteM
  obtain ⟨M, hM, hfin, ⟨eM⟩⟩ := WeilConjectures.TraceFormula.Finiteness.exists_small_model t.M
  let := hM
  have := hfin
  have : AlgebraicGeometry.Etale t.π := t.etale
  obtain ⟨f, hf⟩ := WeilConjectures.TraceFormula.Finiteness.exists_frame_of_pullbackIso eM t.π t.iso
  refine ⟨M, hM, hfin, WeilConjectures.CurveTrace.FiniteFrameCover.nonempty_of_locFramed ?_⟩
  intro x
  obtain ⟨y, hy⟩ := t.surjective.surj x
  exact ⟨Scheme.Etale.mk t.π, f, hf, y, hy⟩

end WeilConjectures.CurveTrace

end

end
