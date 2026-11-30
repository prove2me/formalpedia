-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.pullback_valuation_invariance_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:12:29.905957+00:00
-- url     : https://prove2.me/submissions/9054f65c-c57e-4627-8cd0-01bab0ae2be8

import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Theorems.hex_d6.hex_cd.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_vge_move__9676bf1b8a61
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing
section Move2
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {v : AddValuation F (WithTop ℚ)}
end Move2
end ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation
namespace ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing QForm
private theorem fwd_lemma (hG : PullGenStatement) (hQ : QAlStatement) :
    ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V), Irreducible ϖ →
    ∀ (D : DegData V (maximalIdeal V)) (Q : D.toPre.X → ℤ), IsQ D.toPre ϖ Q →
    ∀ (F : Type) [Field F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ)), ValOver ϖ F v →
    ∀ (O : Type) [CommRing O] [StarRing O] [Module O D.toPre.X] (oa : D.toPre.OAct O) (w0 : O),
      TraceFormTwistIso D.toPre oa w0 → ∀ (a : O) (N : ℕ),
      1 ≤ N → a * star a = (N : O) → star a * a = (N : O) →
      ∀ k : ℕ, 1 ≤ k → ∀ (s : Fam D.toPre F k) (s' : Fam D.toPre F (k * N)),
        PullAl D F oa a k N s s' → ∀ r : ℚ, NuGe D Q F v k s r → NuGe D Q F v (k * N) s' r := by
  intro V _ _ _ ϖ hϖ D Q hQD F _ _ v hv O _ _ _ oa w0 hw0 a N hN ha1 ha2 k hk s s' hpull r hs
  unfold NuGe at hs ⊢
  intro β
  obtain ⟨hrelAll, hzero⟩ := hpull
  by_cases hβ : ∃ χ, β = star a • χ
  · obtain ⟨χ, rfl⟩ := hβ
    obtain ⟨u, hu, hcorr, hrel⟩ := hrelAll χ
    obtain ⟨m, ψ, δ, eB, heB, hform, c, hc0, hc⟩ :=
      hG V ϖ hϖ D F v hv O oa w0 hw0 a N hN ha1 ha2 k hk χ u hu hcorr
    have hfst : (aF D F oa a).left ≫ (fst (TF (R := V) F) D.toPre.P.A).left =
        (fst (TF (R := V) F) D.toPre.P.A).left :=
      congrArg (fun φ => φ.left) (lift_fst (fst _ _) (DegPre.prB D.toPre F ≫ oa.onB.act a))
    have hh : (aF D F oa a).left ≫ (DegPre.prB D.toPre F).left =
        (DegPre.prB D.toPre F).left ≫ (oa.onB.act a).left :=
      congrArg (fun φ => φ.left) (lift_snd (fst _ _) (DegPre.prB D.toPre F ≫ oa.onB.act a))
    have hq0 : ((0 : ℚ) : WithTop ℚ) ≤ v c := by simpa using hc0
    have key := SectionScalarValuation.vge_move₂ hfst hh u hrel eB heB hform c hc (q := 0) hq0 (hs χ)
    have hQa := hQ V ϖ hϖ D Q hQD O oa a N ha1 ha2 χ
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    convert key using 1
    rw [hQa]
    push_cast
    field_simp
    try ring
  · push_neg at hβ
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun j => ?_⟩
    rw [hzero β hβ j]
    simp
end ReciprocityTheory.ChartRestriction.G.DVR
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor IsLocalRing QForm
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hR : PullReflStatement) (hG : PullGenStatement) (hQ : QAlStatement) : PullbackValuationInvariance := by
  intro V _ _ _ ϖ hϖ D Q hQD F _ _ v hv O _ _ _ oa w0 hw0 a N hN ha1 ha2 k hk s s' hpull r
  refine ⟨fwd_lemma hG hQ V ϖ hϖ D Q hQD F v hv O oa w0 hw0 a N hN ha1 ha2 k hk s s' hpull r, fun hs' => ?_⟩
  unfold NuGe at hs' ⊢
  intro χ
  have hQa := hQ V ϖ hϖ D Q hQD O oa a N ha1 ha2 χ
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := hs' (star a • χ)
  have heq : r + (Q (star a • χ) : ℚ) / ((k * N : ℕ) : ℚ) = r + (Q χ : ℚ) / (k : ℚ) := by
    rw [hQa]
    push_cast
    field_simp
    try ring
  rw [heq] at h1
  exact hR V ϖ hϖ D F v hv O oa a N hN ha1 ha2 k hk s s' hpull χ _ h1
end ReciprocityTheory.ChartRestriction.G.DVR
