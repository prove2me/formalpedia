-- Prove2me | Definitions.hex_69.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientExact
-- name    : WeilConjectures_CurveTrace_PerfectGodementQuotientExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T15:41:15.243054+00:00
-- url     : https://prove2.me/theorems/69ace19e-473e-5a57-b64c-1754e62f017d
-- title:
--   Exactness of the cokernel-normalized Godement quotient
-- statement:
--   Let $X$ be a scheme, $G$ the Godement step functor on abelian sheaves on the small étale site of $X$ (the product of the skyscraper sheaves of the stalks at all geometric points), $\eta:\mathrm{id}\to G$ its unit and $Q=\operatorname{coker}\eta$ the Godement quotient.
--
--   - $G$ preserves finite limits.
--   - For a short complex $S$, the unit and the projection $G\to Q$, applied termwise, give morphisms of short complexes $S\to G(S)\to Q(S)$; the second is, termwise, a cokernel of the first.
--   - For a short exact $S$, these data form a snake lemma input with rows $\ker(S\to G(S))$, $S$, $G(S)$, $Q(S)$.
--
--   The snake lemma applied to this input shows that $Q$ preserves short exact sequences.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_96.hex_46.Def_WeilConjectures_CurveTrace_PerfectGodementFamily
import Definitions.hex_f0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyExact
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
import Definitions.hex_80.hex_57.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientColimits
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exactness of the cokernel-normalized Godement quotient -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0})

/-- The Godement step functor preserves finite limits, as the composite of the fibre functor and the skyscraper functor. Registered as an instance. -/
instance step_preservesFiniteLimits : PreservesFiniteLimits (step X) := by
  change PreservesFiniteLimits (fibres X ⋙ familySkyscrapers X)
  exact comp_preservesFiniteLimits _ _

variable (S : ShortComplex (SmallEtaleAbelianSheaf X))

/-- The Godement unit, applied termwise to a short complex `S`, as a morphism of short complexes `S ⟶ S.map (step X)`. -/
def unitShortComplex : S ⟶ S.map (step X) where
  τ₁ := (unit X).app S.X₁
  τ₂ := (unit X).app S.X₂
  τ₃ := (unit X).app S.X₃
  comm₁₂ := ((unit X).naturality S.f).symm
  comm₂₃ := ((unit X).naturality S.g).symm

/-- The projection from the Godement step onto the Godement quotient, applied termwise to a short complex `S`. -/
def projectionShortComplex : S.map (step X) ⟶ S.map (quotient X) where
  τ₁ := (quotientProjection X).app S.X₁
  τ₂ := (quotientProjection X).app S.X₂
  τ₃ := (quotientProjection X).app S.X₃
  comm₁₂ := ((quotientProjection X).naturality S.f).symm
  comm₂₃ := ((quotientProjection X).naturality S.g).symm

theorem unit_projection_ShortComplex : unitShortComplex X S ≫ projectionShortComplex X S = 0 := by
  apply ShortComplex.hom_ext
  · exact cokernel.condition ((unit X).app S.X₁)
  · exact cokernel.condition ((unit X).app S.X₂)
  · exact cokernel.condition ((unit X).app S.X₃)

/-- The pointwise cokernel row is literally the existing quotient functor. -/
def projectionShortComplex_isColimit :
    IsColimit (CokernelCofork.ofπ (projectionShortComplex X S) (unit_projection_ShortComplex X S)) := by
  apply ShortComplex.isColimitOfIsColimitπ
  · exact (CokernelCofork.isColimitMapCoconeEquiv _ (ShortComplex.π₁ : _ ⥤ SmallEtaleAbelianSheaf X)).2
      (cokernelIsCokernel ((unit X).app S.X₁))
  · exact (CokernelCofork.isColimitMapCoconeEquiv _ (ShortComplex.π₂ : _ ⥤ SmallEtaleAbelianSheaf X)).2
      (cokernelIsCokernel ((unit X).app S.X₂))
  · exact (CokernelCofork.isColimitMapCoconeEquiv _ (ShortComplex.π₃ : _ ⥤ SmallEtaleAbelianSheaf X)).2
      (cokernelIsCokernel ((unit X).app S.X₃))

variable (hS : S.ShortExact)

/-- The snake lemma input attached to a short exact sequence `S`: its rows are the kernel of the termwise unit, `S`, its Godement step and its Godement quotient. -/
def quotientSnakeInput : ShortComplex.SnakeInput (SmallEtaleAbelianSheaf X) where
  L₀ := kernel (unitShortComplex X S)
  L₁ := S
  L₂ := S.map (step X)
  L₃ := S.map (quotient X)
  v₀₁ := kernel.ι (unitShortComplex X S)
  v₁₂ := unitShortComplex X S
  v₂₃ := projectionShortComplex X S
  w₀₂ := kernel.condition _
  w₁₃ := unit_projection_ShortComplex X S
  h₀ := kernelIsKernel _
  h₃ := projectionShortComplex_isColimit X S
  L₁_exact := hS.exact
  epi_L₁_g := hS.epi_g
  L₂_exact := (hS.map_of_exact (step X)).exact
  mono_L₂_f := (hS.map_of_exact (step X)).mono_f

end WeilConjectures.CurveTrace.Godement


