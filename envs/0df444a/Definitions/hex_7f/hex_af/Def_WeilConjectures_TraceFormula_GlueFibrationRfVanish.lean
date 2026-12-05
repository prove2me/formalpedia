-- Prove2me | Definitions.hex_7f.hex_af.Def_WeilConjectures_TraceFormula_GlueFibrationRfVanish
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfVanish
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:39:09.812161+00:00
-- url     : https://prove2.me/theorems/7faf35cc-6bc7-5cdf-a823-35db6bce1fe2
-- title:
--   Vanishing over a closed subset for derived pushforwards
-- statement:
--   For $g:X\to Y$ and a closed $i_Z:Z\to Y$:
--   - `VanishOver g iZ G`: $G$ is torsion and its stalks over $g^{-1}(Z)$ vanish.
--   - `GoodV g iZ K`: all stalks over $Z$ of $H^q(Rg_*K)$ vanish; stable under isomorphism, shifts and distinguished triangles, and checked on single objects (`GoodV.single`, `GoodV.of_single`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_63.hex_5d.Def_WeilConjectures_TraceFormula_GlueCtfLineFibre
import Definitions.hex_03.hex_2a.Def_WeilConjectures_TraceFormula_GlueCtfLineTorPrelude
import Definitions.hex_6a.hex_13.Def_WeilConjectures_TraceFormula_GlueFibrationRfBC
import Definitions.hex_a8.hex_99.Def_WeilConjectures_TraceFormula_GlueFibrationRfCompExact
import Definitions.hex_12.hex_57.Def_WeilConjectures_TraceFormula_GlueProjective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing over a closed subset for derived pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open FiniteFields.Etale Opposite Abelian ZeroObject
open WeilConjectures.Etale

namespace WeilConjectures.TraceFormula.Glue

open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.TraceFormula.Additivity WeilConjectures.TraceFormula.Proj
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance sheafFiber_additive_RfV {T : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ T) : ((Scheme.pointSmallEtale x).sheafFiber (A := Ab.{1})).Additive :=
  Functor.additive_of_preserves_binary_products _

section Ab

variable {X Y Z : Scheme.{0}} (g : X ⟶ Y) (iZ : Z ⟶ Y)

/-- `G` is torsion and its geometric stalks over `Z` vanish. -/
def VanishOver (G : SmallEtaleAbelianSheaf X) : Prop :=
  (∃ m : ℕ, 0 < m ∧ m • 𝟙 G = 0) ∧
    ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X), g (x default) ∈ Set.range iZ →
      IsZero ((Scheme.pointSmallEtale x).sheafFiber (A := Ab.{1}).obj G)

variable {g iZ}

theorem VanishOver.of_iso {G G' : SmallEtaleAbelianSheaf X} (e : G ≅ G') (h : VanishOver g iZ G) :
    VanishOver g iZ G' := by
  obtain ⟨⟨m, hm, hG⟩, h0⟩ := h
  refine ⟨⟨m, hm, ?_⟩, fun Ω _ _ x hx ↦
    (h0 Ω x hx).of_iso ((Scheme.pointSmallEtale x).sheafFiber.mapIso e).symm⟩
  have : m • 𝟙 G' = e.inv ≫ (m • 𝟙 G) ≫ e.hom := by simp
  rw [this, hG]
  simp

theorem VanishOver.of_isZero {G : SmallEtaleAbelianSheaf X} (h : IsZero G) : VanishOver g iZ G :=
  ⟨⟨1, one_pos, h.eq_of_src _ _⟩, fun _ _ _ x _ ↦ Functor.map_isZero _ h⟩

variable (g iZ) in

/-- The stalks over `Z` of all cohomology sheaves of `Rg_* K` vanish. -/
def GoodV (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) : Prop :=
  ∀ (q : ℤ) (Ω : Type) [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z),
    IsZero ((Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber (A := Ab.{1}).obj
      ((DerivedCategory.Plus.homologyFunctor _ q).obj ((Proj.derivedPush g).obj K)))

theorem GoodV.of_iso {K K' : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)} (e : K ≅ K')
    (h : GoodV g iZ K) : GoodV g iZ K' := fun q Ω _ _ z ↦
  (h q Ω z).of_iso ((Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber.mapIso
    ((DerivedCategory.Plus.homologyFunctor _ q).mapIso ((Proj.derivedPush g).mapIso e))).symm

theorem GoodV.of_triangle (T : Triangle (DerivedCategory.Plus (SmallEtaleAbelianSheaf X)))
    (hT : T ∈ distTriang _) (h₁ : GoodV g iZ T.obj₁) (h₃ : GoodV g iZ T.obj₃) :
    GoodV g iZ T.obj₂ := by
  let T' := (Additivity.rfMapTriangle (smallEtalePushforward g)).obj T
  have hT' : T' ∈ distTriang _ :=
    Additivity.rfMapTriangle_distinguished (smallEtalePushforward g) T hT
  let H := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf Y) 0
  intro q Ω _ _ z
  exact ((H.homologySequence_exact₂ T' hT' q).map
    (Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber).isZero_X₂
      ((h₁ q Ω z).eq_of_src _ _) ((h₃ q Ω z).eq_of_tgt _ _)

theorem GoodV.shift {K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)} (h : GoodV g iZ K) :
    GoodV g iZ (K⟦(1 : ℤ)⟧) := fun q Ω _ _ z ↦
  (h (q + 1) Ω z).of_iso ((Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber.mapIso
    (homologyRfShiftIso (smallEtalePushforward g) K q))

theorem GoodV.unshift {K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)}
    (h : GoodV g iZ (K⟦(1 : ℤ)⟧)) : GoodV g iZ K := fun q Ω _ _ z ↦ by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  exact (h p Ω z).of_iso ((Scheme.pointSmallEtale (z ≫ iZ)).sheafFiber.mapIso
    (homologyRfShiftIso (smallEtalePushforward g) K p)).symm

theorem GoodV.single (h0 : ∀ G, VanishOver g iZ G →
      GoodV g iZ ((DerivedCategory.Plus.singleFunctor _ 0).obj G))
    (G : SmallEtaleAbelianSheaf X) (hG : VanishOver g iZ G) (a : ℤ) :
    GoodV g iZ ((DerivedCategory.Plus.singleFunctor _ a).obj G) := by
  induction a using Int.induction_on with
  | zero => exact h0 G hG
  | succ i hi => exact (hi.of_iso (singleShiftIso' G i (i + 1) rfl)).unshift
  | pred i hi => exact hi.shift.of_iso (singleShiftIso' G (-(i : ℤ) - 1) (-(i : ℤ)) (by ring)).symm

theorem GoodV.of_single (h0 : ∀ G, VanishOver g iZ G →
      GoodV g iZ ((DerivedCategory.Plus.singleFunctor _ 0).obj G))
    (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (a : ℤ) [K.IsGE a] [K.IsLE a]
    (hK : VanishOver g iZ ((DerivedCategory.Plus.homologyFunctor _ a).obj K)) : GoodV g iZ K := by
  obtain ⟨G, ⟨e⟩⟩ :=
    DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE (DerivedCategory.Plus.ι.obj K) a
  have hG : VanishOver g iZ G := VanishOver.of_iso ((DerivedCategory.homologyFunctor _ a).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ a).app G) hK
  exact (GoodV.single h0 G hG a).of_iso (DerivedCategory.Plus.ι.preimageIso
    (e ≪≫ ((DerivedCategory.Plus.singleFunctorιIso _ a).app G).symm)).symm

end Ab

section Lambda

variable (n : ℕ) [NeZero n]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

omit [NeZero n] in

theorem isZero_of_isZero_forget {X : Scheme.{0}} {F : Sheaves X n}
    (h : IsZero ((forgetFunctor X n).obj F)) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  apply (forgetFunctor X n).map_injective
  rw [CategoryTheory.Functor.map_id, Functor.map_zero]
  exact h.eq_of_src _ _

end Lambda

end WeilConjectures.TraceFormula.Glue


