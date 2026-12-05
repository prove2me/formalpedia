-- Prove2me | Definitions.hex_2a.hex_03.Def_WeilConjectures_Etale_ConstructibleGenerators
-- name    : WeilConjectures_Etale_ConstructibleGenerators
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:23.526449+00:00
-- url     : https://prove2.me/theorems/2a03372f-8d10-5c11-b29a-0c711ef865b3
-- title:
--   Stalks, cokernels and germs of generating sections
-- statement:
--   For abelian sheaves on $X_{ét}$ and a geometric point $s$ with separably closed field: the stalk of $f:C\to G$ is surjective iff the stalk of its cokernel vanishes; `InjOver 0 x` for $Q\to 0$ means the stalks of $Q$ over $x$ vanish; every $N$-torsion stalk element of $G$ is the germ of a section of some generating datum (`exists_gen_germ`).
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_fb.hex_c9.Def_WeilConjectures_Etale_LocallyConstantStalk
import Definitions.hex_6e.hex_83.Def_WeilConjectures_Etale_NoetherianInductionPrimes
import Definitions.hex_2e.hex_e3.Def_WeilConjectures_Etale_SheafifiedColimitSections
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_d3.hex_41.Def_WeilConjectures_Etale_StalkInjectivitySpread
import Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks, cokernels and germs of generating sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
open scoped ZeroObject

namespace WeilConjectures.Etale.Embed

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

local instance hasFiniteBiproducts_sheaf'' (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

variable {X : Scheme.{u}}

lemma epi_stk_map_iff {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    {C G : SmallEtaleAbelianSheaf X} (f : C ⟶ G) :
    Epi ((stk s).map f) ↔ IsZero ((stk s).obj (cokernel f)) := by
  rw [Preadditive.epi_iff_isZero_cokernel]
  exact ⟨fun h ↦ h.of_iso (PreservesCokernel.iso (stk s) f),
    fun h ↦ h.of_iso (PreservesCokernel.iso (stk s) f).symm⟩

lemma injOver_zero_iff {Q : SmallEtaleAbelianSheaf X} {x : X} :
    InjOver (0 : Q ⟶ 0) x ↔ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
      s default = x → IsZero ((stk s).obj Q) := by
  constructor
  · intro h Ω _ _ s hs
    have := h Ω s hs
    rw [Functor.map_zero] at this
    exact IsZero.of_mono_zero ((stk s).obj Q) ((stk s).obj 0)
  · intro h Ω _ _ s hs
    exact (h Ω s hs).mono _

lemma exists_gen_germ {G : SmallEtaleAbelianSheaf X} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ X) (z : ToType ((stk s).obj G)) {N : ℕ} (hN : 0 < N) (hz : N • z = 0) :
    ∃ (a : Gen G) (v : (Scheme.pointSmallEtale s).fiber.obj a.V),
      (Scheme.pointSmallEtale s).toPresheafFiber a.V v G.obj a.s = z := by
  obtain ⟨V, v, k, rfl⟩ := (Scheme.pointSmallEtale s).toPresheafFiber_jointly_surjective z
  have h0 : (Scheme.pointSmallEtale s).toPresheafFiber V v G.obj (N • k) =
      (Scheme.pointSmallEtale s).toPresheafFiber V v G.obj 0 := by
    rw [map_nsmul, map_zero]
    exact hz
  obtain ⟨Y, f, y, hy, hk⟩ := ((Scheme.pointSmallEtale s).toPresheafFiber_eq_iff' _ _ _ _).1 h0
  let k₁ : ToType (G.obj.obj (op Y)) := G.obj.map f.op k
  have hk₁ : N • k₁ = 0 := by
    change N • G.obj.map f.op k = 0
    rw [← map_nsmul, hk, map_zero]
  obtain ⟨_, ⟨O, hO, rfl⟩, hpO, -⟩ :=
    Y.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (fibPtOf s y)) isOpen_univ
  let O' : Y.left.Opens := O
  have hrange : Set.range y.left ⊆ (O' : Set Y.left) := by
    rintro _ ⟨a, rfl⟩
    change Spec (.of Ω) at a
    have ha : a = default := Subsingleton.elim _ _
    subst ha
    exact hpO
  let l : Spec (.of Ω) ⟶ O'.toScheme := IsOpenImmersion.lift O'.ι y.left (by
    rw [Scheme.Opens.range_ι]
    exact hrange)
  have hl : l ≫ O'.ι = y.left := IsOpenImmersion.lift_fac _ _ _
  let y' : (Scheme.pointSmallEtale s).fiber.obj (LocConstU.openObj O') :=
    Over.homMk l (by
      change l ≫ O'.ι ≫ Y.hom = s
      rw [← Category.assoc, hl]
      exact Over.w y)
  have hy' : (Scheme.pointSmallEtale s).fiber.map (LocConstU.openHom O') y' = y := by
    apply Over.OverMorphism.ext
    exact hl
  have : IsAffine O'.toScheme := hO
  let a : Gen G := ⟨LocConstU.openObj O', this, N, hN, G.obj.map (LocConstU.openHom O').op k₁, by
    rw [← map_nsmul, hk₁, map_zero]⟩
  refine ⟨a, y', ?_⟩
  change (Scheme.pointSmallEtale s).toPresheafFiber _ y' G.obj
    (G.obj.map (LocConstU.openHom O').op (G.obj.map f.op k)) = _
  rw [GrothendieckTopology.Point.toPresheafFiber_w_apply, hy',
    GrothendieckTopology.Point.toPresheafFiber_w_apply, hy]
  rfl

end WeilConjectures.Etale.Embed


