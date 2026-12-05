-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.supportCounitTransport
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:08.32477+00:00
-- url     : https://prove2.me/submissions/a9f3323a-1561-4473-a0fb-a9ff0a65a977

import Mathlib
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase
import Theorems.hex_0e.hex_be.Thm_WeilConjectures_Etale_TraceFlat_shriekCartesian_counit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.supportCounitTransport`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

namespace WeilConjectures.Etale.TraceFlat

local notation "PB" => smallEtalePullback
local notation "C" => smallEtalePullbackComp

private theorem transportCounit {A B D : Type*} [Category* A] [Category* B] [Category* D]
    (I : A ⥤ D) (J : B ⥤ D) {x y z : A} {a b c e : B} {W : D}
    {f : x ⟶ y} {ε : y ⟶ z} {ε₀ : J.obj c ⟶ I.obj z} {ε' : J.obj e ⟶ W}
    {k₀ : I.obj x ⟶ J.obj a} {k₁ : I.obj y ⟶ J.obj b} {q : I.obj z ⟶ W}
    {p : a ⟶ b} {β : b ⟶ c} {r : c ⟶ e}
    (hc : k₁ ≫ J.map β ≫ ε₀ = I.map ε)
    (hn : I.map f ≫ k₁ = k₀ ≫ J.map p)
    (he : ε₀ ≫ q = J.map r ≫ ε') :
    I.map (f ≫ ε) ≫ q = k₀ ≫ J.map (p ≫ β ≫ r) ≫ ε' := by
  rw [I.map_comp, Category.assoc, ← hc]
  simp only [Category.assoc]
  rw [reassoc_of% hn, he, ← J.map_comp_assoc, ← J.map_comp_assoc,
    Category.assoc p]

variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
  (F : SmallEtaleAbelianSheaf Y)

set_option backward.isDefEq.respectTransparency.types false in

/-- Transport of the forget-support counit along cartesian squares -/
theorem _root_.solution :
    (PB i).map ((shriek j).map ((C j p).hom.app F ≫
        (restrIsoPullback j).inv.app ((PB p).obj F)) ≫
        (shriekAdj j).counit.app ((PB p).obj F)) ≫
      (sqPullIso p v p' i hP.w.symm).hom.app F =
    (shriekCartesianIso j i u j' hJ).hom.app ((PB (j ≫ p)).obj F) ≫
      (shriek j').map (
        (PB u).map ((C j p).hom.app F ≫ (restrIsoPullback j).inv.app ((PB p).obj F)) ≫
        (restrCartesianMate j i u j' hJ).app ((PB p).obj F) ≫
        (restr j').map ((sqPullIso p v p' i hP.w.symm).hom.app F)) ≫
      (shriekAdj j').counit.app ((PB p').obj ((PB v).obj F)) := by
  let G := (PB p).obj F
  let F' := (PB v).obj F
  let G' := (PB p').obj F'
  let J := shriek j
  let J' := shriek j'
  let I := PB i
  let U₀ := PB u
  let k := (shriekCartesianIso j i u j' hJ).hom
  let β := (restrCartesianMate j i u j' hJ).app G
  let e : I.obj G ⟶ G' := (sqPullIso p v p' i hP.w.symm).hom.app F
  let a := (C j p).hom.app F ≫ (restrIsoPullback j).inv.app G
  let ε := (shriekAdj j).counit.app G
  let ε₀ := (shriekAdj j').counit.app (I.obj G)
  let ε' := (shriekAdj j').counit.app G'
  have hc : k.app ((restr j).obj G) ≫ J'.map β ≫ ε₀ = I.map ε :=
    shriekCartesian_counit j i u j' hJ G
  have hn : I.map (J.map a) ≫ k.app ((restr j).obj G) =
      k.app ((PB (j ≫ p)).obj F) ≫ J'.map (U₀.map a) := k.naturality a
  have he : ε₀ ≫ e = J'.map ((restr j').map e) ≫ ε' :=
    ((shriekAdj j').counit.naturality e).symm
  exact transportCounit I J' (f := J.map a) (ε := ε) (ε₀ := ε₀) (ε' := ε')
    (q := e) (p := U₀.map a) (β := β) (r := (restr j').map e) hc hn he

end WeilConjectures.Etale.TraceFlat
end

end
