-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.refinementRelativePushMap_const
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:24:18.881018+00:00
-- url     : https://prove2.me/submissions/3cec51db-a591-4201-8718-e487401cb995

import Mathlib
import Definitions.hex_8c.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKRefinementNormalizedIndependence
import Definitions.hex_19.hex_97.Def_WeilConjectures_PoincareDuality_TraceFKRefinementRelativePush
import Theorems.hex_86.hex_fe.Thm_WeilConjectures_PoincareDuality_TraceFK_normalizedRelativePull_augmentation
import Theorems.hex_c9.hex_1a.Thm_WeilConjectures_PoincareDuality_TraceFK_shriekCounit_mono

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.refinementRelativePushMap_const`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

theorem constSupportAug_mono {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j] (A : Ab.{1}) :
    Mono (constSupportAug j A) := by
  have := shriekCounit_mono j (const X A)
  unfold constSupportAug
  infer_instance

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem normalize_epi {C : Type*} [Category* C] {A B D E : C}
    (a : A ≅ B) (m : B ⟶ D) (n : D ⟶ E) (e : A ⟶ E)
    (h : a.hom ≫ m ≫ n = e) : m ≫ n = a.inv ≫ e :=
  (a.inv_hom_id_assoc (m ≫ n)).symm.trans (congrArg (a.inv ≫ ·) h)

theorem normalizedRelativePull_eq_reference {U P Q Y : Scheme.{0}} (j : U ⟶ P)
    (j' : U ⟶ Q) [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (A : Ab.{1}) :
    normalizedRelativePull j j' h p A = normalizedRefinementPull j j' h A := by
  have := constSupportAug_mono j A
  exact (cancel_mono (constSupportAug j A)).mp
    ((normalizedRelativePull_augmentation j j' h p A).trans
      (normalizedRelativePull_augmentation j j' h (𝟙 Q) A).symm)

set_option backward.isDefEq.respectTransparency.types false in

theorem refinementRelativePullMap_const_reference {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (A : Ab.{1}) :
    refinementRelativePullMap j j' h p (const Y A) ≫
      (shriek j).map (constIso (j ≫ (r ≫ p)) A).hom =
    (smallEtalePullback r).map ((shriek j').map (constIso (j' ≫ p) A).hom) ≫
      normalizedRefinementPull j j' h A := by
  let a := (smallEtalePullback r).mapIso ((shriek j').mapIso (constIso (j' ≫ p) A).symm)
  let e := refinementRelativePullMap j j' h p (const Y A)
  let b := (shriek j).map (constIso (j ≫ (r ≫ p)) A).hom
  let c := normalizedRefinementPull j j' h A
  have h₀ : a.hom ≫ e ≫ b = c := normalizedRelativePull_eq_reference j j' h p A
  exact normalize_epi a e b c h₀

end WeilConjectures.PoincareDuality.TraceFK
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat

namespace WeilConjectures.PoincareDuality.TraceFK

local notation "PB" => smallEtalePullback
local notation "PF" => smallEtalePushforward

variable {U P Q Y : Scheme.{0}} (j : U ⟶ P) (j' : U ⟶ Q)
    [IsOpenImmersion j] [IsOpenImmersion j'] {r : P ⟶ Q}
    (h : IsPullback (𝟙 U) j j' r) (p : Q ⟶ Y) (A : Ab.{1})

set_option backward.isDefEq.respectTransparency.types false in
private theorem relative_pull_const :
    refinementRelativePullMap j j' h p (const Y A) ≫
      (shriek j).map (constIso (j ≫ (r ≫ p)) A).hom =
    (PB r).map ((shriek j').map (constIso (j' ≫ p) A).hom) ≫
      normalizedRefinementPull j j' h A := by
  exact refinementRelativePullMap_const_reference j j' h p A

set_option backward.isDefEq.respectTransparency.types false in
private theorem relative_adjoint_const :
    let G₀ := (shriek j').obj ((PB (j' ≫ p)).obj (const Y A))
    let b := (smallEtalePullbackPushforwardAdjunction r).unit.app G₀ ≫
      (PF r).map (refinementRelativePullMap j j' h p (const Y A))
    b ≫ (PF r).map ((shriek j).map (constIso (j ≫ (r ≫ p)) A).hom) =
      (shriek j').map (constIso (j' ≫ p) A).hom ≫ normalizedRefinementSupportMap j j' h A := by
  intro G₀ b
  let R := PF r
  let L := PB r
  let η := (smallEtalePullbackPushforwardAdjunction r).unit
  let a := (shriek j).map (constIso (j ≫ (r ≫ p)) A).hom
  let a' := (shriek j').map (constIso (j' ≫ p) A).hom
  let e := refinementRelativePullMap j j' h p (const Y A)
  let e' := normalizedRefinementPull j j' h A
  have he : e ≫ a = L.map a' ≫ e' := relative_pull_const j j' h p A
  have hn : a' ≫ η.app ((shriek j').obj (const U A)) = η.app G₀ ≫ R.map (L.map a') :=
    η.naturality a'
  change (η.app G₀ ≫ R.map e) ≫ R.map a = a' ≫ η.app ((shriek j').obj (const U A)) ≫ R.map e'
  rw [Category.assoc, ← R.map_comp, he, R.map_comp, ← reassoc_of% hn]

set_option backward.isDefEq.respectTransparency.types false in

/-- The refinement comparison on constant sheaves -/
theorem _root_.solution :
    refinementRelativePushMap j j' h p (const Y A) ≫
      (PF (r ≫ p)).map ((shriek j).map (constIso (j ≫ (r ≫ p)) A).hom) =
    (PF p).map ((shriek j').map (constIso (j' ≫ p) A).hom) ≫
      (PF p).map (normalizedRefinementSupportMap j j' h A) ≫
      (smallEtalePushforwardComp r p).hom.app ((shriek j).obj (const U A)) := by
  let R := PF r
  let P₀ := PF p
  let C := (smallEtalePushforwardComp r p).hom
  let G := (shriek j).obj ((PB (j ≫ (r ≫ p))).obj (const Y A))
  let G₀ := (shriek j').obj ((PB (j' ≫ p)).obj (const Y A))
  let b := (smallEtalePullbackPushforwardAdjunction r).unit.app G₀ ≫
    R.map (refinementRelativePullMap j j' h p (const Y A))
  let a := (shriek j).map (constIso (j ≫ (r ≫ p)) A).hom
  let a' := (shriek j').map (constIso (j' ≫ p) A).hom
  let s := normalizedRefinementSupportMap j j' h A
  have hn : C.app G ≫ (PF (r ≫ p)).map a =
      P₀.map (R.map a) ≫ C.app ((shriek j).obj (const U A)) := (C.naturality a).symm
  have hb : b ≫ R.map a = a' ≫ s := relative_adjoint_const j j' h p A
  change (P₀.map b ≫ C.app G) ≫ (PF (r ≫ p)).map a =
    P₀.map a' ≫ P₀.map s ≫ C.app ((shriek j).obj (const U A))
  rw [Category.assoc, hn, ← P₀.map_comp_assoc, hb, P₀.map_comp, Category.assoc]

end WeilConjectures.PoincareDuality.TraceFK
end

end
