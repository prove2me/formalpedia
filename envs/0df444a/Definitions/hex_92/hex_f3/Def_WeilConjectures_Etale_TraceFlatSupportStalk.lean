-- Prove2me | Definitions.hex_92.hex_f3.Def_WeilConjectures_Etale_TraceFlatSupportStalk
-- name    : WeilConjectures_Etale_TraceFlatSupportStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:55.349281+00:00
-- url     : https://prove2.me/theorems/92f3dcb3-0c66-5210-be65-708115af53b6
-- title:
--   Stalk components of a supported pushforward
-- statement:
--   Let $j:U\to P$ be an open immersion and $p:P\to Y$ finite (universe $0$); for an abelian sheaf $F$ on $Y_{ét}$ consider $j_!(p\circ j)^{*}F$ and the forget-support map $j_!(p\circ j)^{*}F\to p^{*}F$.
--   - Stalks of $j_!G$ vanish at geometric points outside $j(U)$.
--   - `forgetSupport j p`: the natural map $j_!(p\circ j)^{*}\to p^{*}$.
--   - `supportedStalkComponent j p s F t`: the component at a fibre point $t$ of the stalk of $p_*j_!(p\circ j)^{*}F$, with values in $F_s$; zero for $t$ outside $j(U)$.
--   - `supportedWeightedStalkTrace`: the weighted stalk trace of $p$ applied after forgetting support.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 6.2.4 and Proposition 6.2.5: trace for a weighted quasi-finite separated morphism; for $f$ finite with weights summing to $n$ over every geometric point, $F\to f_*f^*F\to F$ is multiplication by $n$, p. 272 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_3c.hex_71.Def_WeilConjectures_CurveTrace_PerfectFiniteStalkNaturality
import Definitions.hex_22.hex_f2.Def_WeilConjectures_Etale_TraceFlatNormalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalk components of a supported pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Stalk

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  {K : Type} [Field K] [IsSepClosed K]

set_option backward.isDefEq.respectTransparency.types false in

theorem isZero_shriekStalkOffOpen (t : Spec (.of K) ⟶ P)
    (ht : t default ∉ Set.range j) (G : SmallEtaleAbelianSheaf U) :
    IsZero ((Scheme.pointSmallEtale t).sheafFiber.obj ((shriek j).obj G)) := by
  letI : IsEmpty ↥(pullback j t) := ⟨fun x ↦ by
    have h := congrArg (fun m : pullback j t ⟶ P ↦ m x) (pullback.condition (f := j) (g := t))
    change j (pullback.fst j t x) = t (pullback.snd j t x) at h
    have hpt : pullback.snd j t x = default := Subsingleton.elim _ _
    rw [hpt] at h
    exact ht ⟨_, h⟩⟩
  let a : Spec (.of K) ⟶ Spec (.of K) := 𝟙 _
  have hz := (Scheme.pointSmallEtale a).sheafFiber.map_isZero (isZero_pullback_shriek j t G)
  have h := hz.of_iso ((sheafFiberPullbackIso t a).app ((shriek j).obj G))
  have ha : a ≫ t = t := Category.id_comp _
  exact ha ▸ h

end Stalk

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Y)

/-- The natural map `j_! (j ≫ p)^* ⟶ p^*`. -/
def forgetSupport : smallEtalePullback (j ≫ p) ⋙ shriek j ⟶ smallEtalePullback p :=
  (Functor.isoWhiskerRight (smallEtalePullbackComp j p ≪≫
      Functor.isoWhiskerLeft (smallEtalePullback p) (restrIsoPullback j).symm) (shriek j)).hom ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (smallEtalePullback p) (shriekAdj j).counit ≫
    (Functor.rightUnitor _).hom

variable {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Y)
  (F : SmallEtaleAbelianSheaf Y)

local notation "G" => Functor.obj (smallEtalePullback (j ≫ p) ⋙ shriek j) F

/-- A stalk component of the supported pushforward at a fibre point. -/
def supportedStalkComponent (t : FibPt p s) :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((smallEtalePushforward p).obj G) ⟶
      (Scheme.pointSmallEtale s).sheafFiber.obj F :=
  stalkMap p s G t ≫ (Scheme.pointSmallEtale t.val).sheafFiber.map ((forgetSupport j p).app F) ≫
    (componentIso p s F t).hom

theorem supportedStalkComponent_offOpen (t : FibPt p s)
    (ht : t.val default ∉ Set.range j) :
    supportedStalkComponent j p s F t = 0 := by
  have hz := isZero_shriekStalkOffOpen j t.val ht ((smallEtalePullback (j ≫ p)).obj F)
  have h : (Scheme.pointSmallEtale t.val).sheafFiber.map ((forgetSupport j p).app F) = 0 :=
    hz.eq_of_src _ _
  rw [supportedStalkComponent, h, zero_comp, comp_zero]

variable [IsFinite p]

/-- The weighted stalk trace applied after forgetting support. -/
def supportedWeightedStalkTrace :
    (Scheme.pointSmallEtale s).sheafFiber.obj ((smallEtalePushforward p).obj G) ⟶
      (Scheme.pointSmallEtale s).sheafFiber.obj F :=
  (Scheme.pointSmallEtale s).sheafFiber.map ((smallEtalePushforward p).map ((forgetSupport j p).app F)) ≫
    weightedStalkTrace p s F (fibreWeight p s)

end WeilConjectures.Etale.TraceFlat


