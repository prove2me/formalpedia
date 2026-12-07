-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.isIso_lerayShriekAb_corner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:05:08.579834+00:00
-- url     : https://prove2.me/submissions/8b02f9a1-064f-43d7-877d-c42691f825e5

import Mathlib
import Definitions.hex_cd.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCorner
import Theorems.hex_b4.hex_96.Thm_WeilConjectures_PoincareDuality_TraceFK_isIso_rightDerived_topEdge
import Theorems.hex_b4.hex_9c.Thm_WeilConjectures_PoincareDuality_TraceFK_lerayShriekAb_single_bound

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.isIso_lerayShriekAb_corner`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek_2

open private WeilConjectures.PoincareDuality.TraceFK.shriekD from Definitions.hex_cd.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCorner

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale DerivedCategory ZeroObject
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective mapPlusιIso)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.CurveTrace.Trace (mapDerivedCategoryHomologyIso)

namespace WeilConjectures.PoincareDuality.TraceFK
open private shriekD from Definitions.hex_cd.hex_ce.Def_WeilConjectures_PoincareDuality_TraceFKLerayShriekAbCorner

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- The top corner of compactly supported pushforward -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (E : DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : ∀ i : ℤ, ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj E) = 0)
    (e : ℤ) :
    IsIso ((DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) (e + 2 * (d : ℤ))).map
      ((derivedPush p).map
        ((DerivedCategory.Plus.TStructure.t.truncGEπ e).app ((shriekD j).obj E)))) := by
  let L := (shriekD j).obj E
  let t := DerivedCategory.Plus.TStructure.t (C := SmallEtaleAbelianSheaf P)
  let P' (H : SmallEtaleAbelianSheaf P) : Prop :=
    ∃ G : SmallEtaleAbelianSheaf X, (∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) ∧
      Nonempty (H ≅ (shriek j).obj G)
  have hP : ∀ {A B : SmallEtaleAbelianSheaf P}, (A ≅ B) → P' A → P' B := by
    rintro A B u ⟨G, hG, ⟨a⟩⟩
    exact ⟨G, hG, ⟨u.symm ≪≫ a⟩⟩
  have hsingle (i : ℤ) (A : SmallEtaleAbelianSheaf P) (hA : P' A) :
      ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor _ i).obj A)).IsLE
        (i + 2 * (d : ℤ)) := by
    obtain ⟨G, hG, ⟨a⟩⟩ := hA
    let b := lerayShriekAb_single_bound j p hp d ℓ hd hℓ G hG i
    exact DerivedCategory.Plus.TStructure.t.isLE_of_iso
      ((derivedPush p).mapIso ((DerivedCategory.Plus.singleFunctor _ i).mapIso a.symm)) _
  have hL (i : ℤ) : P' ((DerivedCategory.Plus.homologyFunctor _ i).obj L) := by
    let a := (DerivedCategory.homologyFunctor _ i).mapIso ((mapPlusιIso (shriek j)).app E) ≪≫
      mapDerivedCategoryHomologyIso (shriek j) (DerivedCategory.Plus.ι.obj E) i
    exact ⟨_, hE i, ⟨a⟩⟩
  refine isIso_rightDerived_topEdge (smallEtalePushforward p) P' (2 * (d : ℤ)) hP hsingle L e ?_
  intro i
  have he : e - 1 + 1 = e := by omega
  let T := (t.triangleLEGE (e - 1) e he).obj L
  let U := DerivedCategory.Plus.ι.mapTriangle.obj T
  have hT : T ∈ distTriang _ := t.triangleLEGE_distinguished _ _ he L
  have hU : U ∈ distTriang _ := DerivedCategory.Plus.ι.map_distinguished T hT
  rcases lt_or_ge i e with hi | hi
  · have hge : T.obj₃.IsGE e := inferInstanceAs (((t.truncGE e).obj L).IsGE e)
    have hz (k : ℤ) (hk : k < e) :
        IsZero ((DerivedCategory.homologyFunctor _ k).obj U.obj₃) := by
      change IsZero ((DerivedCategory.homologyFunctor _ k).obj (DerivedCategory.Plus.ι.obj T.obj₃))
      exact DerivedCategory.isZero_of_isGE (DerivedCategory.Plus.ι.obj T.obj₃) e k hk
    let u := (DerivedCategory.homologyFunctor _ i).map U.mor₁
    have : Mono u := (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff U hU
      (i - 1) i (by omega)).2 ((hz (i - 1) (by omega)).eq_of_src _ _)
    have : Epi u := (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff U hU i).2
      ((hz i hi).eq_of_tgt _ _)
    have hu : IsIso u := isIso_of_mono_of_epi u
    exact hP (@asIso _ _ _ _ u hu).symm (hL i)
  · have hb : T.obj₁.IsLE (e - 1) := inferInstanceAs (((t.truncLE (e - 1)).obj L).IsLE (e - 1))
    have hz := DerivedCategory.Plus.isZero_homology_of_isLE T.obj₁ (e - 1) i (by omega)
    exact ⟨0, ⟨0, by simp⟩, ⟨hz.iso ((shriek j).map_isZero (isZero_zero _))⟩⟩

end WeilConjectures.PoincareDuality.TraceFK
end

end
