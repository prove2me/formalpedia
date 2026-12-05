-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Nonreduced.q2_component_open_sum_isIso_at
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:38:52.211122+00:00
-- url     : https://prove2.me/submissions/796ce1ab-7498-441e-adcc-ce594f110fa2

import Mathlib
import Theorems.hex_7a.hex_f8.Thm_WeilConjectures_Etale_TraceFlat_isIso_shriekCounit_stalk
import Theorems.hex_5a.hex_0c.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_component_open_sum_mono

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Nonreduced.q2_component_open_sum_isIso_at`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Nonreduced

private def openShriekPointIso {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ X) :
    shriek j ⋙ (Scheme.pointSmallEtale (s ≫ j)).sheafFiber (A := Ab.{1}) ≅
      (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1}) := by
  let S := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let η := (shriekAdj j).unit
  letI : ∀ F, IsIso (η.app F) := fun F => inferInstanceAs (IsIso ((shriekAdj j).unit.app F))
  have : IsIso η := NatIso.isIso_of_isIso_app η
  let e := (Functor.isoWhiskerLeft (shriek j) (restrIsoPullback j).symm) ≪≫ (asIso η).symm
  exact (Functor.isoWhiskerLeft (shriek j) (sheafFiberPullbackIso j s)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ (Functor.isoWhiskerRight e S) ≪≫ Functor.leftUnitor S

private theorem q2OpenSheafMap_isIso_at {U X P : Scheme.{0}} (u : U ⟶ X)
    [IsOpenImmersion u] (j : X ⟶ P) [IsOpenImmersion j] (n : ℕ) [IsIso (muRestriction u n)]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ P)
    (hs : s default ∈ Set.range (u ≫ j)) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map (q2OpenSheafMap u j n)) := by
  have hRange : Set.range s ⊆ Set.range (u ≫ j) := by
    rintro x ⟨y, rfl⟩
    rw [Subsingleton.elim y default]
    exact hs
  let t := IsOpenImmersion.lift (u ≫ j) s hRange
  have ht : (t ≫ u) ≫ j = s := (Category.assoc t u j).trans (IsOpenImmersion.lift_fac _ _ _)
  let m := (shriek u).map ((asIso (muRestriction u n)).inv ≫
    ((restrIsoPullback u).app (mu X n)).inv) ≫ (shriekAdj u).counit.app (mu X n)
  let S := (Scheme.pointSmallEtale (t ≫ u)).sheafFiber (A := Ab.{1})
  have hm : IsIso (S.map m) := by
    have h := TraceFlat.isIso_shriekCounit_stalk u t (mu X n)
    dsimp only [m]
    rw [S.map_comp]
    infer_instance
  let T := (Scheme.pointSmallEtale ((t ≫ u) ≫ j)).sheafFiber (A := Ab.{1})
  have hMap : IsIso (T.map ((shriek j).map m)) :=
    (isIso_map_iff_of_iso (openShriekPointIso j (t ≫ u)) m).mpr hm
  have hu : IsIso (T.map (q2OpenSheafMap u j n)) := by
    change IsIso (T.map ((shriekCompIso u j).hom.app (mu U n) ≫ (shriek j).map m))
    rw [T.map_comp]
    infer_instance
  exact (congrArg (fun s => IsIso ((Scheme.pointSmallEtale s).sheafFiber.map
    (q2OpenSheafMap u j n))) ht).mp hu

/-- The sum of the component inclusions is an isomorphism on stalks over their union -/
theorem _root_.solution {X P : Scheme.{0}} (j : X ⟶ P)
    [IsOpenImmersion j] [Fintype (irreducibleComponents X)] (U : irreducibleComponents X → X.Opens)
    (hU : ∀ i, (U i : Set X).Nonempty) (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X))
    (n : ℕ) [∀ i, IsIso (muRestriction (U i).ι n)]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ P)
    (hActive : ∃ i, s default ∈ Set.range ((U i).ι ≫ j)) :
    IsIso ((Scheme.pointSmallEtale s).sheafFiber.map
      (biproduct.desc (fun i => q2OpenSheafMap (U i).ι j n))) := by
  let S := (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})
  let A := fun i : irreducibleComponents X => (shriek ((U i).ι ≫ j)).obj (mu (U i).toScheme n)
  let a := fun i => q2OpenSheafMap (U i).ι j n
  have hMono : Mono (biproduct.desc a) := q2_component_open_sum_mono j U hU hSub n
  have : PreservesFiniteLimits S := inferInstanceAs
    (PreservesFiniteLimits ((Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1})))
  obtain ⟨i,hi⟩ := hActive
  have hIso : IsIso (S.map (a i)) := q2OpenSheafMap_isIso_at (U i).ι j n s hi
  have h := congrArg S.map (biproduct.ι_desc a i)
  rw [S.map_comp] at h
  have : Epi (S.map (biproduct.desc a)) := epi_of_epi_fac h
  exact isIso_of_mono_of_epi (S.map (biproduct.desc a))

end WeilConjectures.CurveTrace.Nonreduced
end

end
