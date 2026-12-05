-- Prove2me | Definitions.hex_2a.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDisjoint
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorDisjoint
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:33.596795+00:00
-- url     : https://prove2.me/theorems/2a44eece-a6ff-5ca0-95c0-129241a98a2b
-- title:
--   Generator sheaves of a disjoint cover
-- statement:
--   For a disjoint covering family of $V$ by monomorphisms, the generator sheaf of $V$ is the coproduct.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_fe.hex_b5.Def_WeilConjectures_Etale_Disjoint
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_1d.hex_21.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorCoverDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generator sheaves of a disjoint cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

/-- The generator sheaf of `V` is the coproduct over a disjoint cover. -/
def isColimit_genDisjointCofan {U : Scheme.{0}} {V : U.Etale}
    {I : Type} {W : I → U.Etale} (a : ∀ i, W i ⟶ V)
    (hcov : ⋃ i, Set.range (a i).left = Set.univ)
    (hmono : ∀ i, Mono (a i))
    (hdisj : ∀ i j, i ≠ j → ∀ (T : U.Etale) (p : T ⟶ W i) (q : T ⟶ W j),
      p ≫ a i = q ≫ a j → IsEmpty T.left)
    (N : ℕ) (v : ∀ i, genSheaf (W i) N ⟶ genSheaf V N)
    (hv : ∀ i, (v i).hom.app (op (W i)) (eSec (W i) N) =
      (genSheaf V N).obj.map (a i).op (eSec V N)) :
    IsColimit (Cofan.mk (genSheaf V N) v) := by
  classical
  have hdesc (s : Cofan fun i ↦ genSheaf (W i) N) :
      ∃! m : genSheaf V N ⟶ s.pt, ∀ i, v i ≫ m = s.inj i := by
    have hd (m : genSheaf V N ⟶ s.pt) (i : I) :
        v i ≫ m = s.inj i ↔ s.pt.obj.map (a i).op (m.hom.app (op V) (eSec V N)) =
          (s.inj i).hom.app (op (W i)) (eSec (W i) N) := by
      have hc : (v i ≫ m).hom.app (op (W i)) (eSec (W i) N) =
          s.pt.obj.map (a i).op (m.hom.app (op V) (eSec V N)) := by
        change m.hom.app _ ((v i).hom.app _ (eSec (W i) N)) = _
        rw [hv i, NatTrans.naturality_apply m.hom]
      exact ⟨fun h ↦ hc.symm.trans (congrArg
        (fun (f : genSheaf (W i) N ⟶ s.pt) ↦ f.hom.app _ (eSec (W i) N)) h),
        fun h ↦ hom_ext_eSec (hc.trans h)⟩
    obtain ⟨m, hm, hu⟩ := existsUnique_genCoverDesc a
      ((Scheme.ofArrows_mem_smallEtaleTopology_iff a).2 hcov) N s.inj (by
        intro T i j p q he
        by_cases hij : i = j
        · subst j
          have hpq := (hmono i).right_cancellation p q he
          subst q
          rfl
        · letI := hdisj i j hij T p q he
          exact (AddCommGrpCat.isZero_iff_subsingleton.1 (isZero_obj_of_isEmpty s.pt T)).elim _ _)
    exact ⟨m, fun i ↦ (hd m i).2 (hm i), fun m' hm' ↦
      hu m' (fun i ↦ (hd m' i).1 (hm' i))⟩
  refine Cofan.IsColimit.mk _ (fun s ↦ (hdesc s).choose) ?_ ?_
  · intro s i
    exact (hdesc s).choose_spec.1 i
  · intro s m hm
    exact (hdesc s).choose_spec.2 m hm

end WeilConjectures.PoincareDuality.TraceFK


