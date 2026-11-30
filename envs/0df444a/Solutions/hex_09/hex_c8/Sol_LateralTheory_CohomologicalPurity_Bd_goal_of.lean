-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Bd.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:38:40.375153+00:00
-- url     : https://prove2.me/submissions/0ba9208c-3f74-4022-a6fa-15e83b6368fc

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Theorems.hex_c8.hex_98.Thm_LateralTheory_CohomologicalPurity_Bd_Good_tri
import Theorems.hex_36.hex_c7.Thm_LateralTheory_CohomologicalPurity_Bd_pb_pb
import Theorems.hex_4a.hex_db.Thm_LateralTheory_CohomologicalPurity_Bd_good
import Theorems.hex_a6.hex_45.Thm_LateralTheory_CohomologicalPurity_Bd_inl_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
namespace LateralTheory.CohomologicalPurity.Bd
theorem _root_.solution (h1 : LeafMono) (h2 : LeafPush) (h3 : LeafGood) (h4 : LeafDelta) (h5 : LeafExact) (h6 : LeafImg) :
    LeafBd := by
  have G := fun (q : ℕ) (i : ℤ) => good h1 h2 h3 (ZMod q) (tw q i)
  have ex : ∀ (q : ℕ) (P : Arrow Spc) (n i : ℤ), ∃ d : Ht q P.left n i →+ Hs q P (n + 1) i, Mono P.hom →
      IsDelta ((chains _).map P.hom) ((chains _).map (dbl.inl P)) ((chains _).map (dbl.inr P)) (res _ (tw q i)) n d := by
    intro q P n i
    by_cases hP : Mono P.hom
    · obtain ⟨d, hd⟩ := h4 _ _ _ _ _ (G q i P hP) n
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose d hd using ex
  refine ⟨d, fun q P hP n i => h5 _ _ _ _ _ (G q i P hP) n _ (hd q P n i hP), ?_, ?_⟩
  · intro q P' P φ hP' hP n i u
    obtain ⟨a, rfl⟩ := u.mk_surjective
    obtain ⟨c, b, ht⟩ := (G q i P hP).tri a
    have e := hd q P n i hP a c b ht
    have e' := hd q P' n i hP' (zcomp (Cocycle.ofHom ((chains _).map φ.left)) a (zero_add n))
      (pb ((chains _).map φ.right) c) (zcomp (Cocycle.ofHom ((chains _).map (dbl.map φ))) b (zero_add _)) (by
        obtain ⟨t1, t2, t3⟩ := ht
        refine ⟨?_, ?_, ?_⟩
        · change _ = pb _ a.1
          rw [← t1, pb_pb, pb_pb, ← Functor.map_comp, ← Functor.map_comp, Arrow.w φ]
        · change pb _ (pb _ b.1) = _
          rw [δ_ofHom_comp, ← t2]
          change _ = pb _ (pb _ b.1)
          rw [pb_pb, pb_pb, ← Functor.map_comp, ← Functor.map_comp, inl_map]
        · change pb _ (pb _ b.1) = _
          rw [pb_pb, ← Functor.map_comp, dbl.inr_map, Functor.map_comp, ← pb_pb, t3]
          exact Cochain.comp_zero _ _)
    apply Subtype.ext
    refine Eq.trans ?_ e'.symm
    exact congrArg (pull _ (dbl.map φ) (tw q i) (n + 1)) e
  · intro Q q _ _ P hP n i u
    obtain ⟨T, hv, hδ, hp⟩ := h6 _ _ _ _ (redMap Q q i)
    let Z : ∀ (E : Spc) (m : ℤ), Cocycle ((chains _).obj E) (res _ (tw Q i)) m → Cocycle ((chains _).obj E) (res _ (tw q i)) m :=
      fun E m α => Cocycle.mk (T E m α.1) (m + 1) rfl (by rw [← hδ, α.δ_eq_zero, map_zero])
    have key : (∀ E m x, red Q q E m i x = 0) ∨
        ∀ E m α, red Q q E m i (CohomologyClass.mk α) = CohomologyClass.mk (Z E m α) := by
      unfold red SemiMap.op pick
      split_ifs with h
      · exact Or.inr fun E m α => h.choose_spec E m α (Z E m α) (hv E m α.1)
      · exact Or.inl fun _ _ _ => rfl
    rcases key with k | k
    · rw [k, k, map_zero]; rfl
    obtain ⟨a, rfl⟩ := u.mk_surjective
    obtain ⟨c, b, ht⟩ := (G Q i P hP).tri a
    have e := hd Q P n i hP a c b ht
    have e' := hd q P n i hP (Z _ _ a) (T _ _ c) (Z _ _ b) (by
      obtain ⟨t1, t2, t3⟩ := ht
      refine ⟨?_, ?_, ?_⟩
      · change _ = T _ _ a.1
        rw [← hp, t1]
      · change pb _ (T _ _ b.1) = _
        rw [← hp, t2, hδ]
      · change pb _ (T _ _ b.1) = _
        rw [← hp, t3, map_zero])
    rw [k]
    refine e'.trans ?_
    rw [← k]
    exact congrArg _ e.symm
end LateralTheory.CohomologicalPurity.Bd
