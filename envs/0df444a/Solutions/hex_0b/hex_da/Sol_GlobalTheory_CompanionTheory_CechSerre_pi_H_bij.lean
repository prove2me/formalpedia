-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.pi_H_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:41:00.014603+00:00
-- url     : https://prove2.me/submissions/7dda6995-6eaa-42f9-99d1-32200ec1e77b

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_dd.hex_9c.Thm_CrystallineSemistableComparison_P_mapH_cls


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution : ∀ {R : Type} [CommRing R] {A : Cx.{w} R} {I : Type} (B : I → Cx.{w} R) (φ : ∀ i, Cx.Hom A (B i) (RingHom.id R)), (∀ q, Function.Bijective (fun (x : A.X q) i => (φ i).f q x)) → ∀ q, Function.Bijective (fun (x : A.H q) i => (φ i).mapH q x) := by
  intro R _ A I B φ hb q
  constructor
  · intro x y hxy
    obtain ⟨a, ha, rfl⟩ := (P.cls_surj A q).1 x
    obtain ⟨b, hb', rfl⟩ := (P.cls_surj A q).1 y
    have hz : ∀ i, (B i).d q ((φ i).f q a) = 0 := fun i => by rw [(φ i).comm, ha, map_zero]
    have hz' : ∀ i, (B i).d q ((φ i).f q b) = 0 := fun i => by rw [(φ i).comm, hb', map_zero]
    have hi : ∀ i, (φ i).f q a - (φ i).f q b ∈ (B i).B q := by
      intro i
      have := congrFun hxy i
      simp only at this
      rw [P.mapH_cls _ q a ha (hz i), P.mapH_cls _ q b hb' (hz' i)] at this
      exact ((P.cls_surj (B i) q).2.2.1 _ _ _ _).1 this
    refine ((P.cls_surj A q).2.2.1 _ _ _ _).2 ?_
    cases q with
    | zero =>
      show _ ∈ (⊥ : Submodule R _)
      rw [Submodule.mem_bot, sub_eq_zero]
      refine (hb 0).1 (funext fun i => ?_)
      exact sub_eq_zero.1 ((Submodule.mem_bot R).1 (hi i))
    | succ q =>
      choose w hw using hi
      obtain ⟨w', hw'⟩ := (hb q).2 w
      refine ⟨w', ?_⟩
      refine (hb (q + 1)).1 (funext fun i => ?_)
      simp only
      rw [← (φ i).comm, map_sub, show (φ i).f q w' = w i from congrFun hw' i, hw i]
  · intro y
    choose a ha hy using fun i => (P.cls_surj (B i) q).1 (y i)
    obtain ⟨z, hz⟩ := (hb q).2 a
    have hzi : ∀ i, (φ i).f q z = a i := fun i => congrFun hz i
    have hdz : A.d q z = 0 := by
      refine (hb (q + 1)).1 (funext fun i => ?_)
      simp only
      rw [← (φ i).comm, hzi, ha, map_zero]
    refine ⟨A.cls z hdz, funext fun i => ?_⟩
    have h2 : (B i).d q ((φ i).f q z) = 0 := by rw [hzi, ha]
    simp only
    rw [P.mapH_cls _ q z hdz h2, hy i]
    exact ((P.cls_surj (B i) q).2.2.1 _ _ _ _).2 (by rw [hzi, sub_self]; exact Submodule.zero_mem _)
end GlobalTheory.CompanionTheory.CechSerre
