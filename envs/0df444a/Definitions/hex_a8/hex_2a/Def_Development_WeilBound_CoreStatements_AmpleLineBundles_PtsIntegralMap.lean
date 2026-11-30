-- Prove2me | Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
-- name    : Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:39:15.371651+00:00
-- url     : https://prove2.me/theorems/a82ae689-18be-5096-a293-e16a0fb194f5
-- title:
--   Pts Integral Map
-- statement:
--   Definitions and structural lemmas for Pts Integral Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/PtsIntegralMap.lean

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
def ren : MRing ι ≃+* MRing ι' := (renameEquiv ℤ (Equiv.sigmaCongrRight e)).toRingEquiv
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)] in
theorem ren_apply (f : MRing ι) : ren e f = rename (Equiv.sigmaCongrRight e) f := rfl
def chartId (V : Ideal (MRing ι)) (c : ∀ k, ι k) : Ideal (MRing ι) :=
  V ⊔ Ideal.span (Set.range fun k => (X ⟨k, c k⟩ : MRing ι) - 1)
def pull {F : Type} (z : (Σ k, ι' k) → F) : (Σ k, ι k) → F := fun p => z ⟨p.1, e p.1 p.2⟩
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)] in
theorem eval_ren (z : (Σ k, ι' k) → ℂ) (f : MRing ι) :
    eval z (map (Int.castRingHom ℂ) (ren e f)) = eval (pull e z) (map (Int.castRingHom ℂ) f) := by
  rw [ren_apply, map_rename, eval_rename]
  rfl
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)] in
theorem nz_pull {F : Type} [Zero F] (z : (Σ k, ι' k) → F) :
    (∀ k, ∃ i, pull e z ⟨k, i⟩ ≠ 0) ↔ ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0 := by
  refine forall_congr' fun k => ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    exact ⟨e k i, hi⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := (e k).surjective i
    exact ⟨j, hi⟩
omit [Fintype K] [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)] in
theorem mem_mcPts (V : Ideal (MRing ι)) (z : (Σ k, ι' k) → ℂ) :
    z ∈ mcPts (V.map (ren e)) ↔ pull e z ∈ mcPts V := by
  refine and_congr (nz_pull e z).symm ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · rw [← eval_ren]
    exact h _ ((mem_map_ringEquiv_iff _ V f).2 hf)
  · obtain ⟨g, rfl⟩ := (ren e).surjective f
    rw [eval_ren]
    exact h _ ((mem_map_ringEquiv_iff _ V g).1 hf)
def ptsEquiv (V : Ideal (MRing ι)) : mcPts (V.map (ren e)) ≃ mcPts V where
  toFun z := ⟨pull e z.1, (mem_mcPts e V z.1).1 z.2⟩
  invFun z := ⟨fun p => z.1 ⟨p.1, (e p.1).symm p.2⟩, (mem_mcPts e V _).2 (by
    have : pull e (fun p : Σ k, ι' k => z.1 ⟨p.1, (e p.1).symm p.2⟩) = z.1 := by
      funext p
      simp [pull]
    rw [this]
    exact z.2)⟩
  left_inv z := by
    apply Subtype.ext
    funext p
    simp [pull]
  right_inv z := by
    apply Subtype.ext
    funext p
    simp [pull]
def projEquiv (V : Ideal (MRing ι)) : projPts (V.map (ren e)) ≃ projPts V :=
  Quot.congr (ptsEquiv e V) fun z z' => by
    refine exists_congr fun c => and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
    · funext p
      exact congrFun h ⟨p.1, e p.1 p.2⟩
    · funext ⟨k, i⟩
      obtain ⟨j, rfl⟩ := (e k).surjective i
      exact congrFun h ⟨k, j⟩
end CoverDenseAlt.Rename₂


