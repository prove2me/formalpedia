-- Prove2me | Definitions.hex_98.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechConstVanish
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:17:33.428533+00:00
-- url     : https://prove2.me/theorems/98e8b5c6-fb28-5923-b95a-40aa875fe945
-- title:
--   Cech Const Vanish
-- statement:
--   Definitions and structural lemmas for Cech Const Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/CechConstVanish.lean

import Mathlib
import Definitions.hex_2a.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ConstVanishHypSegment
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (Cell faceSign)
namespace CechConstVanish
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, LinearOrder (ι k)]
  {V : Type} [AddCommGroup V]
def pt (a : ∀ k, ι k) : Cell K ι 0 :=
  ⟨fun l => {a l}, fun _ => Finset.singleton_nonempty _, by simp⟩
def edge (a : ∀ k, ι k) (k : K) (u v : ι k) (h : u ≠ v) : Cell K ι 1 :=
  ⟨Function.update (fun l => ({a l} : Finset (ι l))) k {u, v}, by
    refine ⟨fun l => ?_, ?_⟩
    · by_cases hl : l = k
      · subst hl; simp
      · simp [Function.update_of_ne hl]
    · rw [Finset.sum_eq_single k]
      · simp [Finset.card_pair h]
      · intro l _ hl; simp [Function.update_of_ne hl]
      · simp⟩
def tri (a : ∀ k, ι k) (k : K) (u v w : ι k) (huv : u < v) (hvw : v < w) : Cell K ι 2 :=
  ⟨Function.update (fun l => ({a l} : Finset (ι l))) k {u, v, w}, by
    refine ⟨fun l => ?_, ?_⟩
    · by_cases hl : l = k
      · subst hl; simp
      · simp [Function.update_of_ne hl]
    · rw [Finset.sum_eq_single k]
      · rw [Function.update_self, Finset.card_insert_of_notMem (by simp [huv.ne, (huv.trans hvw).ne]),
          Finset.card_pair hvw.ne]
      · intro l _ hl; simp [Function.update_of_ne hl]
      · simp⟩
def sq (a : ∀ k, ι k) (k k' : K) (hk : k ≠ k') (u v : ι k) (u' v' : ι k') (h : u ≠ v) (h' : u' ≠ v') :
    Cell K ι 2 :=
  ⟨Function.update (Function.update (fun l => ({a l} : Finset (ι l))) k {u, v}) k' {u', v'}, by
    refine ⟨fun l => ?_, ?_⟩
    · by_cases hl : l = k'
      · subst hl; simp
      · by_cases hl' : l = k
        · subst hl'; simp [Function.update_of_ne hl]
        · simp [Function.update_of_ne hl, Function.update_of_ne hl']
    · have e : ∀ l, ((Function.update (Function.update (fun l => ({a l} : Finset (ι l))) k {u, v}) k' {u', v'}
          l).card - 1) = (if l = k then 1 else 0) + (if l = k' then 1 else 0) := by
        intro l
        by_cases hl : l = k'
        · subst hl; simp [Finset.card_pair h', Ne.symm hk]
        · by_cases hl' : l = k
          · subst hl'; simp [Finset.card_pair h, hl]
          · simp [hl, hl']
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]⟩
section Oriented
variable (z : Cell K ι 1 → V)
def oz (a : ∀ k, ι k) (k : K) (u v : ι k) : V :=
  if h : u < v then z (edge a k u v h.ne) else if h' : v < u then -z (edge a k v u h'.ne) else 0
variable {G : ∀ k, Finset (ι k)} (hz : ∀ I : Cell K ι 2, (∀ k, I.1 k ⊆ G k) → constD K ι V 1 z I = 0)
include hz
end Oriented
section Square
variable (z : Cell K ι 1 → V) {G : ∀ k, Finset (ι k)}
  (hz : ∀ I : Cell K ι 2, (∀ k, I.1 k ⊆ G k) → constD K ι V 1 z I = 0)
include hz
end Square
def mix (e b : ∀ k, ι k) (s : Finset K) : ∀ k, ι k := fun l => if l ∈ s then b l else e l
def pathF (z : Cell K ι 1 → V) (e b : ∀ k, ι k) : V :=
  ∑ m, oz z (mix e b (Finset.univ.filter (· < m))) m (e m) (b m)
def gpath (z : Cell K ι 1 → V) (e a : ∀ k, ι k) (k : K) (u v : ι k) (s : Finset K) : V :=
  if k ∈ s then oz z (mix e a s) k u v else 0
section Path
variable (z : Cell K ι 1 → V) {G : ∀ k, Finset (ι k)}
  (hz : ∀ I : Cell K ι 2, (∀ k, I.1 k ⊆ G k) → constD K ι V 1 z I = 0)
  {e a : ∀ k, ι k} (he : ∀ l, e l ∈ G l) (ha : ∀ l, a l ∈ G l) {k : K} {u v : ι k} (hu : u ∈ G k) (hv : v ∈ G k)
include hz he ha hu hv
end Path
noncomputable def vtx (c : Cell K ι 0) : ∀ k, ι k := fun l => (c.2.1 l).choose
end CechConstVanish
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


