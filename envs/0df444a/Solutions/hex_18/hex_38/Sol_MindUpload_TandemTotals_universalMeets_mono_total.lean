-- Prove2me | solution 1 for MindUpload.TandemTotals.universalMeets_mono_total
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T08:07:11.368756+00:00
-- url     : https://prove2.me/submissions/11c86955-5afb-4b94-a00c-e729ead7e91d

import Definitions.hex_b6.hex_97.Def_MindUpload_TandemTotals_ProfileFinish
import Mathlib.Data.Nat.Init

namespace MindUpload.TandemTotals

theorem pf_le (n cap total : Nat) (f : Nat → Nat) (h : Profile n cap total f) :
    ∀ i, i ≤ n → f i ≤ i * cap := by
  intro i
  induction i with
  | zero => intro _; simp [h.1]
  | succ k ih =>
    intro hk
    have := (h.2.2 k (by omega)).2
    have := ih (by omega)
    rw [Nat.succ_mul]; omega

theorem pf_ext (n cap total total' : Nat) (f : Nat → Nat) (h : Profile n cap total f)
    (h1 : total ≤ total') (h2 : total' ≤ n * cap) :
    ∃ f', Profile n cap total' f' ∧ (∀ i, i ≤ n → f i ≤ f' i) ∧
      ∀ i, i < n → f (i+1) - f i ≤ f' (i+1) - f' i := by
  refine ⟨fun i => min (f i + (total' - total)) (i * cap), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [h.1]
  · have := h.2.1
    simp only [this]; omega
  · intro i hi
    have a := h.2.2 i hi
    have b := pf_le n cap total f h i (by omega)
    have c := pf_le n cap total f h (i+1) (by omega)
    have e : (i+1)*cap = i*cap+cap := Nat.succ_mul _ _
    simp only
    omega
  · intro i hi
    have b := pf_le n cap total f h i hi
    simp only; omega
  · intro i hi
    have a := h.2.2 i hi
    have b := pf_le n cap total f h i (by omega)
    have c := pf_le n cap total f h (i+1) (by omega)
    have e : (i+1)*cap = i*cap+cap := Nat.succ_mul _ _
    simp only
    omega

theorem fin_mono (n : Nat) (f f' g g' : Nat → Nat)
    (hf : ∀ i, i ≤ n → f i ≤ f' i)
    (hg : ∀ i, i < n → g (i+1) - g i ≤ g' (i+1) - g' i) :
    ∀ i, i ≤ n → finish f g i ≤ finish f' g' i := by
  intro i
  induction i with
  | zero => intro _; simp [finish]
  | succ k ih =>
    intro hk
    have := ih (by omega)
    have := hf (k+1) hk
    have := hg k (by omega)
    simp only [finish]
    omega

end MindUpload.TandemTotals

open MindUpload.TandemTotals

theorem solution (n capA capB totalA totalA' totalB totalB' deadline : Nat)
    (hA : totalA ≤ n * capA) (hA' : totalA' ≤ n * capA)
    (hB : totalB ≤ n * capB) (hB' : totalB' ≤ n * capB)
    (hleA : totalA ≤ totalA') (hleB : totalB ≤ totalB') :
    ((∀ f g : Nat → Nat, Profile n capA totalA' f → Profile n capB totalB g →
        Meets n deadline f g) →
      (∀ f g : Nat → Nat, Profile n capA totalA f → Profile n capB totalB g →
        Meets n deadline f g)) ∧
    ((∀ f g : Nat → Nat, Profile n capA totalA f → Profile n capB totalB' g →
        Meets n deadline f g) →
      (∀ f g : Nat → Nat, Profile n capA totalA f → Profile n capB totalB g →
        Meets n deadline f g)) := by
  constructor
  · intro H f g hf hg
    obtain ⟨f', hf', h1, _⟩ := pf_ext n capA totalA totalA' f hf hleA hA'
    have := H f' g hf' hg
    unfold Meets at *
    have := fin_mono n f f' g g h1 (fun i _ => Nat.le_refl _) n (Nat.le_refl _)
    omega
  · intro H f g hf hg
    obtain ⟨g', hg', _, h2⟩ := pf_ext n capB totalB totalB' g hg hleB hB'
    have := H f g' hf hg'
    unfold Meets at *
    have := fin_mono n f f g g' (fun i _ => Nat.le_refl _) h2 n (Nat.le_refl _)
    omega

