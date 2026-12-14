-- Prove2me | solution 1 for LinExchangeSP.Revealed.lemma_3_4_ratio
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:38.46814+00:00
-- url     : https://prove2.me/submissions/20e437da-4d25-4ec8-893c-330ab8020f3d

import Mathlib
import Definitions.hex_9b.hex_bb.Def_LinExchangeSP_Revealed_Market
import Definitions.hex_14.hex_3a.Def_LinExchangeSP_Revealed_Setting

open LinExchangeSP.Revealed

theorem solution {n : ℕ} (M : Market n) (p p' : Fin n → ℝ)
    (hp : ∀ j, 0 < p j) (hp' : ∀ j, 0 < p' j) (Ebar : Set (Fin n × Fin n))
    (h1 : Ebar ⊆ M.MBB p) (h2 : Ebar ⊆ M.MBB p') (j k : Fin n)
    (hjk : (bipGraph Ebar).Reachable (Sum.inr j) (Sum.inr k)) :
    p j / p k = p' j / p' k := by
  let : Nonempty (Fin n) := ⟨j⟩
  let best (q : Fin n → ℝ) (i : Fin n) := ⨆ t, M.u i t / q t
  have attained {q : Fin n → ℝ} {i t : Fin n} (h : (i, t) ∈ M.MBB q) :
      best q i = M.u i t / q t :=
    ciSup_eq_of_forall_le_of_forall_lt_exists_gt h.2 (fun _ hw => ⟨t, hw⟩)
  let scale : Fin n ⊕ Fin n → ℝ :=
    Sum.elim (fun i => best p' i / best p i) (fun t => p t / p' t)
  have edge (i t : Fin n) (h : (i, t) ∈ Ebar) :
      scale (.inl i) = scale (.inr t) := by
    change best p' i / best p i = p t / p' t
    rw [attained (h2 h), attained (h1 h)]
    exact div_div_div_cancel_left' _ _ (h1 h).1.ne'
  have adj {a b} (h : (bipGraph Ebar).Adj a b) : scale a = scale b := by
    rcases h.2 with ⟨i, t, rfl, rfl, hit⟩ | ⟨i, t, rfl, rfl, hit⟩
    · exact edge i t hit
    · exact (edge i t hit).symm
  have walk {a b} (w : (bipGraph Ebar).Walk a b) : scale a = scale b := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (adj h).trans ih
  apply (div_eq_div_iff_div_eq_div' (hp k).ne' (hp' j).ne').mpr
  exact hjk.elim fun w => walk w
