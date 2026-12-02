-- Prove2me | solution 1 for NogoodColoring1137.Main.sound_updates
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:13:40.71126+00:00
-- url     : https://prove2.me/submissions/4f8f5fec-b41b-4ffc-8887-05b6fedfc375

import Definitions.hex_09.hex_a7.Def_NogoodColoring1137_Main_Codes

open NogoodColoring1137.Main

private theorem a179_combin_project_sound {n : ℕ} {d : Fin n → ℕ}
    {U : Finset (Fin n)} {Q : Code d U} {W : Table d}
    (hW : Sound Q W) (v : Fin n) : Sound (ProjectCode v Q) (ProjectTable v W) := by
  intro T hTU s hs
  have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
  have hs' : W T = some s := by simpa [ProjectTable, hvT] using hs
  intro h
  obtain ⟨y, hy, heq⟩ := h
  obtain ⟨x, hx, hxy⟩ := hy
  apply hW T (hTU.trans (Finset.erase_subset _ _)) s hs'
  refine ⟨x, hx, ?_⟩
  intro a ha hU
  exact (hxy ⟨a, hTU ha⟩).trans (heq a ha (hTU ha))

private theorem a179_combin_slice_sound {n : ℕ} {d : Fin n → ℕ}
    {U : Finset (Fin n)} {Q : Code d U} {W : Table d}
    (hW : Sound Q W) (v : U) (b : Fin (d v.val)) :
    Sound (SliceCode v b Q) (SliceTable v.val b W) := by
  intro T hTU s hs
  have hvT : v.val ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
  simp only [SliceTable, if_neg hvT] at hs
  cases hWT : W T with
  | some old =>
    simp only [hWT, Option.some.injEq] at hs
    subst s
    intro h
    obtain ⟨y, hy, heq⟩ := h
    obtain ⟨x, hx, hxb, hxy⟩ := hy
    apply hW T (hTU.trans (Finset.erase_subset _ _)) old hWT
    refine ⟨x, hx, ?_⟩
    intro a ha hU
    exact (hxy ⟨a, hTU ha⟩).trans (heq a ha (hTU ha))
  | none =>
    simp only [hWT] at hs
    cases hWI : W (insert v.val T) with
    | none => simp [hWI] at hs
    | some large =>
      simp only [hWI] at hs
      split_ifs at hs with hb
      · cases Option.some.inj hs
        intro h
        obtain ⟨y, hy, heq⟩ := h
        obtain ⟨x, hx, hxb, hxy⟩ := hy
        have hIU : insert v.val T ⊆ U :=
          Finset.insert_subset v.property (hTU.trans (Finset.erase_subset _ _))
        apply hW (insert v.val T) hIU large hWI
        refine ⟨x, hx, ?_⟩
        intro a ha hU
        rcases Finset.mem_insert.mp ha with hval | haT
        · subst a
          exact hxb.trans hb.symm
        · exact (hxy ⟨a, hTU haT⟩).trans (heq a haT (hTU haT))

private theorem a179_combin_project_complete {n : ℕ} {d : Fin n → ℕ}
    {ell : ℕ} {U : Finset (Fin n)} {W : Table d}
    (hW : CompleteAt ell U W) (v : Fin n) :
    CompleteAt ell (U.erase v) (ProjectTable v W) := by
  intro T hTU hcard
  have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
  simpa [ProjectTable, hvT] using hW T (hTU.trans (Finset.erase_subset _ _)) hcard

private theorem a179_combin_slice_complete {n : ℕ} {d : Fin n → ℕ}
    {ell : ℕ} {U : Finset (Fin n)} {W : Table d}
    (hW : CompleteAt ell U W) (v : Fin n) (b : Fin (d v)) :
    CompleteAt ell (U.erase v) (SliceTable v b W) := by
  intro T hTU hcard
  have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
  have hsome := hW T (hTU.trans (Finset.erase_subset _ _)) hcard
  cases hWT : W T with
  | none => simp [hWT] at hsome
  | some s => simp [SliceTable, hvT, hWT]

theorem solution {n : ℕ} (d : Fin n → ℕ) (hd : ∀ v, 2 ≤ d v)
    (ell : ℕ) (hell : 1 ≤ ell ∧ ell ≤ n)
    (U : Finset (Fin n)) (Q : Code d U) (W : Table d) (v : U)
    (hvalid : TableValid ell U W) :
    (Sound Q W → Sound (ProjectCode v.val Q) (ProjectTable v.val W) ∧
      ∀ b : Fin (d v.val), Sound (SliceCode v b Q) (SliceTable v.val b W)) ∧
    (CompleteAt ell U W → CompleteAt ell (U.erase v.val) (ProjectTable v.val W) ∧
      ∀ b : Fin (d v.val), CompleteAt ell (U.erase v.val) (SliceTable v.val b W)) := by
  constructor
  · intro hW
    exact ⟨a179_combin_project_sound hW v.val, a179_combin_slice_sound hW v⟩
  · intro hW
    exact ⟨a179_combin_project_complete hW v.val, a179_combin_slice_complete hW v.val⟩
