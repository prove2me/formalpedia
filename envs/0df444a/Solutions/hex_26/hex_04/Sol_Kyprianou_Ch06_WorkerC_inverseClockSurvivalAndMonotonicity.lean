-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:39:58.985229+00:00
-- url     : https://prove2.me/submissions/edeef156-e268-4976-8a95-929459491102

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open scoped NNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    {Ω : Type} (L : NNReal → Ω → NNReal) (w : Ω) :
    Monotone (fun s => inverseLocalTime L s w) ∧
    ∀ s : NNReal, (s : WithTop NNReal) <
      sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' Set.univ) ↔
      inverseLocalTime L s w ≠ ⊤ := by
  constructor
  · intro a b hab
    unfold inverseLocalTime
    apply le_sInf
    rintro _ ⟨t, ht, rfl⟩
    exact sInf_le ⟨t, lt_of_le_of_lt hab ht, rfl⟩
  · intro s
    constructor
    · intro hs
      have hex : ∃ t : NNReal, s < L t w := by
        by_contra hn
        apply (not_le_of_gt hs)
        apply sSup_le
        rintro _ ⟨t, -, rfl⟩
        change (L t w : WithTop NNReal) ≤ (s : WithTop NNReal)
        exact_mod_cast le_of_not_gt (fun ht => hn ⟨t, ht⟩)
      obtain ⟨t, ht⟩ := hex
      have hle : inverseLocalTime L s w ≤ (t : WithTop NNReal) :=
        sInf_le ⟨t, ht, rfl⟩
      intro he
      rw [he] at hle
      exact WithTop.coe_ne_top (top_unique hle)
    · intro hfin
      by_contra hn
      have hbound : ∀ t : NNReal, L t w ≤ s := by
        intro t
        have hle : (L t w : WithTop NNReal) ≤
            sSup ((fun u : NNReal => (L u w : WithTop NNReal)) '' Set.univ) :=
          le_sSup ⟨t, Set.mem_univ _, rfl⟩
        exact_mod_cast hle.trans (le_of_not_gt hn)
      have hempty : {t : NNReal | s < L t w} = ∅ := by
        ext t
        simp [not_lt_of_ge (hbound t)]
      apply hfin
      rw [inverseLocalTime, hempty, Set.image_empty, sInf_empty]
