-- Prove2me | solution 2 for AeadNoLeaksBoringssl.goalOk_noLeaks_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T22:45:08.883977+00:00
-- url     : https://prove2.me/submissions/fbf7ce33-be57-4a91-a17b-f623be709451
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2
import Theorems.hex_c2.hex_69.Thm_AeadNoLeaksBoringssl_nonVacuous_v2
import Theorems.hex_b8.hex_cf.Thm_AeadNoLeaksBoringssl_publicOkAll_lifecycle_v2
import Theorems.hex_0c.hex_0d.Thm_AeadNoLeaksBoringssl_publicOkAll_queries
import Theorems.hex_fe.hex_15.Thm_AeadNoLeaksBoringssl_publicOkAll_ERR_get_error_clear_error_initOk
import Theorems.hex_a7.hex_60.Thm_AeadNoLeaksBoringssl_internalOkAll_ERR_put_error
import Theorems.hex_42.hex_d3.Thm_AeadNoLeaksBoringssl_internalOkAll_OPENSSL_malloc_free_v2
import Theorems.hex_23.hex_46.Thm_AeadNoLeaksBoringssl_internalOkAll_thread_local_destructor
import Theorems.hex_76.hex_d9.Thm_AeadNoLeaksBoringssl_publicOk_seal_family
import Theorems.hex_ec.hex_99.Thm_AeadNoLeaksBoringssl_publicOk_open_family_v2

open AeadNoLeaksBoringssl

theorem solution : GoalOkV2 := by
  have herr := publicOkAll_ERR_get_error_clear_error_initOk
  have hmf := internalOkAll_OPENSSL_malloc_free_v2
  refine ⟨nonVacuous_v2, repC, herr.2.2, ?_, ?_, ?_⟩
  · -- CommonOkV2 repC
    refine ⟨?_, ?_, ?_, hmf.1, hmf.2, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := herr.1
      exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
    · obtain ⟨h1, h2, h3⟩ := herr.2.1
      exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
    · obtain ⟨h1, h2⟩ := internalOkAll_ERR_put_error
      exact ⟨h1, fun cpu env ex hv => h2 cpu env ex hv.1⟩
    · obtain ⟨h1, h2⟩ := internalOkAll_thread_local_destructor
      exact ⟨h1, fun cpu env ex hv => h2 cpu env ex hv.1⟩
  · -- ApiOkV2 .chacha repC and ApiOkV2 .xchacha repC, proved uniformly in k
    have apiOf : ∀ k : ChachaPolyBoringsslV2.Kind, ApiOkV2 k repC := by
      intro k
      have hq := publicOkAll_queries k
      have hl := publicOkAll_lifecycle_v2 k
      have hs := publicOk_seal_family k
      have ho := publicOk_open_family_v2 k
      refine ⟨?_, ?_, ?_, ?_, ?_, hl.1, hl.2.2.2.2.1, hl.2.2.2.2.2, hl.2.1, hl.2.2.1,
        hl.2.2.2.1, ?_, ho.2.2.1, ?_, ho.2.2.2, ?_, ho.2.1, ho.1, ?_, ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hq.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hs.2.2
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hs.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hs.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.2.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.2.2.2.2
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
    exact apiOf .chacha
  · have apiOf : ∀ k : ChachaPolyBoringsslV2.Kind, ApiOkV2 k repC := by
      intro k
      have hq := publicOkAll_queries k
      have hl := publicOkAll_lifecycle_v2 k
      have hs := publicOk_seal_family k
      have ho := publicOk_open_family_v2 k
      refine ⟨?_, ?_, ?_, ?_, ?_, hl.1, hl.2.2.2.2.1, hl.2.2.2.2.2, hl.2.1, hl.2.2.1,
        hl.2.2.2.1, ?_, ho.2.2.1, ?_, ho.2.2.2, ?_, ho.2.1, ho.1, ?_, ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := hq.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hs.2.2
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hs.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hs.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.2.2.2.1
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
      · obtain ⟨h1, h2, h3⟩ := hq.2.2.2.2.2.2.2
        exact ⟨h1, h2, fun cpu env ex h2 => h3 cpu env ex h2.1⟩
    exact apiOf .xchacha
