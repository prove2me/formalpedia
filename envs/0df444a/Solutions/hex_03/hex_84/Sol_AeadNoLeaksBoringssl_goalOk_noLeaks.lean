-- Prove2me | solution 1 for AeadNoLeaksBoringssl.goalOk_noLeaks
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-09T11:13:30.419601+00:00
-- url     : https://prove2.me/submissions/899adb13-dc2f-4114-9b36-8b9a35deed73
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_2e.hex_c0.Thm_AeadNoLeaksBoringssl_nonVacuous
import Theorems.hex_fe.hex_15.Thm_AeadNoLeaksBoringssl_publicOkAll_ERR_get_error_clear_error_initOk
import Theorems.hex_a7.hex_60.Thm_AeadNoLeaksBoringssl_internalOkAll_ERR_put_error
import Theorems.hex_81.hex_2f.Thm_AeadNoLeaksBoringssl_internalOkAll_OPENSSL_malloc_free
import Theorems.hex_23.hex_46.Thm_AeadNoLeaksBoringssl_internalOkAll_thread_local_destructor
import Theorems.hex_0c.hex_0d.Thm_AeadNoLeaksBoringssl_publicOkAll_queries
import Theorems.hex_9e.hex_8e.Thm_AeadNoLeaksBoringssl_publicOkAll_lifecycle
import Theorems.hex_76.hex_d9.Thm_AeadNoLeaksBoringssl_publicOk_seal_family
import Theorems.hex_93.hex_91.Thm_AeadNoLeaksBoringssl_publicOk_open_family

open AeadNoLeaksBoringssl

theorem goalOk_noLeaks_dev : GoalOk := by
  have api : ∀ k, ApiOk k repC := by
    intro k
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := AeadNoLeaksBoringssl.publicOkAll_queries k
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := AeadNoLeaksBoringssl.publicOkAll_lifecycle k
    obtain ⟨s1, s2, s3⟩ := AeadNoLeaksBoringssl.publicOk_seal_family k
    obtain ⟨o1, o2, o3, o4⟩ := AeadNoLeaksBoringssl.publicOk_open_family k
    exact ⟨q1, q2, q3, q4, q5, l1, l5, l6, l2, l3, l4, s3, o3, s2, o4, s1, o2, o1, q6, q7, q8⟩
  obtain ⟨hget, hclr, hinit⟩ := AeadNoLeaksBoringssl.publicOkAll_ERR_get_error_clear_error_initOk
  obtain ⟨hmal, hfree⟩ := AeadNoLeaksBoringssl.internalOkAll_OPENSSL_malloc_free
  refine ⟨AeadNoLeaksBoringssl.nonVacuous, repC, hinit,
    ⟨hget, hclr, AeadNoLeaksBoringssl.internalOkAll_ERR_put_error, hmal, hfree,
      AeadNoLeaksBoringssl.internalOkAll_thread_local_destructor⟩,
    api .chacha, api .xchacha⟩

theorem solution : GoalOk := goalOk_noLeaks_dev
