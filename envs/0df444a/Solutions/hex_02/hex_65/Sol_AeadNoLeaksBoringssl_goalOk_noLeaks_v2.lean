-- Prove2me | solution 1 for AeadNoLeaksBoringssl.goalOk_noLeaks_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-09T15:18:11.904272+00:00
-- url     : https://prove2.me/submissions/376a0531-5a1c-4da5-ac56-311c297fbb97
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_c2.hex_69.Thm_AeadNoLeaksBoringssl_nonVacuous_v2
import Theorems.hex_fe.hex_15.Thm_AeadNoLeaksBoringssl_publicOkAll_ERR_get_error_clear_error_initOk
import Theorems.hex_a7.hex_60.Thm_AeadNoLeaksBoringssl_internalOkAll_ERR_put_error
import Theorems.hex_42.hex_d3.Thm_AeadNoLeaksBoringssl_internalOkAll_OPENSSL_malloc_free_v2
import Theorems.hex_23.hex_46.Thm_AeadNoLeaksBoringssl_internalOkAll_thread_local_destructor
import Theorems.hex_0c.hex_0d.Thm_AeadNoLeaksBoringssl_publicOkAll_queries
import Theorems.hex_b8.hex_cf.Thm_AeadNoLeaksBoringssl_publicOkAll_lifecycle_v2
import Theorems.hex_76.hex_d9.Thm_AeadNoLeaksBoringssl_publicOk_seal_family
import Theorems.hex_ec.hex_99.Thm_AeadNoLeaksBoringssl_publicOk_open_family_v2

open AeadNoLeaksBoringssl

theorem lift_internalOkAll {α : Type} {f : String} {s : Arm64.V2.Cpu → LibEnv → Arm64.Spec α}
    (h : internalOkAll f s) : internalOkAllV2 f s := ⟨h.1, fun c e x hx => h.2 c e x hx.1⟩

theorem lift_publicOkAll {α : Type} {f : String} {s : Arm64.V2.Cpu → LibEnv → Arm64.Spec α}
    (h : publicOkAll f s) : publicOkAllV2 f s := ⟨h.1, lift_internalOkAll h.2⟩

theorem lift_publicOk {α : Type} {f : String} {s : Arm64.V2.Cpu → LibEnv → Arm64.Spec α}
    (h : publicOk f s) : publicOkV2 f s := ⟨h.1, h.2.1, fun c e x hx => h.2.2 c e x hx.1⟩

theorem goalOk_noLeaks_v2_dev : GoalOkV2 := by
  have api : ∀ k, ApiOkV2 k repC := by
    intro k
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := AeadNoLeaksBoringssl.publicOkAll_queries k
    obtain ⟨l1, l2, l3, l4, l5, l6⟩ := AeadNoLeaksBoringssl.publicOkAll_lifecycle_v2 k
    obtain ⟨s1, s2, s3⟩ := AeadNoLeaksBoringssl.publicOk_seal_family k
    obtain ⟨o1, o2, o3, o4⟩ := AeadNoLeaksBoringssl.publicOk_open_family_v2 k
    exact ⟨lift_publicOkAll q1, lift_publicOkAll q2, lift_publicOkAll q3, lift_publicOkAll q4,
      lift_publicOkAll q5, l1, l5, l6, l2, l3, l4, lift_publicOk s3, o3, lift_publicOk s2, o4,
      lift_publicOk s1, o2, o1, lift_publicOkAll q6, lift_publicOkAll q7, lift_publicOkAll q8⟩
  obtain ⟨hget, hclr, hinit⟩ := AeadNoLeaksBoringssl.publicOkAll_ERR_get_error_clear_error_initOk
  obtain ⟨hmal, hfree⟩ := AeadNoLeaksBoringssl.internalOkAll_OPENSSL_malloc_free_v2
  exact ⟨AeadNoLeaksBoringssl.nonVacuous_v2, repC, hinit,
    ⟨lift_publicOkAll hget, lift_publicOkAll hclr,
      lift_internalOkAll AeadNoLeaksBoringssl.internalOkAll_ERR_put_error, hmal, hfree,
      lift_internalOkAll AeadNoLeaksBoringssl.internalOkAll_thread_local_destructor⟩,
    api .chacha, api .xchacha⟩

theorem solution : GoalOkV2 := goalOk_noLeaks_v2_dev
