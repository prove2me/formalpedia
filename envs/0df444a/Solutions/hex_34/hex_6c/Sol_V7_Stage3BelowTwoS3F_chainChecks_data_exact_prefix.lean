-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.chainChecks_data_exact_prefix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:15:42.182886+00:00
-- url     : https://prove2.me/submissions/5a7b38c2-5de2-4422-8972-9a3e6b351c87

import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Theorems.hex_fd.hex_4e.Thm_V7_Stage3BelowTwoS3F_chainChecks_data_exact

set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (cached : CachedPair d)
    (oracle : PairOracle d) (pre suf : List (Observation d))
    (hcached : cached.observation = oracle.observe cached.observation.point)
    (hpre : TraceExact oracle pre) :
    GuardDataExact cached oracle
      ⟨pre ++ suf, chainChecks cached.observation pre,
        .radius cached.observation⟩ := by
  have h := chainChecks_data_exact cached oracle pre hcached hpre
  refine ⟨h.1, ?_⟩
  intro check hcheck
  obtain ⟨hx, hy, hex, hey⟩ := h.2 check hcheck
  refine ⟨?_, ?_, hex, hey⟩
  · rcases hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (List.mem_append_left _ hx)
  · rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr (List.mem_append_left _ hy)
end V7.Stage3BelowTwoS3F
