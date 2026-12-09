-- Prove2me | solution 1 for DynBrooks.build_changing_bank_writes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:55:56.971455+00:00
-- url     : https://prove2.me/submissions/c47a3e72-38ee-4d6a-aab0-f418ce867ae4

import Theorems.hex_9c.hex_5e.Thm_DynBrooks_assemble_physical_bank_changes
import Theorems.hex_68.hex_4e.Thm_DynBrooks_verify_physical_bank_insert
import Theorems.hex_03.hex_c1.Thm_DynBrooks_verify_physical_bank_erase
import Theorems.hex_3f.hex_54.Thm_DynBrooks_shared_bank_write_plan
import Theorems.hex_f4.hex_7a.Thm_DynBrooks_scan_raw_bank_page
import Definitions.hex_01.hex_f1.Def_DynApproxIdx_Main_UnsignedCompare

open DynBrooks

theorem solution (_hcmp : DynApproxIdx.Main.UnsignedCompareSpec) (_hfetch : SparseFetchSpec)
    (hput : PackedPutSpec) (_hmove : RelocatePageSpec) (hrepair : TournamentRepairRAMSpec)
    (hopen : PackedPageAllocationSpec) (hclose : PackedPageReclamationSpec)
    (hrows : SharedPageTournamentSpec) (hstorage : SharedBankStorageSpec)
    (hminimum : RawBankPageMinimumSpec) : ∀ R B, Nonempty (ChangingBankWrites R B) := by
  have plan := shared_bank_write_plan hrows hclose
  have grow := verify_physical_bank_insert hput hrepair hopen hstorage hminimum plan
  have erase := verify_physical_bank_erase hput hrepair hclose hstorage hminimum scan_raw_bank_page plan
  intro R B
  exact assemble_physical_bank_changes R B (grow R B) (erase R B)
