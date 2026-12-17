-- Prove2me | Definitions.hex_cb.hex_8d.Def_Q854S002
-- name    : Q854S002
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-17T18:47:07.73271+00:00
-- url     : https://prove2.me/theorems/cb8d434c-f84b-5c48-bb0c-4de670dc7e37
-- title:
--   Definitions bundle Q854S002
-- statement:
--   A definitions bundle of the split of the formal proof of `ChachaPolyCt.startOk_and_exitOk_v2`, carved for this platform from the Lean development *Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved* by the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model). The declarations and their proofs are that development's. It formalizes the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64. It compiles with Lean 4.33.1 and Mathlib 0df444a.
--
--   **Contents.** It holds 1 declaration of that development: 1 definition. The definitions and types are `Q770.exitTrace`.
--
--   **Sources.** They come from these modules of the development, in whole or in part: `Q770.ExitOk`.
--
--   **Imports.** It imports the published bundles `Def_Arm64v080Ct_Lib`, `Def_ChachaPolyCt_Calls`, `Def_ChachaPolyCt_Driver`, `Def_ChachaPolyCt_ErrQ`, `Def_ChachaPolyCt_Heap`, `Def_ChachaPolyCt_Heap_v2`, `Def_ChachaPolyCt_Ossl` and `Def_ChachaPolyCt_Sys`.
--
--   **Imported by** (directly, in this split): the statement `Q770.exit_run_q854s`; the proofs of `ChachaPolyCt.startOk_and_exitOk_v2` and `Q770.exit_run_q854s`.
-- source:
--   the submitter, written with Claude (symbolic execution of musl's static startup and exit path in the driver binary on the arm64-semantics v0.80.0 model), Machine-code proof of startup and exit (startOk_and_exitOk_v2) of the BoringSSL ChaCha20-Poly1305 constant-time mission (AArch64, arm64-semantics v0.80.0), carved; ported: q807's startup/exit development, ported to the heap-repair (_v2) statements and the published instance layer; after the milestone ChachaPolyCt.startOk_and_exitOk_v2 of the prove2.me mission on BoringSSL ChaCha20-Poly1305 API constant time on AArch64; definitions carved from that development

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls
import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_6c.hex_4f.Def_ChachaPolyCt_Ossl
import Definitions.hex_44.hex_4c.Def_ChachaPolyCt_Sys

section
-- module Solutions.Q854S.Q770.ExitOk
/-!
# M5: `exit` on the driver binary (q770)
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Q770

/-! ## More instruction forms -/

/-! ## Flags, extensions and little-endian reads -/

/-! ## The path -/

noncomputable def exitTrace (sp0 code : BitVec 64) : List Effect :=
    .pc 0x100b1b8#64 :: [.memWrite (sp0 + 0xffffffffffffffe0#64) 8, .memWrite (sp0 + 0xffffffffffffffe8#64) 8] ++
    (.pc 0x100b1bc#64 :: [] ++
    (.pc 0x100b1c0#64 :: [.memWrite (sp0 + 0xfffffffffffffff0#64) 8] ++
    (.pc 0x100b1c4#64 :: [] ++
    (.pc 0x100b1c8#64 :: [] ++
    (.pc 0x100b178#64 :: [] ++
    (.pc 0x100b1cc#64 :: [] ++
    (.pc 0x100b17c#64 :: [.memWrite (sp0 + 0xffffffffffffffc0#64) 8, .memWrite (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100b180#64 :: [] ++
    (.pc 0x100b184#64 :: [.memWrite (sp0 + 0xffffffffffffffd0#64) 8, .memWrite (sp0 + 0xffffffffffffffd8#64) 8] ++
    (.pc 0x100b188#64 :: [] ++
    (.pc 0x100b18c#64 :: [] ++
    (.pc 0x100b190#64 :: [.memRead 0x100fe68#64 8] ++
    (.pc 0x100b194#64 :: [.memRead 0x100fe70#64 8] ++
    (.pc 0x100b198#64 :: [] ++
    (.pc 0x100b19c#64 :: [] ++
    (.pc 0x100b1ac#64 :: [.memRead (sp0 + 0xffffffffffffffd0#64) 8, .memRead (sp0 + 0xffffffffffffffd8#64) 8] ++
    (.pc 0x100b1b0#64 :: [.memRead (sp0 + 0xffffffffffffffc0#64) 8, .memRead (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100b1b4#64 :: [] ++
    (.pc 0x100ee00#64 :: [.memWrite (sp0 + 0xffffffffffffffd0#64) 8, .memWrite (sp0 + 0xffffffffffffffd8#64) 8] ++
    (.pc 0x100ee04#64 :: [] ++
    (.pc 0x100ee08#64 :: [.memRead (sp0 + 0xffffffffffffffd0#64) 8, .memRead (sp0 + 0xffffffffffffffd8#64) 8] ++
    (.pc 0x100ee0c#64 :: [] ++
    (.pc 0x100b1d0#64 :: [] ++
    (.pc 0x100d4c4#64 :: [.memWrite (sp0 + 0xffffffffffffffc0#64) 8, .memWrite (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100d4c8#64 :: [] ++
    (.pc 0x100d4cc#64 :: [.memWrite (sp0 + 0xffffffffffffffd0#64) 8] ++
    (.pc 0x100d4d0#64 :: [] ++
    (.pc 0x100d648#64 :: [.memWrite (sp0 + 0xffffffffffffffb0#64) 8, .memWrite (sp0 + 0xffffffffffffffb8#64) 8] ++
    (.pc 0x100d64c#64 :: [] ++
    (.pc 0x100d650#64 :: [] ++
    (.pc 0x100d654#64 :: [] ++
    (.pc 0x100d658#64 :: [] ++
    (.pc 0x100daa0#64 :: [] ++
    (.pc 0x100daa4#64 :: [] ++
    (.pc 0x100daa8#64 :: [] ++
    (.pc 0x100daac#64 :: [] ++
    (.pc 0x100dab0#64 :: [.memRead 0x1010f7b#64 1] ++
    (.pc 0x100dab4#64 :: [] ++
    (.pc 0x100dab8#64 :: [] ++
    (.pc 0x100db38#64 :: [] ++
    (.pc 0x100d65c#64 :: [.memRead (sp0 + 0xffffffffffffffb0#64) 8, .memRead (sp0 + 0xffffffffffffffb8#64) 8] ++
    (.pc 0x100d660#64 :: [] ++
    (.pc 0x100d664#64 :: [] ++
    (.pc 0x100d668#64 :: [] ++
    (.pc 0x100d4d4#64 :: [.memRead 0x10115c8#64 8] ++
    (.pc 0x100d4d8#64 :: [] ++
    (.pc 0x100d4dc#64 :: [] ++
    (.pc 0x100d4ec#64 :: [] ++
    (.pc 0x100d4f0#64 :: [.memRead 0x10115c0#64 8] ++
    (.pc 0x100d4f4#64 :: [] ++
    (.pc 0x100d440#64 :: [] ++
    (.pc 0x100d4c0#64 :: [] ++
    (.pc 0x100d4f8#64 :: [] ++
    (.pc 0x100d4fc#64 :: [.memRead 0x10115b8#64 8] ++
    (.pc 0x100d500#64 :: [] ++
    (.pc 0x100d440#64 :: [] ++
    (.pc 0x100d4c0#64 :: [] ++
    (.pc 0x100d504#64 :: [] ++
    (.pc 0x100d508#64 :: [.memRead (sp0 + 0xffffffffffffffd0#64) 8] ++
    (.pc 0x100d50c#64 :: [.memRead (sp0 + 0xffffffffffffffc0#64) 8, .memRead (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100d510#64 :: [.memRead 0x1010f60#64 8] ++
    (.pc 0x100d514#64 :: [] ++
    (.pc 0x100d440#64 :: [] ++
    (.pc 0x100d444#64 :: [.memWrite (sp0 + 0xffffffffffffffc0#64) 8, .memWrite (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100d448#64 :: [] ++
    (.pc 0x100d44c#64 :: [.memWrite (sp0 + 0xffffffffffffffd0#64) 8] ++
    (.pc 0x100d450#64 :: [] ++
    (.pc 0x100d454#64 :: [.memRead 0x1010f04#64 4] ++
    (.pc 0x100d458#64 :: [] ++
    (.pc 0x100d45c#64 :: [.memRead 0x1010ea0#64 8] ++
    (.pc 0x100d460#64 :: [.memRead 0x1010eb0#64 8] ++
    (.pc 0x100d464#64 :: [] ++
    (.pc 0x100d468#64 :: [] ++
    (.pc 0x100d480#64 :: [.memRead 0x1010e80#64 8, .memRead 0x1010e88#64 8] ++
    (.pc 0x100d484#64 :: [] ++
    (.pc 0x100d488#64 :: [] ++
    (.pc 0x100d4b4#64 :: [.memRead (sp0 + 0xffffffffffffffd0#64) 8] ++
    (.pc 0x100d4b8#64 :: [.memRead (sp0 + 0xffffffffffffffc0#64) 8, .memRead (sp0 + 0xffffffffffffffc8#64) 8] ++
    (.pc 0x100d4bc#64 :: [] ++
    (.pc 0x100b1d4#64 :: [] ++
    (.pc 0x100b1d8#64 :: [] ++
    (.pc 0x100b1dc#64 :: [] ++
    (.pc 0x100b1e0#64 :: [] ++
    (.pc 0x100b1e4#64 :: [] ++
    ([.pc 0x100b1e8#64, .svcObs 94#64 [code], .syscall (.exit code)])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-! ## The contract -/

end Q770
end


