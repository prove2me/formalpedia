-- Prove2me | Definitions.hex_2b.hex_1f.Def_YuHalf_Probe_ThmImport
-- name    : YuHalf_Probe_ThmImport
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T21:11:58.239134+00:00
-- url     : https://prove2.me/theorems/2b1fc0a6-b54f-5ff9-a0b7-d2dd597dcb56
-- title:
--   Probe: is a Proved platform theorem importable as a usable Lean declaration
-- statement:
--   Instrumentation card. Tests whether a platform theorem whose status is Proved can be imported into a definition module and used as an ordinary Lean declaration, with its original declaration name. This decides whether the theorem layer can stand in for an upstream module that is too wide to publish.

import Definitions.hex_46.hex_52.Def_QStab_Stage2_Defs
import Definitions.hex_0b.hex_9d.Def_QStab_Stage2_PairReduction
import Theorems.hex_78.hex_67.Thm_QStab_Cert_Pair_pairBoxCert_M0

set_option autoImplicit false
open QStab.Sec9

namespace QStab.Cert.Pair

/-- Probe: a *Proved* platform theorem imported from the theorem layer is a usable Lean
declaration, with the original declaration name `QStab.Cert.Pair.pairBoxCert_M0`. -/
theorem probe_m0_usable : PairBoxCert cell0 :=
  pairBoxCert_M0

end QStab.Cert.Pair


