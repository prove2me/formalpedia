-- Prove2me | Definitions.hex_63.hex_ac.Def_Mavis_Probe_E805bImportListNoThm
-- name    : Mavis_Probe_E805bImportListNoThm
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T01:19:25.473642+00:00
-- url     : https://prove2.me/theorems/63ac8320-1d76-5ce1-9b9b-d96dce7e78cd
-- title:
--   Probe: the E805b import list without the two Proved theorem modules
-- statement:
--   Instrumentation card. It reproduces, in a trivial body, the exact import list of the peer card that fails to compile with unknown-namespace errors: the platform cards Definitions.Def_YuQ9_E798, Definitions.Def_YuQ9_E804, Definitions.Def_YuHalf_C2003, Definitions.Def_YuHalf_C2006 and Definitions.Def_YuQ9_E805a, together with the two Proved platform theorem modules Theorems.Thm_YuHalf_yuHalfFullBounded and Theorems.Thm_YuHalf_yuHalfFullBoundedEq. The body opens the namespace YuQ9.Spec and declares a trivial proposition, so the card compiles if and only if the namespace resolves inside that closure. Publishing this card shows that the import list is harmless and the fault lies in the body of the failing card; failing shows that the import list alone destroys namespace resolution inside the compiler.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

import Definitions.hex_1e.hex_7d.Def_YuQ9_E798
import Definitions.hex_5c.hex_0f.Def_YuQ9_E804
import Definitions.hex_58.hex_4f.Def_YuHalf_C2003
import Definitions.hex_9a.hex_20.Def_YuHalf_C2006
import Definitions.hex_29.hex_d5.Def_YuQ9_E805a

open YuQ9.Spec

/-- Probe P5.  The same import list as P4 but with the two Proved theorem modules
    removed.  This is the control for P4: P4 minus P5 isolates the theorem-module
    import as the only difference. -/
def probeE805bImportListNoThm : Prop := True


