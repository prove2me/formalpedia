-- Prove2me | Definitions.hex_90.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_PartB
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_PartB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T14:07:36.20397+00:00
-- url     : https://prove2.me/theorems/9048b94a-f3da-5312-9c14-5de4804c80ca
-- title:
--   Part B
-- statement:
--   Definitions and structural lemmas for Part B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LayeredIsomorphisms/PartB.lean

import Mathlib
import Definitions.hex_46.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_SecondBound
import Definitions.hex_6b.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CMFieldExponentialBounds_AbelianFieldHasMuIffExistsPrimitiveRoot
import Definitions.hex_8e.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_ShaLenEqShaInv
import Definitions.hex_aa.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Exc
import Definitions.hex_2f.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layerex
import Definitions.hex_92.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_EquivOfRange
import Definitions.hex_a8.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Layeriso
import Definitions.hex_d5.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Point2
import Definitions.hex_59.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Vvat
import Definitions.hex_e3.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LayeredIsomorphisms_Final
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.GaloisCohomology UpperTheory.Top UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Win


