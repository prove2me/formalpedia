-- Prove2me | Definitions.hex_06.hex_c7.Def_LCSEGA
-- name    : LCSEGA
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T11:49:47.727634+00:00
-- url     : https://prove2.me/theorems/06c7cc13-cbd1-594c-baa3-b7809d07bc3e
-- title:
--   RSBounds mobius003 port LCSEGA
-- statement:
--   Mechanical port of 0 modules of Helfgott's RSBounds formalization of the note `mobius003.tex` (explicit bound |sum mu(n)/n| <= 0.03/log x for x >= 11815). Sorry-free. The only macro in the whole dependency closure was expanded by hand, since the platform disallows metaprogramming. RS chain base: LCSEGA
-- source:
--   Garald1/RSBounds @  ::

import Mathlib
import Definitions.hex_3c.hex_64.Def_LCERTDEFS
import Definitions.hex_e2.hex_ff.Def_LCERTSTATES
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/


/-!
# Kernel checks of segments 1–19 (`n` from 1 to 5623)
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert

theorem seg1 : checkSeg st0 st1 = true := by decide +kernel

theorem seg2 : checkSeg st1 st2 = true := by decide +kernel

theorem seg3 : checkSeg st2 st3 = true := by decide +kernel

theorem seg4 : checkSeg st3 st4 = true := by decide +kernel

theorem seg5 : checkSeg st4 st5 = true := by decide +kernel

theorem seg6 : checkSeg st5 st6 = true := by decide +kernel

theorem seg7 : checkSeg st6 st7 = true := by decide +kernel

theorem seg8 : checkSeg st7 st8 = true := by decide +kernel

theorem seg9 : checkSeg st8 st9 = true := by decide +kernel

theorem seg10 : checkSeg st9 st10 = true := by decide +kernel

theorem seg11 : checkSeg st10 st11 = true := by decide +kernel

theorem seg12 : checkSeg st11 st12 = true := by decide +kernel

theorem seg13 : checkSeg st12 st13 = true := by decide +kernel

theorem seg14 : checkSeg st13 st14 = true := by decide +kernel

theorem seg15 : checkSeg st14 st15 = true := by decide +kernel

theorem seg16 : checkSeg st15 st16 = true := by decide +kernel

theorem seg17 : checkSeg st16 st17 = true := by decide +kernel

theorem seg18 : checkSeg st17 st18 = true := by decide +kernel

theorem seg19 : checkSeg st18 st19 = true := by decide +kernel

end TernaryGoldbach.RSBounds.LambdaInputs.Cert

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/


/-!
# Kernel checks of segments 20–38 (`n` from 5623 to 53248)
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert

theorem seg20 : checkSeg st19 st20 = true := by decide +kernel

theorem seg21 : checkSeg st20 st21 = true := by decide +kernel

theorem seg22 : checkSeg st21 st22 = true := by decide +kernel

theorem seg23 : checkSeg st22 st23 = true := by decide +kernel

theorem seg24 : checkSeg st23 st24 = true := by decide +kernel

theorem seg25 : checkSeg st24 st25 = true := by decide +kernel

theorem seg26 : checkSeg st25 st26 = true := by decide +kernel

theorem seg27 : checkSeg st26 st27 = true := by decide +kernel

theorem seg28 : checkSeg st27 st28 = true := by decide +kernel

theorem seg29 : checkSeg st28 st29 = true := by decide +kernel

theorem seg30 : checkSeg st29 st30 = true := by decide +kernel

theorem seg31 : checkSeg st30 st31 = true := by decide +kernel

theorem seg32 : checkSeg st31 st32 = true := by decide +kernel

theorem seg33 : checkSeg st32 st33 = true := by decide +kernel

theorem seg34 : checkSeg st33 st34 = true := by decide +kernel

theorem seg35 : checkSeg st34 st35 = true := by decide +kernel

theorem seg36 : checkSeg st35 st36 = true := by decide +kernel

theorem seg37 : checkSeg st36 st37 = true := by decide +kernel

theorem seg38 : checkSeg st37 st38 = true := by decide +kernel

end TernaryGoldbach.RSBounds.LambdaInputs.Cert

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/


/-!
# Kernel checks of segments 39–57 (`n` from 53248 to 118784)
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert

theorem seg39 : checkSeg st38 st39 = true := by decide +kernel

theorem seg40 : checkSeg st39 st40 = true := by decide +kernel

theorem seg41 : checkSeg st40 st41 = true := by decide +kernel

theorem seg42 : checkSeg st41 st42 = true := by decide +kernel

theorem seg43 : checkSeg st42 st43 = true := by decide +kernel

theorem seg44 : checkSeg st43 st44 = true := by decide +kernel

theorem seg45 : checkSeg st44 st45 = true := by decide +kernel

theorem seg46 : checkSeg st45 st46 = true := by decide +kernel

theorem seg47 : checkSeg st46 st47 = true := by decide +kernel

theorem seg48 : checkSeg st47 st48 = true := by decide +kernel

theorem seg49 : checkSeg st48 st49 = true := by decide +kernel

theorem seg50 : checkSeg st49 st50 = true := by decide +kernel

theorem seg51 : checkSeg st50 st51 = true := by decide +kernel

theorem seg52 : checkSeg st51 st52 = true := by decide +kernel

theorem seg53 : checkSeg st52 st53 = true := by decide +kernel

theorem seg54 : checkSeg st53 st54 = true := by decide +kernel

theorem seg55 : checkSeg st54 st55 = true := by decide +kernel

theorem seg56 : checkSeg st55 st56 = true := by decide +kernel

theorem seg57 : checkSeg st56 st57 = true := by decide +kernel

end TernaryGoldbach.RSBounds.LambdaInputs.Cert

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/


/-!
# Kernel checks of segments 58–76 (`n` from 118784 to 188416)
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert

theorem seg58 : checkSeg st57 st58 = true := by decide +kernel

theorem seg59 : checkSeg st58 st59 = true := by decide +kernel

theorem seg60 : checkSeg st59 st60 = true := by decide +kernel

theorem seg61 : checkSeg st60 st61 = true := by decide +kernel

theorem seg62 : checkSeg st61 st62 = true := by decide +kernel

theorem seg63 : checkSeg st62 st63 = true := by decide +kernel

theorem seg64 : checkSeg st63 st64 = true := by decide +kernel

theorem seg65 : checkSeg st64 st65 = true := by decide +kernel

theorem seg66 : checkSeg st65 st66 = true := by decide +kernel

theorem seg67 : checkSeg st66 st67 = true := by decide +kernel

theorem seg68 : checkSeg st67 st68 = true := by decide +kernel

theorem seg69 : checkSeg st68 st69 = true := by decide +kernel

theorem seg70 : checkSeg st69 st70 = true := by decide +kernel

theorem seg71 : checkSeg st70 st71 = true := by decide +kernel

theorem seg72 : checkSeg st71 st72 = true := by decide +kernel

theorem seg73 : checkSeg st72 st73 = true := by decide +kernel

theorem seg74 : checkSeg st73 st74 = true := by decide +kernel

theorem seg75 : checkSeg st74 st75 = true := by decide +kernel

theorem seg76 : checkSeg st75 st76 = true := by decide +kernel

end TernaryGoldbach.RSBounds.LambdaInputs.Cert

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/


/-!
# Kernel checks of segments 77–95 (`n` from 188416 to 262144)
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert

theorem seg77 : checkSeg st76 st77 = true := by decide +kernel

theorem seg78 : checkSeg st77 st78 = true := by decide +kernel

theorem seg79 : checkSeg st78 st79 = true := by decide +kernel

theorem seg80 : checkSeg st79 st80 = true := by decide +kernel

theorem seg81 : checkSeg st80 st81 = true := by decide +kernel

theorem seg82 : checkSeg st81 st82 = true := by decide +kernel

theorem seg83 : checkSeg st82 st83 = true := by decide +kernel

theorem seg84 : checkSeg st83 st84 = true := by decide +kernel

theorem seg85 : checkSeg st84 st85 = true := by decide +kernel

theorem seg86 : checkSeg st85 st86 = true := by decide +kernel

theorem seg87 : checkSeg st86 st87 = true := by decide +kernel

theorem seg88 : checkSeg st87 st88 = true := by decide +kernel

theorem seg89 : checkSeg st88 st89 = true := by decide +kernel

theorem seg90 : checkSeg st89 st90 = true := by decide +kernel

theorem seg91 : checkSeg st90 st91 = true := by decide +kernel

theorem seg92 : checkSeg st91 st92 = true := by decide +kernel

theorem seg93 : checkSeg st92 st93 = true := by decide +kernel

theorem seg94 : checkSeg st93 st94 = true := by decide +kernel

theorem seg95 : checkSeg st94 st95 = true := by decide +kernel

end TernaryGoldbach.RSBounds.LambdaInputs.Cert

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/


/-!
# Kernel checks of segments 96–114 (`n` from 262144 to 335872)
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert

theorem seg96 : checkSeg st95 st96 = true := by decide +kernel

theorem seg97 : checkSeg st96 st97 = true := by decide +kernel

theorem seg98 : checkSeg st97 st98 = true := by decide +kernel

theorem seg99 : checkSeg st98 st99 = true := by decide +kernel

theorem seg100 : checkSeg st99 st100 = true := by decide +kernel

theorem seg101 : checkSeg st100 st101 = true := by decide +kernel

theorem seg102 : checkSeg st101 st102 = true := by decide +kernel

theorem seg103 : checkSeg st102 st103 = true := by decide +kernel

theorem seg104 : checkSeg st103 st104 = true := by decide +kernel

theorem seg105 : checkSeg st104 st105 = true := by decide +kernel

theorem seg106 : checkSeg st105 st106 = true := by decide +kernel

theorem seg107 : checkSeg st106 st107 = true := by decide +kernel

theorem seg108 : checkSeg st107 st108 = true := by decide +kernel

theorem seg109 : checkSeg st108 st109 = true := by decide +kernel

theorem seg110 : checkSeg st109 st110 = true := by decide +kernel

theorem seg111 : checkSeg st110 st111 = true := by decide +kernel

theorem seg112 : checkSeg st111 st112 = true := by decide +kernel

theorem seg113 : checkSeg st112 st113 = true := by decide +kernel

theorem seg114 : checkSeg st113 st114 = true := by decide +kernel

end TernaryGoldbach.RSBounds.LambdaInputs.Cert

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/


/-!
# Kernel checks of segments 115–133 (`n` from 335872 to 413696)
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert

theorem seg115 : checkSeg st114 st115 = true := by decide +kernel

theorem seg116 : checkSeg st115 st116 = true := by decide +kernel

theorem seg117 : checkSeg st116 st117 = true := by decide +kernel

theorem seg118 : checkSeg st117 st118 = true := by decide +kernel

theorem seg119 : checkSeg st118 st119 = true := by decide +kernel

theorem seg120 : checkSeg st119 st120 = true := by decide +kernel

theorem seg121 : checkSeg st120 st121 = true := by decide +kernel

theorem seg122 : checkSeg st121 st122 = true := by decide +kernel

theorem seg123 : checkSeg st122 st123 = true := by decide +kernel

theorem seg124 : checkSeg st123 st124 = true := by decide +kernel

theorem seg125 : checkSeg st124 st125 = true := by decide +kernel

theorem seg126 : checkSeg st125 st126 = true := by decide +kernel

theorem seg127 : checkSeg st126 st127 = true := by decide +kernel

theorem seg128 : checkSeg st127 st128 = true := by decide +kernel

theorem seg129 : checkSeg st128 st129 = true := by decide +kernel

theorem seg130 : checkSeg st129 st130 = true := by decide +kernel

theorem seg131 : checkSeg st130 st131 = true := by decide +kernel

theorem seg132 : checkSeg st131 st132 = true := by decide +kernel

theorem seg133 : checkSeg st132 st133 = true := by decide +kernel

end TernaryGoldbach.RSBounds.LambdaInputs.Cert

/-
Copyright (c) 2026 Harald Andrés Helfgott. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Andrés Helfgott, Claude
-/


/-!
# Kernel checks of segments 134–152 (`n` from 413696 to 487424)
-/

namespace TernaryGoldbach.RSBounds.LambdaInputs.Cert

theorem seg134 : checkSeg st133 st134 = true := by decide +kernel

theorem seg135 : checkSeg st134 st135 = true := by decide +kernel

theorem seg136 : checkSeg st135 st136 = true := by decide +kernel

theorem seg137 : checkSeg st136 st137 = true := by decide +kernel

theorem seg138 : checkSeg st137 st138 = true := by decide +kernel

theorem seg139 : checkSeg st138 st139 = true := by decide +kernel

theorem seg140 : checkSeg st139 st140 = true := by decide +kernel

theorem seg141 : checkSeg st140 st141 = true := by decide +kernel

theorem seg142 : checkSeg st141 st142 = true := by decide +kernel

theorem seg143 : checkSeg st142 st143 = true := by decide +kernel

theorem seg144 : checkSeg st143 st144 = true := by decide +kernel

theorem seg145 : checkSeg st144 st145 = true := by decide +kernel

theorem seg146 : checkSeg st145 st146 = true := by decide +kernel

theorem seg147 : checkSeg st146 st147 = true := by decide +kernel

theorem seg148 : checkSeg st147 st148 = true := by decide +kernel

theorem seg149 : checkSeg st148 st149 = true := by decide +kernel

theorem seg150 : checkSeg st149 st150 = true := by decide +kernel

theorem seg151 : checkSeg st150 st151 = true := by decide +kernel

theorem seg152 : checkSeg st151 st152 = true := by decide +kernel

end TernaryGoldbach.RSBounds.LambdaInputs.Cert


