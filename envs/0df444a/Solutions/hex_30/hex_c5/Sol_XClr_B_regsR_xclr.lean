-- Prove2me | solution 1 for XClr.B.regsR_xclr
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T16:53:34.204715+00:00
-- url     : https://prove2.me/submissions/ff87944d-bfbf-430a-bf9c-e7261da00486

import Lean
import Definitions.hex_a3.hex_b7.Def_ChachaPolyClear_Call
import Definitions.hex_5d.hex_be.Def_ChachaPolyCt_ErrQ
import Definitions.hex_f9.hex_17.Def_ChachaPolyCt_Glue
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_d4.hex_0d.Def_XClr000

section
-- module Solutions.XClr.B1K6
/-! # One kernel evaluation of the prefix (about 12 s per 78-step run): `regs_list1` -/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

theorem regs_list1 : (List.range 32).map (fun i => (Rg k1).read (BitVec.ofNat 5 i)) = RL := by
  decide +kernel

end XClr.B
end

section
-- module Solutions.XClr.B1K7
/-! # One kernel evaluation of the prefix (about 12 s per 78-step run): `regs_list2` -/

open Arm64 ChachaPolyCt Arm64Ct

set_option maxRecDepth 100000

namespace XClr.B

open Conc

theorem regs_list2 : (List.range 32).map (fun i => (Rg k2).read (BitVec.ofNat 5 i)) = RL := by
  decide +kernel

end XClr.B
end

section
-- module Solutions.XClr.B
/-!
# B: `EVP_AEAD_CTX_seal` on the two concrete states (`outer_reach`)

1. The 78 instructions from `EVP_AEAD_CTX_seal`'s entry to the XChaCha20 seal method's entry,
   evaluated per key in the kernel (`B1K*`): no stop on the way, equal and clean effects, and the
   method's entry state `Mst key` (`B1`).
2. The method (`method_reach`) on `pB` (`B4`), nested with `reach_nest'` (`D`).
3. The tails of `EVP_AEAD_CTX_sealv` and `EVP_AEAD_CTX_seal` (`B5`), whose only store is
   `*out_len`, away from the subkey; the subkey is the method's `MethOut.subkey` with the key and
   the zero nonce read at the method's entry (`B6`).
-/

open Arm64 ChachaPolyCt ChachaPolyClear Arm64Ct ChachaPolyBoringssl

set_option maxRecDepth 100000

namespace XClr.B

open Conc XQ789 XQ791

theorem regsR_xclr_oai (b : Bool) :
    (List.range 32).map (fun i => (Rg (kk b)).read (BitVec.ofNat 5 i)) = RL := by
  cases b
  · exact regs_list1
  · exact regs_list2

end XClr.B
end

theorem solution : type_of% @XClr.B.regsR_xclr_oai := @XClr.B.regsR_xclr_oai
