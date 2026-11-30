-- Prove2me | solution 1 for GlobalTheory.DerExt.Dext_isDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:10.69494+00:00
-- url     : https://prove2.me/submissions/54177b8a-83f6-4339-8eba-48717482a740

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationModIntegralExtensionPCube
import Theorems.hex_1c.hex_8c.Thm_GlobalTheory_DerExt_Dext_mul
import Theorems.hex_69.hex_e4.Thm_GlobalTheory_DerExt_Dext_add
import Theorems.hex_8a.hex_eb.Thm_GlobalTheory_DerExt_Dext_B
import Theorems.hex_8c.hex_e8.Thm_GlobalTheory_KumDlog_int_add
import Theorems.hex_cb.hex_84.Thm_GlobalTheory_KumDlog_int_congr
import Theorems.hex_9d.hex_d3.Thm_GlobalTheory_KumDlog_int_mul
import Theorems.hex_ec.hex_e3.Thm_GlobalTheory_KumDlog_int_nat
import Theorems.hex_c2.hex_7b.Thm_GlobalTheory_KumDlog_int_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DerExt
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
variable {ι : Type} [Fintype ι]
variable {B C : Subalgebra (O0 p) Ω} {u v : ι → Ω} {tr : Ω → Ω} {d : Ω → Ω}
namespace GlobalTheory.DerExt
theorem _root_.solution (h : DualData B C u v tr) (hd : IsDer B d) : IsDer C (Dext p u v tr d) :=
  ⟨fun x hx y hy => Dext_add h hd hx hy, fun x hx y hy => Dext_mul h hd hx hy,
   fun c => int_congr (int_add (Dext_B h hd (B.algebraMap_mem c))
     (int_mul (int_pow (int_nat p) 3) (hd.2.2 c))) (by ring)⟩
end GlobalTheory.DerExt
