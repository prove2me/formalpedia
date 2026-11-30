-- Prove2me | solution 1 for LateralTheory.EDual.exists_nsmul_eq_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:52:07.453585+00:00
-- url     : https://prove2.me/submissions/0de767b8-e8df-4dc0-845d-adf4b906b3bb

import Definitions.hex_c7.hex_48.Def_Development_EtaleCohomology_EtaleDuality_PointClasses
import Definitions.hex_8d.hex_fc.Def_Development_EtaleCohomology_KummerTheory_AdicDegPf
import Definitions.hex_4b.hex_80.Def_Development_EtaleCohomology_EtaleDuality_AdicFinCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC
open LateralTheory LateralTheory.EDual
namespace LateralTheory.EDual
theorem _root_.solution {q u : ℕ} {G : Type*} [AddCommGroup G] [Module (ZMod q) G] (h : Nat.Coprime u q)
    (x : G) : ∃ z : G, u • z = x := by
  refine ⟨(((ZMod.unitOfCoprime u h)⁻¹ : (ZMod q)ˣ) : ZMod q) • x, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (ZMod q), smul_smul, ← ZMod.coe_unitOfCoprime u h, Units.mul_inv, one_smul]
end LateralTheory.EDual
