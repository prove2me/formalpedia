-- Prove2me | solution 1 for Q794N.grw_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:39:53.325423+00:00
-- url     : https://prove2.me/submissions/9aa1b6f3-cccc-4e5d-b6af-61713c0b0543

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_bd.hex_28.Thm_Q772_toNat_add_of_q809l
import Theorems.hex_61.hex_40.Thm_Q794N_gadd_q809l

section
-- module Solutions.Q809L.Q772.Wrote
open Arm64 ChachaPolyCt

namespace Q772

theorem isRw_congr {m m' : Memory} {a : BitVec 64}
    (h : m'.perm a = m.perm a ∧ m'.vmMeta a = m.vmMeta a) (hm : IsRw m a) : IsRw m' a := by
  refine ⟨h.1.trans hm.1, ?_⟩
  obtain ⟨hp, hv⟩ := h
  obtain ⟨hp0, h2⟩ := hm
  unfold Mem.perm at hp hp0
  unfold Mem.vmMeta at hv
  unfold Mem.metaReadable at h2 ⊢
  rcases hc : m.cells a with _ | ⟨_ | ⟨p0, v0⟩, b0⟩ <;> rw [hc] at hp hp0 hv h2 <;> simp at hp0
  rcases hc' : m'.cells a with _ | ⟨_ | ⟨p1, v1⟩, b1⟩ <;> rw [hc'] at hp hv <;> simp at hp hv
  simp only [] at h2 ⊢
  rw [hv]; exact h2


theorem Wrote.isRw {A : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m') {x : BitVec 64}
    (hx : IsRw m x) : IsRw m' x := isRw_congr ⟨h.perm x, h.vm x⟩ hx


end Q772
end

section
-- module Solutions.Q809L.Q794N.Inv512
/-!
# q794n: invariants of the 512-byte loop

The loop keeps `sp = F - 128`: `G = F - 128` holds the rows `A, B, C` (and, during a pass, the
counter rows `D` of the first three NEON blocks); `F .. F + 64` the saved `d8 .. d15`.

The shared shape `Sh` is kept at a virtual view `shv out inp (rv E F) j m` (the frame as the
256-byte path keeps it) with only the memory real.
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772 Q772.Poly Q783.ChN

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace Q794N

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

section
variable {E : Bool → State} {F lo out inp : BitVec 64} {n : Nat}

/-- Stack addresses of the 512-byte frame. -/
theorem gtn (hlo : 128 ≤ F.toNat) (c : Nat) (hc : c < 288) (fs : F.toNat + 160 < 2 ^ 64) :
    (F - 128#64 + BitVec.ofNat 64 c).toNat = F.toNat - 128 + c := by
  have e : (F - 128#64).toNat = F.toNat - 128 := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
  rw [toNat_add_of_q809l _ _ (by omega), e]

theorem gstk (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (c : Nat) (hc : c < 288) :
    stackBelow lo (F + 160#64) (F - 128#64 + BitVec.ofNat 64 c) := by
  have fs := X.fsz
  show lo.toNat ≤ _ ∧ _ < (F + BitVec.ofNat 64 160).toNat
  rw [gtn (by omega) c hc fs, toNat_add_of_q809l _ _ (by omega)]; omega

/-- Writable stack bytes of the 512-byte frame. -/
theorem grw_q809l_oai (X : Cx E F lo out inp n) (hlo : lo.toNat + 128 ≤ F.toNat) (b : Bool) {m : Memory}
    (w : Wrote (Ar F lo out n) (E b).mem m) (c len : Nat) (h : c + len ≤ 288) :
    RwN m (F - 128#64 + BitVec.ofNat 64 c) len := fun t ht => by
  rw [gadd_q809l]; exact w.isRw (X.srw b _ (gstk X hlo _ (by omega)))

end

end Q794N
end

theorem solution : type_of% @Q794N.grw_q809l_oai := @Q794N.grw_q809l_oai
