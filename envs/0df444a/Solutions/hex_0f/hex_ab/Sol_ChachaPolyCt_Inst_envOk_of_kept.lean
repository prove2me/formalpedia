-- Prove2me | solution 1 for ChachaPolyCt.Inst.envOk_of_kept
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T11:18:44.304491+00:00
-- url     : https://prove2.me/submissions/a25849a7-04ea-450d-82fa-0ad9cea39047

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

section
section
/-!
# Instance layer, part A: the loaded image, the shared environment, the static layout

Development copies (`*_dev`) of the statements `ChachaPolyCt.Inst.*` about `ImageLoaded`, code at
`0x1001000`, `EnvOk`/`EnvKept`, the image's fixed static regions and the return-site table.
Lifted from q770 (Env), q772 (Common), q789 (Compose, SealErrBase), q793, q794 (Bridge) and
q812 (Wrap, Calloc4, ReallocC, Frame2, AllocMetaV3_A, Realloc3W).
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace ChachaPolyCt.Inst

/-! ## Helpers -/

theorem h_metaReadable_of {m m' : Memory} {x : BitVec 64} (hp : m'.perm x = m.perm x)
    (hv : m'.vmMeta x = m.vmMeta x) (hx : m.metaReadable x = true) : m'.metaReadable x = true := by
  unfold Mem.metaReadable at hx ⊢
  unfold Mem.perm at hp
  unfold Mem.vmMeta at hv
  rcases h1 : m.cells x with _ | ⟨_ | ⟨p, v⟩, b⟩ <;>
    rcases h2 : m'.cells x with _ | ⟨_ | ⟨p', v'⟩, b'⟩ <;>
    rw [h1] at hx hp hv <;> rw [h2] at hp hv <;> simp at hp hv ⊢
  simp only [] at hx
  rw [hv]; exact hx

/-! ## Layout facts -/

theorem writableImage_image_dev {a : BitVec 64} (h : InWritableImage a) : InImage a := by
  simp only [InRange, InWritableImage, InImage, BitVec.toNat_ofNat] at *; omega

theorem vmlock_frozenStatic_dev {a : BitVec 64} (h : InVmlock a) : FrozenStatic a :=
  Or.inr (Or.inr (Or.inl h))

/-! ## Return sites -/

/-! ## Code and the loaded image -/

/-! ## The shared environment -/

theorem isRw_of_perm_vmMeta_dev {m m' : Memory} {a : BitVec 64} (hm : IsRw m a)
    (hp : m'.perm a = m.perm a) (hv : m'.vmMeta a = m.vmMeta a) : IsRw m' a :=
  ⟨hp.trans hm.1, h_metaReadable_of hp hv hm.2⟩

theorem envOk_of_dev {s s' : State} (h : EnvOk s) (htp : s'.tpidrEl0 = s.tpidrEl0)
    (hm : ∀ a, InImage a → s'.mem.perm a = s.mem.perm a ∧ s'.mem.vmMeta a = s.mem.vmMeta a)
    (hvm : ∀ a, InVmlock a → s'.mem.read8 a = s.mem.read8 a) : EnvOk s' :=
  ⟨htp.trans h.1, fun a ha => isRw_of_perm_vmMeta_dev (h.2.1 a ha)
    (hm a (writableImage_image_dev ha)).1 (hm a (writableImage_image_dev ha)).2,
    fun a ha => (hvm a ha).trans (h.2.2 a ha)⟩

theorem envOk_of_kept_dev {s s' : State} (h : EnvOk s) (hk : EnvKept s s') : EnvOk s' :=
  envOk_of_dev h hk.1 hk.2.1 (fun a ha => hk.2.2 a (vmlock_frozenStatic_dev ha))

end ChachaPolyCt.Inst

end
end

section
open ChachaPolyCt.Inst

open Arm64 ChachaPolyCt

theorem solution {s s' : State} (h : EnvOk s) (hk : EnvKept s s') : EnvOk s' := by
  apply ChachaPolyCt.Inst.envOk_of_kept_dev <;> assumption

end
