-- Prove2me | solution 1 for Arm64Ct.wrote_mono
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:47:22.295678+00:00
-- url     : https://prove2.me/submissions/984fafa1-1fef-434b-90e1-1729681f5d90

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem wrote_mono {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (hab : ∀ x, A x → B x) : Wrote B m m' :=
  ⟨h.perm, h.vm, fun x hx => h.rd x (fun a => hx (hab x a))⟩

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem wrote_mono_dev : type_of% @Arm64Ct.PartD.wrote_mono := @Arm64Ct.PartD.wrote_mono

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution {A B : BitVec 64 → Prop} {m m' : Memory} (h : Wrote A m m')
    (hab : ∀ x, A x → B x) : Wrote B m m' := by
  apply Arm64Ct.DevD.wrote_mono_dev <;> assumption

end
