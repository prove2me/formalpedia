-- Prove2me | solution 1 for Arm64Ct.wrote_refl
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:46:29.093685+00:00
-- url     : https://prove2.me/submissions/35ea7875-ade1-4d18-a5cd-ca8ba139b930

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

section
section
/-! # Part D: memory lemmas (Blueprint section 6). -/

namespace Arm64Ct.PartD

open Arm64 Arm64Ct

theorem wrote_refl (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

end Arm64Ct.PartD

end
end

section
section
namespace Arm64Ct.DevD

theorem wrote_refl_dev : type_of% @Arm64Ct.PartD.wrote_refl := @Arm64Ct.PartD.wrote_refl

end Arm64Ct.DevD

end
end

section
open Arm64Ct

open Arm64 Arm64Ct

theorem solution (A : BitVec 64 → Prop) (m : Memory) : Wrote A m m := by
  apply Arm64Ct.DevD.wrote_refl_dev <;> assumption

end
