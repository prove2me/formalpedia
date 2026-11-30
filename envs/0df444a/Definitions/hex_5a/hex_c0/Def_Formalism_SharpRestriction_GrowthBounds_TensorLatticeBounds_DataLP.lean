-- Prove2me | Definitions.hex_5a.hex_c0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
-- name    : Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLP
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T12:59:54.980284+00:00
-- url     : https://prove2.me/theorems/5ac0570e-4c90-578a-b55d-0226e78322a8
-- title:
--   Data LP
-- statement:
--   Definitions and structural lemmas for Data LP, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TensorLatticeBounds/DataLP.lean

import Definitions.hex_fa.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPa
import Definitions.hex_64.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataLPb
import Definitions.hex_18.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_JOInjective
import Theorems.hex_f6.hex_d8.Thm_Formalism_MainNotions_G_Inhab_one_mem_Vsp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.Inhab
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
abbrev Z0 (n' : ℕ) : Fin n' → Fin (0 + 1) → ℤ := fun _ _ => 0
def oneV (Kf : Type) [Field Kf] (n' : ℕ) : Vsp Kf (Z0 n') := ⟨1, one_mem_Vsp Kf⟩
def evV (Kf : Type) [Field Kf] (n' : ℕ) : Module.Dual Kf (Vsp Kf (Z0 n')) := (ccL Kf _).comp (Vsp Kf (Z0 n')).subtype
end Formalism.MainNotions.G.Inhab
end


