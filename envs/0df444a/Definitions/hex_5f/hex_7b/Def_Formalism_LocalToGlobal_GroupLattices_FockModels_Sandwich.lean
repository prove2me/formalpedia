-- Prove2me | Definitions.hex_5f.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
-- name    : Formalism_LocalToGlobal_GroupLattices_FockModels_Sandwich
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:35:10.212455+00:00
-- url     : https://prove2.me/theorems/5f7b5f63-0067-5e68-b4ca-41eec148fae0
-- title:
--   Sandwich
-- statement:
--   Definitions and structural lemmas for Sandwich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/Sandwich.lean

import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_13.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_ExistsHypothesesNonempty
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_cf.Thm_Formalism_MainNotions_G_LatticeSystems_ja_p_nonunit
import Theorems.hex_69.hex_29.Thm_Formalism_MainNotions_G_LatticeSystems_kp_p_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
section Lat
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (k : ℕ) (ν : Fin k → ℕ)
variable {k ν}
end Lat
section Set
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O}
def dvrSettingOfSetting (h : HidaSetting p n' W Qq O Kf ι σ j w) : UniformizedDVR p O where
  w := Classical.choose (IsDiscreteValuationRing.exists_irreducible O)
  w_irr := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible O)
  p_mem := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ja_p_nonunit (mkG h 0 0 (fun _ _ => 0) (fun _ _ _ _ => le_rfl)) (0 : Fin 1)
  p_ne := by
    intro h0
    apply kp_p_ne_zero (mkG h 0 0 (fun _ _ => 0) (fun _ _ _ _ => le_rfl)) (0 : Fin 1)
    show algebraMap O Kf (p : O) = 0
    rw [h0, map_zero]
  complete := h.complete_O
end Set
end Formalism.L2.G.Model


