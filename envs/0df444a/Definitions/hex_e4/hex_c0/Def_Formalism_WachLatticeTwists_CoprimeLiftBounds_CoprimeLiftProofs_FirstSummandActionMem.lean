-- Prove2me | Definitions.hex_e4.hex_c0.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
-- name    : Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_FirstSummandActionMem
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T19:00:14.309356+00:00
-- url     : https://prove2.me/theorems/e4c07add-f4fd-44f7-a2f6-ccd5674b7d51
-- title:
--   First Summand Action Mem
-- statement:
--   Definitions and structural lemmas for First Summand Action Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CoprimeLiftBounds/CoprimeLiftProofs/FirstSummandActionMem.lean

import Definitions.hex_da.hex_76.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_FirstSummandRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
section T1
variable {A T' G : Type*} [Ring A] [CommRing T'] [Algebra T' A] [Group G]
lemma first_summand_action_mem (O : Type*) [CommRing O] [Algebra O A] (r : G →* A) (χ : G →* T'ˣ) (e₁ : A)
    (ε : G →* Oˣ) (g : G) (b : FirstSummandSubmodule O e₁) :
    ((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') • ((b : A) * r g⁻¹)) ∈ FirstSummandSubmodule O e₁ := by
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp b.2
  rw [LinearMap.mulLeft_apply] at hx
  show _ ∈ LinearMap.range (LinearMap.mulLeft O e₁)
  rw [LinearMap.mem_range]
  refine ⟨((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') • (x * r g⁻¹)), ?_⟩
  rw [LinearMap.mulLeft_apply, mul_smul_comm, mul_smul_comm, ← mul_assoc, hx]
def firstSummandRep (O : Type*) [CommRing O] [Algebra O A] (r : G →* A) (χ : G →* T'ˣ) (e₁ : A)
    (ε : G →* Oˣ) : Representation O G (FirstSummandSubmodule O e₁) where
  toFun g :=
    { toFun := fun b => ⟨_, first_summand_action_mem O r χ e₁ ε g b⟩
      map_add' := fun b b' => Subtype.ext (by
        show ((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') • (((b : A) + (b' : A)) * r g⁻¹)) = _ + _
        rw [add_mul, smul_add, smul_add])
      map_smul' := fun c b => Subtype.ext (by
        show ((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') • ((c • (b : A)) * r g⁻¹)) =
          c • (((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') • ((b : A) * r g⁻¹)))
        rw [smul_mul_assoc, smul_comm _ c, smul_comm _ c]) }
  map_one' := LinearMap.ext fun b => Subtype.ext (by
    show ((ε 1 : Oˣ) : O) • (((χ 1 : T'ˣ) : T') • ((b : A) * r 1⁻¹)) = (b : A)
    simp)
  map_mul' g h := LinearMap.ext fun b => Subtype.ext (by
    show ((ε (g * h) : Oˣ) : O) • (((χ (g * h) : T'ˣ) : T') • ((b : A) * r (g * h)⁻¹)) =
      ((ε g : Oˣ) : O) • (((χ g : T'ˣ) : T') •
        ((((ε h : Oˣ) : O) • (((χ h : T'ˣ) : T') • ((b : A) * r h⁻¹))) * r g⁻¹))
    rw [map_mul, map_mul, mul_inv_rev, map_mul, Units.val_mul, Units.val_mul, smul_mul_assoc,
      smul_mul_assoc, mul_smul, mul_smul, mul_assoc,
      smul_comm ((χ g : T'ˣ) : T') ((ε h : Oˣ) : O)])
end T1
end Formalism.RepresentationBoundsCohomology.BR


