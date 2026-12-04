-- Prove2me | solution 1 for Formalism.L2.G.Oc_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:50:38.43419+00:00
-- url     : https://prove2.me/submissions/bed97517-9101-44a4-bebe-a0a2f618f28a

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_ea.hex_f7.Thm_Formalism_L2_G_completeWW
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9f.hex_26.Thm_Formalism_L2_G_IntCl_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.G
theorem _root_.solution (x : Kc p) : x ∈ Oc p ∨ x⁻¹ ∈ Oc p := by
  have hx : IsIntegral (K0 p) x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional (K0 p) (K0 p)⟮x⟯ := adjoin.finiteDimensional hx
  have hD : IsDiscreteValuationRing (integralClosure (WW p) (K0 p)⟮x⟯) :=
    IntCl.isDVR (WW p) (K0 p) (K0 p)⟮x⟯ (completeWW p)
  have hF : IsFractionRing (integralClosure (WW p) (K0 p)⟮x⟯) (K0 p)⟮x⟯ := IntCl.frac (WW p) (K0 p) (K0 p)⟮x⟯
  have : IsScalarTower (WW p) (K0 p)⟮x⟯ (Kc p) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let x' : (K0 p)⟮x⟯ := ⟨x, mem_adjoin_simple_self _ _⟩
  have key : ∀ y : (K0 p)⟮x⟯, IsLocalization.IsInteger (integralClosure (WW p) (K0 p)⟮x⟯) y →
      IsIntegral (WW p) (y : Kc p) := by
    rintro y ⟨b, rfl⟩
    exact (b.2 : IsIntegral (WW p) (b : (K0 p)⟮x⟯)).map (IsScalarTower.toAlgHom (WW p) (K0 p)⟮x⟯ (Kc p))
  rcases ValuationRing.isInteger_or_isInteger (integralClosure (WW p) (K0 p)⟮x⟯) x' with h | h
  · exact Or.inl (key _ h)
  · exact Or.inr (key _ h)
end Formalism.L2.G
