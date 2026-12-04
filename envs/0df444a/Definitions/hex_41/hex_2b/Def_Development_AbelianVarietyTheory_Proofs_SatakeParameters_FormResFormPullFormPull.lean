-- Prove2me | Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T16:37:08.874475+00:00
-- url     : https://prove2.me/theorems/412b6468-38dc-59a7-a503-20c33f5522f2
-- title:
--   Form Res Form Pull Form Pull
-- statement:
--   Definitions and structural lemmas for Form Res Form Pull Form Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HodgeCoh
def pushRestrict {k : Type} [CommRing k] {X X' : Scheme.{0}} (s' : X' ⟶ Sp k) (f : X' ⟶ X)
    (V : X.Opens) (j : ℕ) :
    (Scheme.Modules.pushforward f).obj (Omega s' j) ⟶
      (Scheme.Modules.pushforward V.ι).obj ((Scheme.Modules.pushforward (f ∣_ V)).obj
        (Omega ((f ⁻¹ᵁ V).ι ≫ s') j)) :=
  (Scheme.Modules.pushforward f).map (omegaPull (f := (f ⁻¹ᵁ V).ι) rfl j) ≫
    (Scheme.Modules.pushforwardComp (f ⁻¹ᵁ V).ι f).hom.app _ ≫
      (Scheme.Modules.pushforwardCongr (morphismRestrict_ι f V).symm).hom.app _ ≫
        (Scheme.Modules.pushforwardComp (f ∣_ V) V.ι).inv.app _
end GlobalTheory.HodgeCoh


