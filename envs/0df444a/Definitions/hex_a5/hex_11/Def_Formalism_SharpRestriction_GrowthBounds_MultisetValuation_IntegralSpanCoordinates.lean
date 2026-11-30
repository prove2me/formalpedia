-- Prove2me | Definitions.hex_a5.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralSpanCoordinates
-- name    : Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntegralSpanCoordinates
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:17:51.369053+00:00
-- url     : https://prove2.me/theorems/a5113891-6947-5a9f-a0cf-c2d705dedb51
-- title:
--   Integral Span Coordinates
-- statement:
--   Definitions and structural lemmas for Integral Span Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/IntegralSpanCoordinates.lean

import Definitions.hex_dc.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LatAtZeroUpd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset Formalism.MainNotions.G.LatticeSystems
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
section Gen
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
end Gen
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
def hv (X : Sys p) (v : X.Pl) : ℤ := ((X.G.P.n' v / 2 : ℕ) : ℤ)
def Traw (j : ℕ) (s1 s2 : X.G.Kf) (Ξ : MvPowerSeries (X.ZA j) Y.Kc) (G : (X.Pj j).Xsp) : XspC (X.Pj (j + 1)) Y.Kc :=
  s1 • Y.DelF j G (s2 • Ξ)
def T0 (a a' : X.G.Kf) (v : X.Pl) (j : ℕ) (La : X.Lt j) (La' : X.Lt (j + 1))
    (f : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq v) → ℚ) (G : (X.Pj j).Xsp) :
    XspC (X.Pj (j + 1)) Y.Kc :=
  Traw Y j (Y.eS j La * (Y.eT j La')⁻¹)
    (a ^ (Y.len v j La.2) * a' ^ (Y.len v (j + 1) La'.2) * (p : X.G.Kf) ^ (-(hv X v * Y.volE v j La.2 La'.2)))
    (Y.Xi v j (Y.aw v j La La') f) G
def cA (X : Sys p) (a' : X.G.Kf) (v : X.Pl) (j i : ℕ) : X.G.Kf :=
  (p : X.G.Kf) ^ (X.vm v (j + 1) * i) * (a' ^ (-(i : ℤ)) * (p : X.G.Kf) ^ (hv X v * (NN X.G.P.m X.t j : ℤ) * i))
def cC (X : Sys p) (a : X.G.Kf) (v : X.Pl) (j k : ℕ) : X.G.Kf :=
  (p : X.G.Kf) ^ (X.vm v (j + 1) * k) * (a ^ (k : ℤ) * (p : X.G.Kf) ^ (hv X v * (NN X.G.P.m X.t (j + 1) : ℤ) * k))
end Formalism.MainNotions.FormalGroupSystem.Pf


