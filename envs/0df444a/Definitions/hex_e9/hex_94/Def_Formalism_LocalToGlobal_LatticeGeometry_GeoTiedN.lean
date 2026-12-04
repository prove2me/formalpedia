-- Prove2me | Definitions.hex_e9.hex_94.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
-- name    : Formalism_LocalToGlobal_LatticeGeometry_GeoTiedN
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:22:20.906255+00:00
-- url     : https://prove2.me/theorems/e9940207-6af8-5c70-b005-9137d95b25b6
-- title:
--   Geo Tied N
-- statement:
--   Definitions and structural lemmas for Geo Tied N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/GeoTiedN.lean

import Definitions.hex_5a.hex_58.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField
namespace Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)}
  {ng : NgPkg}
def NeatU {w : Dat D Lev} (U : ShimU D G jC ng w) : Prop :=
  ∀ (c : U.Comp) (γ : U.cx.Γ c), IsOfFinOrder γ → γ = 1
def GeoTiedMN (X : DivX D) : Prop :=
  ∃ (F : ShimFam D X.geo X.Lev) (ePl : ∀ (p : ℕ) [Fact p.Prime], X.PlP p ≃ PlL D p)
    (eC : ∀ j, 1 ≤ j → j ≤ D.R.m → X.Comp j ≃ (F.U (datW D F.κg j)).Comp),
    TiedX (jC := F.jC) (ng := F.ng) X F.levPr F.levPr_prime F.κg ePl F.U eC ∧
      (∀ w, NeatU (F.U w) → MumfordU (F.U w)) ∧ (∀ w, CurveHTDom (F.U w))
end Formalism.L2.Geo


