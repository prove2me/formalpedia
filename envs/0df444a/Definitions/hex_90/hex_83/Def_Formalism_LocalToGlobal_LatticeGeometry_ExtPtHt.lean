-- Prove2me | Definitions.hex_90.hex_83.Def_Formalism_LocalToGlobal_LatticeGeometry_ExtPtHt
-- name    : Formalism_LocalToGlobal_LatticeGeometry_ExtPtHt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T10:28:02.793805+00:00
-- url     : https://prove2.me/theorems/9083f6e3-3666-5bc5-847d-1d9ca0c9ff00
-- title:
--   Ext Pt Ht
-- statement:
--   Definitions and structural lemmas for Ext Pt Ht, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/ExtPtHt.lean

import Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
namespace Formalism.L2.Geo
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type}
  {jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)} {ng : NgPkg} {w : Dat D Lev}
structure ExtPtHt (U : ShimU D G jC ng w) where

  Pt : U.Comp → Type

  ht : ∀ c, G.Adl (U.alg.Yv c) → Pt c → ℝ

  dense : ∀ c, Set (Pt c) → Prop

  ampleG : ∀ c, G.Adl (U.alg.Yv c) → Prop
def extPtHtJunk (U : ShimU D G jC ng w) : ExtPtHt U where
  Pt := fun _ => Empty
  ht := fun _ _ _ => 0
  dense := fun _ _ => True
  ampleG := fun _ _ => False
def ZhangMinimaProp (U : ShimU D G jC ng w) (E : ExtPtHt U) : Prop :=
  ∀ (Lb : U.alg.ALB) (c : U.Comp), U.alg.semipos Lb → U.alg.nefFib Lb → E.ampleG c (Lb c) →
    (∀ e : ℝ, (∀ y, e ≤ E.ht c (Lb c) y) →
      ((G.dim (U.alg.Yv c) : ℝ) + 1) * e * U.alg.degA c (Lb c) ≤ G.arTop (U.alg.Yv c) (Lb c)) ∧
    (∀ (e' : ℝ) (S : Set (E.Pt c)), E.dense c S → (∀ y ∈ S, E.ht c (Lb c) y ≤ e') →
      G.arTop (U.alg.Yv c) (Lb c) ≤ ((G.dim (U.alg.Yv c) : ℝ) + 1) * e' * U.alg.degA c (Lb c))
end Formalism.L2.Geo


