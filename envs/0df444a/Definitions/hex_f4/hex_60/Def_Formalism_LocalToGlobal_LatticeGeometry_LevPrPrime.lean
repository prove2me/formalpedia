-- Prove2me | Definitions.hex_f4.hex_60.Def_Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
-- name    : Formalism_LocalToGlobal_LatticeGeometry_LevPrPrime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:08:30.382593+00:00
-- url     : https://prove2.me/theorems/f4607ffa-c15a-5821-8c2c-c81ee3185103
-- title:
--   Lev Pr Prime
-- statement:
--   Definitions and structural lemmas for Lev Pr Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/LevPrPrime.lean

import Definitions.hex_25.hex_25.Def_Formalism_LocalToGlobal_LatticeGeometry_CompNe
import Definitions.hex_a7.hex_6c.Def_Formalism_LocalToGlobal_LatticeGeometry_InstAddCommSemigroupWt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.L2.Geo
structure ShimFam (D : D7) (G : DV.Geo D.what₂.LL) (Lev : Type) : Type 1 where

  levPr : Lev → Finset ℕ
  levPr_prime : ∀ κ, ∀ p ∈ levPr κ, p.Prime

  κg : Lev
  levPr_κg : levPr κg = Finset.univ.image D.host.g

  jC : ∀ (p : ℕ) [Fact p.Prime], PlL D p → (DV.KW p →+* ℂ)

  ng : NgPkg

  U : ∀ w : Dat D Lev, ShimU D G jC ng w

  forms : FormsPkg D G (fun j => (datW D κg j).N) (fun j => (U (datW D κg j)).Comp)
    (fun j => (U (datW D κg j)).alg)
    (fun j p => ((U (datW D κg j)).pad.loc p).Pt ((U (datW D κg j)).pad.loc p).YY)
namespace ShimFam
variable {D : D7} {G : DV.Geo D.what₂.LL} {Lev : Type} (F : ShimFam D G Lev)
def Uw (j : ℕ) : ShimU D G F.jC F.ng (datW D F.κg j) := F.U (datW D F.κg j)
end ShimFam
end Formalism.L2.Geo


