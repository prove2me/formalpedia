-- Prove2me | Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
-- name    : Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:08:04.050672+00:00
-- url     : https://prove2.me/theorems/d8bc732e-5b30-5edd-b23d-c2df841feab9
-- title:
--   Base Model Level Eq
-- statement:
--   Definitions and structural lemmas for Base Model Level Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/BaseModelLevelEq.lean

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
namespace Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
structure Herm0 (D : D7) where

  lev0 : LevelData D

  g : ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), GLevTie (lev0 u) (D.gat u w hg)
def FullTied.to0 {D : D7} (X : FullTied D) : Herm0 D := ⟨X.base.lev0, X.g⟩
end Formalism.L2.Herm


