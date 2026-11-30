-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.entIn_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:46:59.764497+00:00
-- url     : https://prove2.me/submissions/6d93a371-0284-454c-a3f3-43f036033d67

import Mathlib
import Definitions.hex_42.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxLoc
import Definitions.hex_eb.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxClose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
variable {A : Type*} [CommRing A] {n : ℕ}
namespace Formalism.L2.SG.Pf.ProdEApprox
theorem _root_.solution {J : AddSubgroup A} {X : Matrix (Fin n) (Fin n) A} (h : EntIn J X) : EntIn J X.transpose :=
  fun i j => h j i
end Formalism.L2.SG.Pf.ProdEApprox
