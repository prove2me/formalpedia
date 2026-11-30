-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.entIn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:52.94026+00:00
-- url     : https://prove2.me/submissions/4c41ff24-a473-45c3-bdf6-2ec5b5861cdf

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
theorem _root_.solution {J : AddSubgroup A} (e : A) (hJ : ∀ x ∈ J, e * x ∈ J) {X : Matrix (Fin n) (Fin n) A}
    (h : EntIn J X) : EntIn J (e • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact hJ _ (h i j)
end Formalism.L2.SG.Pf.ProdEApprox
