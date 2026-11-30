-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.entIn_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:21:08.427478+00:00
-- url     : https://prove2.me/submissions/ccf344b9-244d-4de1-8d7e-2e4e00bd31df

import Mathlib
import Definitions.hex_5c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxAd
import Definitions.hex_70.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxGen
import Definitions.hex_42.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxLoc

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
open Formalism.MainNotions.S.Loc PI.StrongApproxE
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} (L : LocAt F E sig p)
variable {L}
namespace Formalism.L2.SG.Pf.ProdEApprox
theorem _root_.solution {n : ℕ} {B : Matrix (Fin n) (Fin n) L.Ep} {s : L.Fp}
    (hs : ∀ i j, algebraMap L.Fp L.Ep s * B i j ∈ L.O) {c : L.Fp} {X : Matrix (Fin n) (Fin n) L.Ep}
    (hX : EntIn (latS L (s * c)) X) : EntIn (latS L c) (X * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine AddSubgroup.sum_mem _ fun k _ => ?_
  obtain ⟨y, hy, hxy⟩ := hX i k
  refine ⟨algebraMap L.Fp L.Ep s * B k j * y, L.O.mul_mem (hs k j) hy, ?_⟩
  rw [hxy, map_mul]
  ring
end Formalism.L2.SG.Pf.ProdEApprox
