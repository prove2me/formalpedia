-- Prove2me | solution 1 for GlobalTheory.PtExt.epsGen_epsEv_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:48:07.544147+00:00
-- url     : https://prove2.me/submissions/b330b2aa-bc38-4c89-b713-32a11d6fa764

import Definitions.hex_82.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PtAlgSpOver
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberPointPreimageTopOfReduction
import Definitions.hex_f8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointwiseGeneratorOfDualNumberLineBundleGe
import Theorems.hex_5a.hex_01.Thm_GlobalTheory_PtExt_epsGen_epsEv_apply
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_39.hex_f0.Thm_GlobalTheory_PtExt_dualNumberAlgHomMap_fst_snd_logDerivative
import Theorems.hex_38.hex_b7.Thm_GlobalTheory_PtExt_ptAlg_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PtExt
variable {R : Type} [CommRing R]
namespace GlobalTheory.PtExt
theorem _root_.solution {E E' : Type} [CommRing E] [Algebra R E] [CommRing E'] [Algebra R E']
    (ψ : E →ₐ[R] E') (e : Pt (epsR R) E) (u : DualNumber E) :
    epsEv (spOver ψ ≫ e) (epsHom ψ u) = ψ (epsEv e u) := by
  obtain ⟨h1, h2, -⟩ := dualNumberAlgHomMap_fst_snd_logDerivative R E E' ψ u
  rw [epsGen_epsEv_apply, epsGen_epsEv_apply, h1, h2, ptAlg_comp, map_add, map_mul]
  rfl
end GlobalTheory.PtExt
