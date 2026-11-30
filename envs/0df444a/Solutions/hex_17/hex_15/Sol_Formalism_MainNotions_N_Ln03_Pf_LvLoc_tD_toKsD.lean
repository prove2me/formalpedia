-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.LvLoc.tD_toKsD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:46:35.046472+00:00
-- url     : https://prove2.me/submissions/de57d394-9c49-44d8-856b-4889ad516cb7

import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
import Definitions.hex_51.hex_6e.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvLoc
import Theorems.hex_0d.hex_6c.Thm_Formalism_MainNotions_N_Ln03_Pf_LvLoc_evKD_toKsD
import Theorems.hex_46.hex_86.Thm_Formalism_MainNotions_N_Ln03_Pf_LvLoc_evKD_tD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
open Formalism.MainNotions.N.Ln03.Pf.LvLoc
namespace Formalism.MainNotions.N.Ln03.Pf.LvLoc
theorem _root_.solution (s : ℕ) (D : Type) [AddCommGroup D] [Module LL D] (b : (ZMod (PD.p ^ (s + 1)))ˣ)
    (F : Rs LL PD.p s → D) :
    tD D (precomp LL PD.p s b) (toKsD W s D F) = toKsD W s D (fun ξ => F (powR LL PD.p s b ξ)) := by
  apply (evKD W s D).injective
  funext ξ
  rw [evKD_tD, evKD_toKsD, evKD_toKsD]
end Formalism.MainNotions.N.Ln03.Pf.LvLoc
