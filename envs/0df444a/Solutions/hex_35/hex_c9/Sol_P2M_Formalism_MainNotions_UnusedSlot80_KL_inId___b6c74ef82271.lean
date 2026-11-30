-- Prove2me | solution 1 for P2M_Formalism_MainNotions_UnusedSlot80_KL_inId___b6c74ef82271
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:22:57.730192+00:00
-- url     : https://prove2.me/submissions/c910adea-dc9a-4abf-8833-32ef22c52134

import Mathlib
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_43.hex_cf.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlgebraMapUnitZpow
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Theorems.hex_ee.hex_53.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__A_mem_100ebd311871
import Theorems.hex_32.hex_fb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_KL__A_letE_65c677a1d848
import Theorems.hex_0a.hex_f2.Thm_Formalism_MainNotions_UnusedSlot80_KL_transport
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.KL
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
local notation "ιE" => algebraMap (LetA O n) W.EE
namespace Formalism.MainNotions.UnusedSlot80.KL
theorem _root_.solution (hS : PsStable W) {a : ZMod n} {e : ℕ} {α : ℕ → ℤ} {f : W.EE} (hf : InId W a e α f) :
    InId W a e α (W.γE W.gam f) := by
  obtain ⟨u, hu, hfu⟩ := hf
  choose r hr r' hr' hrr hσ using hS
  refine ⟨_, ?_, transport W (W.γA W.gam) (W.γE W.gam) (fun x => W.γE_ext _ x) (γA_letE W _) r r' hrr hσ hfu⟩
  refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) (γA_mem W _ hu)
  · exact Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (hr' t) _
  · exact Subalgebra.prod_mem _ fun t _ => Subalgebra.pow_mem _ (hr t) _
end Formalism.MainNotions.UnusedSlot80.KL
