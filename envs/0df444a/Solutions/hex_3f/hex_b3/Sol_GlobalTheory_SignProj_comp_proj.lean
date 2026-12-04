-- Prove2me | solution 1 for GlobalTheory.SignProj.comp_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:33:03.55617+00:00
-- url     : https://prove2.me/submissions/5f123bb2-0fe9-4c5f-9b68-e9048316fc18

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_f8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIdempotentSplitting
import Theorems.hex_67.hex_aa.Thm_GlobalTheory_SignProj_proj_mem
import Theorems.hex_fd.hex_87.Thm_GlobalTheory_SignProj_sub_proj_mem_perp
import Theorems.hex_00.hex_00.Thm_GlobalTheory_SignProj_eq_zero_of_mem
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_2e.hex_52.Thm_GlobalTheory_Chamber_IsOrth_sub
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic extSub coordR act parab unipRad)
open GlobalTheory.SplitFlag
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.SignProj
variable {E : Type} [Field E] [NumberField E] [StarRing E] {V : HSpace E}
namespace GlobalTheory.SignProj
theorem _root_.solution (Φ : WittFrame V) (u : SV (wittIndex V)) (T : V.V →ₗ[E] V.V)
    (h1 : ∀ x ∈ Φ.sub u, T x ∈ Φ.sub u) (h2 : ∀ x ∈ perp V (Φ.sub (-u)), T x ∈ perp V (Φ.sub (-u))) :
    T ∘ₗ proj Φ u = proj Φ u ∘ₗ T := by
  refine LinearMap.ext fun y => ?_
  have hz : proj Φ u (T y) - T (proj Φ u y) = 0 := by
    refine eq_zero_of_mem Φ u (sub_mem (proj_mem Φ u _) (h1 _ (proj_mem Φ u y))) ?_
    have e : proj Φ u (T y) - T (proj Φ u y) = T (y - proj Φ u y) - (T y - proj Φ u (T y)) := by
      rw [map_sub]; abel
    rw [e]
    exact sub_mem (h2 _ (sub_proj_mem_perp Φ u y)) (sub_proj_mem_perp Φ u (T y))
  exact (sub_eq_zero.1 hz).symm
end GlobalTheory.SignProj
