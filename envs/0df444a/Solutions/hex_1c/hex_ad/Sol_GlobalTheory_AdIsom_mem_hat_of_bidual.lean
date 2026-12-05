-- Prove2me | solution 1 for GlobalTheory.AdIsom.mem_hat_of_bidual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:50:00.107409+00:00
-- url     : https://prove2.me/submissions/0c16af0f-b5be-44c9-863f-28f410c7d492

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Theorems.hex_d6.hex_74.Thm_GlobalTheory_AdIsom_exists_eq_lat
import Theorems.hex_11.hex_54.Thm_GlobalTheory_AdIsom_exists_dual_frame
import Theorems.hex_4c.hex_ce.Thm_GlobalTheory_AdIsom_dual_hat_lat
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links
open Formalism.IndefR.Datum (IsSelfDualC)
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP cO)
open GlobalTheory.NormSum.AdLattice (lat)
variable {D : D7}
variable (V : HSp D)
variable {V}
namespace GlobalTheory.AdIsom
theorem _root_.solution {Λ : Lat V} (h : Submodule.IsLattice D.host.E Λ) {x : Fin V.rank → EAf D}
    (hx : ∀ y, (∀ x' ∈ hat Λ, hA V x' y ∈ OA D) → hA V y x ∈ OA D) : x ∈ hat Λ := by
  obtain ⟨β, rfl⟩ := exists_eq_lat h
  obtain ⟨β', h1, h2⟩ := exists_dual_frame V β
  exact (dual_hat_lat h2 x).1 fun y hy => hx y ((dual_hat_lat h1 y).2 hy)
end GlobalTheory.AdIsom
