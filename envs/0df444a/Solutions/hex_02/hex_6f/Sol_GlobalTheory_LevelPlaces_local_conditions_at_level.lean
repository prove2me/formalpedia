-- Prove2me | solution 1 for GlobalTheory.LevelPlaces.local_conditions_at_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:56.504759+00:00
-- url     : https://prove2.me/submissions/3a767205-f051-4749-8f2b-49896def1bbb

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_9e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenPeriodOfLocalGlobalStatement
import Definitions.hex_1b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H1H2LocalDualityStatement
import Definitions.hex_af.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalCompatibilityStatement
import Definitions.hex_09.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG5OfLocalDuality
import Theorems.hex_f0.hex_12.Thm_Formalism_MainNotions_SumRepresentations_At_galois_clause_of_sufficient
import Theorems.hex_15.hex_92.Thm_Formalism_MainNotions_SumRepresentations_galois_clause_of_sufficient
import Theorems.hex_dc.hex_01.Thm_GlobalTheory_T_eigen_period_of_local_global
import Theorems.hex_8d.hex_c1.Thm_GlobalTheory_T_hOneTwo_of_localFiniteness_tateDuality_eulerChar
import Theorems.hex_a4.hex_a2.Thm_GlobalTheory_T_local_global_compatibility


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
open GlobalTheory GlobalTheory.LevelPlaces
namespace GlobalTheory.LevelPlaces
theorem _root_.solution : LocalFiniteness → LocalTateDuality → LocalEulerChar →
    ∀ D : D7, SumRepresentations.admitted D → RbEx D → SumRepresentations.ConclusionG5 D := by
  intro h1 h2 h3 D hA hRb
  have hLGC : LGC D := GlobalTheory.T.local_global_compatibility D hA.1.1
  have hEig : EigPd D := GlobalTheory.T.eigen_period_of_local_global D hA.1.1 hLGC hRb
  have hH : HOneTwo D := GlobalTheory.T.hOneTwo_of_localFiniteness_tateDuality_eulerChar h1 h2 h3 D
  refine SumRepresentations.galois_clause_of_sufficient D hA.1.1 fun i hg r hr w hw => ⟨hLGC i r hr w hw, fun hS => ⟨hRb i hg, fun rb hrb => ?_⟩⟩
  have hS' := (D.nd.S_def i w).1 hS
  have hnr : ¬ (((rb (D.nd.gam0 i w) : GL _ _) : Matrix (Fin D.R.r) (Fin D.R.r) _).charpoly).IsRoot
      (IsLocalRing.residue (D.nd.O i) (chi1 D.nd i (D.nd.gam0 i w))) := by
    have hk : ∀ k, w ∈ placesOver D.host.E (D.host.g k) → D.nd.l i ≠ D.host.g k :=
      fun k hk h => hS'.2 (h ▸ hk)
    rcases hS'.1 with h0 | h0 | h0
    · exact (hA.2.1 i hg rb hrb).2 0 (hk 0 h0) w h0
    · exact (hA.2.1 i hg rb hrb).2 1 (hk 1 h0) w h0
    · exact hEig i hg w hS h0 rb hrb
  exact ⟨hnr, hH i rb w hS hrb hnr⟩
end GlobalTheory.LevelPlaces
