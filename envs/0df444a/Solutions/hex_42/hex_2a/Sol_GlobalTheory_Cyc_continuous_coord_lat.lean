-- Prove2me | solution 1 for GlobalTheory.Cyc.continuous_coord_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:18:31.703947+00:00
-- url     : https://prove2.me/submissions/8db74fb7-f9b7-4252-b8c2-cecfc234daa6

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Theorems.hex_f9.hex_d3.Thm_GlobalTheory_Cyc_continuous_form_of_moduleTopology
import Theorems.hex_20.hex_fd.Thm_GlobalTheory_Cyc_coe_actT
import Theorems.hex_76.hex_50.Thm_GlobalTheory_Cyc_exists_form_lat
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
open GlobalTheory GlobalTheory.Cyc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc
theorem _root_.solution {G R F L O : Type} [Group G] [TopologicalSpace G] [CommRing R]
    [NontriviallyNormedField F] [CompleteSpace F] [Field L] [Algebra F L] [CommRing O]
    [Algebra O L] [TopologicalSpace L] [Algebra R O] [FiniteDimensional F L]
    [IsTopologicalRing L] [T2Space L] [ContinuousSMul F L]
    [IsDomain R] [Algebra R F] [IsFractionRing R F]
    (hc : ∀ c : R, algebraMap O L (algebraMap R O c) = algebraMap F L (algebraMap R F c))
    (T : LocLat G F L O) {ι : Type} :
    letI := Module.compHom ↥T.L.T (algebraMap R O)
    ∀ (b : Module.Basis ι R ↥T.L.T) (x : ↥T.L.T) (i : ι),
      Continuous fun g : G => algebraMap R F (b.repr (actT T.L g x) i) := by
  intro b x i
  let _ : Module R ↥T.L.T := Module.compHom ↥T.L.T (algebraMap R O)
  obtain ⟨φ, hφ⟩ := exists_form_lat (R := R) hc T b i
  have hφc : Continuous φ := continuous_form_of_moduleTopology (L := L) φ
  have h : (fun g : G => algebraMap R F (b.repr (actT T.L g x) i)) = fun g => φ (T.ρ g x.1) := by
    funext g
    rw [← hφ, coe_actT]
  rw [h]
  exact hφc.comp (T.cont x.1)
end GlobalTheory.Cyc
