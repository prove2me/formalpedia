-- Prove2me | solution 1 for GlobalTheory.Cyc.exists_basis_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:44:05.186814+00:00
-- url     : https://prove2.me/submissions/8a6c532e-0656-4d09-9ed1-2734b6f0fc3f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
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
variable {G R F L O : Type} [Group G] [TopologicalSpace G] [CommRing R] [Field F] [Field L]
  [Algebra F L] [CommRing O] [Algebra O L] [TopologicalSpace L] [Algebra R O]
namespace GlobalTheory.Cyc
theorem _root_.solution [Nontrivial R] [Module.Free R O] [Module.Finite R O]
    (T : LocLat G F L O) :
    letI := Module.compHom ↥T.L.T (algebraMap R O)
    ∃ d : ℕ, Nonempty (Module.Basis (Fin d) R ↥T.L.T) := by
  let _ : Module R ↥T.L.T := Module.compHom ↥T.L.T (algebraMap R O)
  have : IsScalarTower R O ↥T.L.T := ⟨fun r o x => by
    show (r • o) • x = algebraMap R O r • (o • x)
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Free O ↥T.L.T := T.L.free
  have : Module.Finite O ↥T.L.T := Module.Finite.iff_fg.mpr T.L.fg
  have : Module.Free R ↥T.L.T :=
    Module.Free.of_basis ((Module.Free.chooseBasis R O).smulTower (Module.Free.chooseBasis O ↥T.L.T))
  have : Module.Finite R ↥T.L.T := Module.Finite.trans O ↥T.L.T
  exact ⟨_, ⟨Module.finBasis R ↥T.L.T⟩⟩
end GlobalTheory.Cyc
