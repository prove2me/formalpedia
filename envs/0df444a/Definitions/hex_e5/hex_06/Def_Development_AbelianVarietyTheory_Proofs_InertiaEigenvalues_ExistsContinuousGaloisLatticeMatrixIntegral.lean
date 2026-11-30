-- Prove2me | Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T17:58:25.686691+00:00
-- url     : https://prove2.me/theorems/e5060a97-f2c7-542f-b868-7a09237ae08b
-- title:
--   Exists Continuous Galois Lattice Matrix Integral
-- statement:
--   Definitions and structural lemmas for Exists Continuous Galois Lattice Matrix Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContinuousGaloisLatticeMatrixIntegral.lean

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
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
namespace GlobalTheory.Cyc
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
variable {l : ℕ} [Fact l.Prime]
def zCHom (l : ℕ) [Fact l.Prime] : ℤ_[l] →+* PadicComplex l :=
  (algebraMap ℚ_[l] (PadicComplex l)).comp (algebraMap ℤ_[l] ℚ_[l])
section Generic
variable {G R F L O : Type} [Group G] [TopologicalSpace G] [CommRing R] [Field F] [Field L]
  [Algebra F L] [CommRing O] [Algebra O L] [TopologicalSpace L] [Algebra R O]
def mulLat (R : Type) [CommRing R] [Algebra R O] (T : LocLat G F L O) (a : O) :
    letI := Module.compHom ↥T.L.T (algebraMap R O)
    ↥T.L.T →ₗ[R] ↥T.L.T :=
  letI := Module.compHom ↥T.L.T (algebraMap R O)
  { toFun := fun x => ⟨_, T.L.T.smul_mem a x.2⟩
    map_add' := fun x y => smul_add a x y
    map_smul' := fun c x => smul_comm a (algebraMap R O c) x }
def actLat (R : Type) [CommRing R] [Algebra R O] (T : LocLat G F L O) (g : G) :
    letI := Module.compHom ↥T.L.T (algebraMap R O)
    ↥T.L.T →ₗ[R] ↥T.L.T :=
  letI := Module.compHom ↥T.L.T (algebraMap R O)
  { toFun := actT T.L g
    map_add' := map_add _
    map_smul' := fun c x => (actT T.L g).map_smul (algebraMap R O c) x }
end Generic
end GlobalTheory.Cyc


