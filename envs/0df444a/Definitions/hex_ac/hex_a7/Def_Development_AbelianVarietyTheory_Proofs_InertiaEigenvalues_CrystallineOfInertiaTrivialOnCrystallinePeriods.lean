-- Prove2me | Definitions.hex_ac.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriods
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfInertiaTrivialOnCrystallinePeriods
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:22:18.88409+00:00
-- url     : https://prove2.me/theorems/aca7ef7e-8fb0-548f-89b6-e15ee5607a86
-- title:
--   Crystalline Of Inertia Trivial On Crystalline Periods
-- statement:
--   Definitions and structural lemmas for Crystalline Of Inertia Trivial On Crystalline Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineOfInertiaTrivialOnCrystallinePeriods.lean

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_f4.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertiaFixesMaximalUnramifiedExtensionQlStatement
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePeriodsExtensionSpanStatement
import Definitions.hex_e6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInertiaMulGaloisCompositumStatement
import Definitions.hex_e5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpeiserDescentSpanStatement
import Definitions.hex_9f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysOfCrystallinePeriodsLeSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.CrystallineSubrepresentation GlobalTheory.RegularRing
namespace GlobalTheory.CrysInertDescent
end GlobalTheory.CrysInertDescent
namespace GlobalTheory.CrysInertDescent
variable {l : ℕ} [Fact l.Prime]
def sigQ (P : LocPrime l) {LL : FinExt l} (T : QLat LL) (g : Gl l) :
    P.R.B ⊗[ℚ_[l]] T.V →ₗ[ℚ_[l]] P.R.B ⊗[ℚ_[l]] T.V :=
  TensorProduct.map (P.actQ (g : GQ l)).toLinearMap ((T.ρ g).restrictScalars ℚ_[l])
end GlobalTheory.CrysInertDescent
namespace GlobalTheory.CrysInertDescent
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CrysInertDescent
namespace GlobalTheory.CrysInertDescent
variable {l : ℕ} [Fact l.Prime]
theorem kur_stable (g : GQ l) {x : Om l} (hx : x ∈ MaximalUnramifiedExtension l) : g x ∈ MaximalUnramifiedExtension l := by
  have h1 : (MaximalUnramifiedExtension l).map (g : Om l →ₐ[ℚ_[l]] Om l) ≤ MaximalUnramifiedExtension l := by
    unfold MaximalUnramifiedExtension
    rw [IntermediateField.adjoin_map]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨y, ⟨m, hm, hl, hy⟩, rfl⟩
    exact IntermediateField.subset_adjoin _ _ ⟨m, hm, hl, by rw [← map_pow, hy, map_one]⟩
  exact h1 ⟨x, hx, rfl⟩
end GlobalTheory.CrysInertDescent
namespace GlobalTheory.CrysInertDescent
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CrysInertDescent
namespace GlobalTheory.CrysInertDescent
variable {l : ℕ} [Fact l.Prime]
def embeddingRestrictMaxUnramified (K : FinExt l) (g : GQ l) : ↥(K0 K) →+* ↥(MaximalUnramifiedExtension l) where
  toFun c := ⟨g c, kur_stable g ((inf_le_right : K0 K ≤ MaximalUnramifiedExtension l) c.2)⟩
  map_one' := Subtype.ext (map_one g)
  map_mul' x y := Subtype.ext (map_mul g (x : Om l) y)
  map_zero' := Subtype.ext (map_zero g)
  map_add' x y := Subtype.ext (map_add g (x : Om l) y)
end GlobalTheory.CrysInertDescent
namespace GlobalTheory.CrysInertDescent
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CrysInertDescent
namespace GlobalTheory.CrysInertDescent
end GlobalTheory.CrysInertDescent


