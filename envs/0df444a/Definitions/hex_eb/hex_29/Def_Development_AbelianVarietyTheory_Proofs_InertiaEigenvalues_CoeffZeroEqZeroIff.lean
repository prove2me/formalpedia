-- Prove2me | Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T13:58:34.201176+00:00
-- url     : https://prove2.me/theorems/eb299668-a3de-55d0-a883-3dd7692c130a
-- title:
--   Coeff Zero Eq Zero Iff
-- statement:
--   Definitions and structural lemmas for Coeff Zero Eq Zero Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Theorems.hex_e3.hex_18.Thm_GlobalTheory_TiltAlgClosed_isAlgClosed_tilt_and_valuationRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.Decompl
section Near
variable {A R : Type} [CommRing A] [CommRing R] (ι : A →+* R) (p : ℕ) (t : R)
def Near (m : ℕ) (x : R) : Prop := ∃ (a : A) (r : R), x = t ^ m * ι a + (p : R) * r
variable {ι p t}
end Near
variable {l : ℕ} [Fact l.Prime]
def piW {P : LocPrime l} (AI : LocAinf l P) (s : ℕ) : Ainf l :=
  WittVector.teichmuller l (AI.εroot s) - 1
def piR {P : LocPrime l} (AI : LocAinf l P) (LL : FinExt l) (s : ℕ) : RW LL :=
  inclR LL ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] piW AI s)
abbrev NearPi {P : LocPrime l} (AI : LocAinf l P) (LL : FinExt l) (s m : ℕ) (x : RW LL) : Prop :=
  Near (inclR LL : RA LL →+* RW LL) l (piR AI LL s) m x
def fixSub {P : LocPrime l} (AI : LocAinf l P) (LL : FinExt l) (H : Set (GQ l)) : Subring (RW LL) :=
  ⨅ g ∈ H, RingHom.eqLocus (AI.gRW LL g : RW LL →+* RW LL) (RingHom.id _)
abbrev Wach (P : LocPrime l) (K LL : FinExt l) : Type 1 :=
  LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K))
theorem finite_OL (LL : FinExt l) : Module.Finite ℤ_[l] ↥(OL LL) :=
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  IsIntegralClosure.finite ℤ_[l] ℚ_[l] ↥LL.1 ↥(integralClosure ℤ_[l] ↥LL.1)
theorem free_OL (LL : FinExt l) : Module.Free ℤ_[l] ↥(OL LL) :=
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI : Module.IsTorsionFree ℤ_[l] ↥LL.1 :=
    Module.IsTorsionFree.trans_faithfulSMul ℤ_[l] ℚ_[l] ↥LL.1
  IsIntegralClosure.module_free ℤ_[l] ℚ_[l] ↥LL.1 ↥(integralClosure ℤ_[l] ↥LL.1)
def basisO (LL : FinExt l) : Module.Basis (Fin (Module.finrank ℤ_[l] ↥(OL LL))) ℤ_[l] ↥(OL LL) :=
  haveI := finite_OL LL
  haveI := free_OL LL
  Module.finBasis ℤ_[l] ↥(OL LL)
section Coord
variable {Z O : Type} [CommRing Z] [CommRing O] [Algebra Z O] {I : Type} [Fintype I]
  (b : Module.Basis I Z O) {W W' : Type} [CommRing W] [Algebra Z W] [CommRing W'] [Algebra Z W']
def crd (i : I) : O ⊗[Z] W →ₗ[Z] W :=
  TensorProduct.lift ((LinearMap.lsmul Z W).comp (b.coord i))
end Coord
instance perfectRing_Cb : PerfectRing (Cb l) l :=
  haveI := (GlobalTheory.TiltAlgClosed.isAlgClosed_tilt_and_valuationRing l).1
  inferInstance
instance valuationRing_OCb : ValuationRing (OCb l) :=
  (GlobalTheory.TiltAlgClosed.isAlgClosed_tilt_and_valuationRing l).2
end GlobalTheory.Decompl


